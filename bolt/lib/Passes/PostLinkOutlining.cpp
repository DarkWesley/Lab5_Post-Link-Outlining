#include "bolt/Passes/PostLinkOutlining.h"

#include "bolt/Core/BinaryBasicBlock.h"
#include "bolt/Core/BinaryContext.h"
#include "bolt/Core/BinaryFunction.h"
#include "bolt/Core/MCPlusBuilder.h"

#include "llvm/ADT/STLExtras.h"
#include "llvm/Support/raw_ostream.h"

#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace llvm;
using namespace bolt;

namespace {

struct InstSequence {
  BinaryFunction *BF;
  BinaryBasicBlock *BB;
  unsigned StartIdx;
  unsigned Length;
  uint64_t Hash;
};

struct SequenceGroup {
  std::vector<InstSequence *> Members;
};

struct SelectedGroupInfo {
  SequenceGroup *Group;
  unsigned Len;
  unsigned Freq;
  int64_t Profit;
};

struct Replacement {
  unsigned Start;
  unsigned Len;
  const MCSymbol *Target;
};

static bool regInSetAliases(const llvm::MCRegisterInfo &MRI,
                            const llvm::BitVector &Set,
                            llvm::MCPhysReg Reg) {
  if (!Reg)
    return false;
  if (Set.test(Reg))
    return true;

  for (llvm::MCRegAliasIterator AI(Reg, &MRI, /*IncludeSelf=*/false);
       AI.isValid(); ++AI) {
    if (Set.test(*AI))
      return true;
  }
  return false;
}

struct OutlineSafetyPolicy {
  llvm::bolt::BinaryContext &BC;

  llvm::BitVector CalleeSaved; // callee-saved set
  llvm::BitVector StackRegs;   // SP/FP (+aliases)

  explicit OutlineSafetyPolicy(llvm::bolt::BinaryContext &BC)
      : BC(BC),
        CalleeSaved(BC.MRI->getNumRegs()),
        StackRegs(BC.MRI->getNumRegs()) {

    // callee-saved regs (per target ABI)
    BC.MIB->getCalleeSavedRegs(CalleeSaved);

    // stack-related regs: SP/FP
    StackRegs.set(BC.MIB->getStackPointer());
    StackRegs.set(BC.MIB->getFramePointer());
  }

  bool isRiskyInst(const llvm::MCInst &I) const {
    if (BC.MIB->isPseudo(I) || BC.MIB->isTrap(I) || BC.MIB->isReturn(I) ||
        BC.MIB->isCall(I) || BC.MIB->isBranch(I) ||
        BC.MIB->isConditionalBranch(I)) {
      return true;
    }

    for (const MCOperand &Op : I) {
      if (Op.isExpr())
        return true;

      if (Op.isReg()) {
        llvm::MCPhysReg R = Op.getReg();

        // (a) Any SP/FP mention is unsafe (read OR write).
        if (regInSetAliases(*BC.MRI, StackRegs, R))
          return true;

        
      }
    }

    return false;
  }

  bool isSafeSequence(const llvm::bolt::BinaryBasicBlock &BB,
                      unsigned Start, unsigned Len) const {
    for (unsigned i = 0; i < Len; ++i) {
      const llvm::MCInst &I = BB.getInstructionAtIndex(Start + i);
      if (isRiskyInst(I))
        return false;
    }
    return true;
  }
};

static inline void stripAllAnnotations(llvm::bolt::BinaryContext &BC,
                                       llvm::MCInst &Inst) {
  BC.MIB->stripAnnotations(Inst);
}

static inline bool isCFIInst(BinaryContext &BC, const MCInst &Inst) {
  return BC.MIB->isCFI(Inst);
}

} // namespace

// Hash

static uint64_t mix(uint64_t H, uint64_t V) {
  constexpr uint64_t FNVPrime = 1099511628211ULL;
  H ^= V;
  H *= FNVPrime;
  return H;
}

static uint64_t hashMCInst(const MCInst &Inst) {
  uint64_t H = 1469598103934665603ULL; // FNV-1a offset basis
  H = mix(H, Inst.getOpcode());

  for (unsigned i = 0; i < Inst.getNumOperands(); ++i) {
    const MCOperand &Op = Inst.getOperand(i);
    if (Op.isReg())
      H = mix(H, Op.getReg());
    else if (Op.isImm())
      H = mix(H, static_cast<uint64_t>(Op.getImm()));
    else if (Op.isSFPImm())
      H = mix(H, static_cast<uint64_t>(Op.getSFPImm()));
    else if (Op.isDFPImm())
      H = mix(H, static_cast<uint64_t>(Op.getDFPImm()));
  }

  return H;
}

static uint64_t hashSequence(BinaryBasicBlock &BB,
                             unsigned Start,
                             unsigned Len) {
  uint64_t H = 1469598103934665603ULL;
  for (unsigned i = 0; i < Len; ++i) {
    const MCInst &Inst = BB.getInstructionAtIndex(Start + i);
    H = mix(H, hashMCInst(Inst));
  }
  return H;
}

static bool hasOverlap(const InstSequence &A,
                       const InstSequence &B) {
  if (A.BB != B.BB)
    return false;

  unsigned AStart = A.StartIdx;
  unsigned AEnd   = A.StartIdx + A.Length;
  unsigned BStart = B.StartIdx;
  unsigned BEnd   = B.StartIdx + B.Length;

  return !(AEnd <= BStart || BEnd <= AStart);
}

Error PostLinkOutlining::runOnFunctions(BinaryContext &BC) {
  outs() << "[PostLinkOutlining] Sequence hashing + frequency analysis\n";

  constexpr unsigned MaxLen = 8;
  constexpr unsigned MinLen = 3;

  std::vector<InstSequence> AllSeqs;

  // Step 1: collect all instruction sequences
  for (auto &BFI : BC.getBinaryFunctions()) {
    BinaryFunction *Function = &BFI.second;
    if (!Function->isSimple())
      continue;

    for (BinaryBasicBlock &BB : *Function) {
      unsigned InstCount = BB.size();
      if (InstCount < MinLen)
        continue;

      for (unsigned Len = MaxLen; Len >= MinLen; --Len) {
        if (Len > InstCount)
          continue;

        for (unsigned I = 0; I + Len <= InstCount; ++I) {
          uint64_t H = hashSequence(BB, I, Len);
          AllSeqs.push_back(InstSequence{Function, &BB, I, Len, H});
        }
      }
    }
  }

  outs() << "[PostLinkOutlining] Total sequences collected: "
         << AllSeqs.size() << "\n";

  // Step 2: bucket sequences by hash
  std::unordered_map<uint64_t, std::vector<InstSequence *>> Buckets;
  for (auto &Seq : AllSeqs)
    Buckets[Seq.Hash].push_back(&Seq);

  //Step 3: overlap-aware frequency grouping
  std::vector<SequenceGroup> Groups;

  for (auto &KV : Buckets) {
    auto &Vec = KV.second;
    if (Vec.size() < 2)
      continue;

    std::unordered_set<InstSequence *> Used;
    for (InstSequence *Seq : Vec) {
      if (Used.count(Seq))
        continue;

      SequenceGroup Group;
      Group.Members.push_back(Seq);
      Used.insert(Seq);

      for (InstSequence *Other : Vec) {
        if (Used.count(Other))
          continue;

        bool Overlap = false;
        for (InstSequence *Chosen : Group.Members) {
          if (hasOverlap(*Chosen, *Other)) {
            Overlap = true;
            break;
          }
        }

        if (!Overlap) {
          Group.Members.push_back(Other);
          Used.insert(Other);
        }
      }

      if (Group.Members.size() >= 2)
        Groups.push_back(std::move(Group));
    }
  }

  // Step 4: cost model -> candidate groups
  std::vector<SelectedGroupInfo> Candidates;

  for (auto &G : Groups) {
    unsigned Len = G.Members.front()->Length;
    unsigned Freq = G.Members.size();
    int64_t Profit =
        static_cast<int64_t>(Len) * Freq -
        static_cast<int64_t>(Freq) -
        static_cast<int64_t>(Len);

    if (Profit > 0)
      Candidates.push_back({&G, Len, Freq, Profit});
  }

  if (Candidates.empty()) {
    outs() << "[PostLinkOutlining] No profitable groups\n";
    return Error::success();
  }

  llvm::sort(Candidates,
             [](const SelectedGroupInfo &A,
                const SelectedGroupInfo &B) {
               if (A.Len != B.Len)
                 return A.Len > B.Len;
               return A.Profit > B.Profit;
             });

  // Step 5: global overlap filtering across groups
  std::unordered_map<BinaryBasicBlock *,
                     std::vector<std::pair<unsigned, unsigned>>> Occupied;
  std::vector<SelectedGroupInfo> Selected;

  auto overlaps = [](unsigned S, unsigned E,
                     const std::vector<std::pair<unsigned, unsigned>> &Rs) {
    for (auto &R : Rs)
      if (!(E <= R.first || R.second <= S))
        return true;
    return false;
  };

  for (auto &Cand : Candidates) {
    bool OK = true;
    for (InstSequence *Seq : Cand.Group->Members) {
      if (overlaps(Seq->StartIdx,
                   Seq->StartIdx + Seq->Length,
                   Occupied[Seq->BB])) {
        OK = false;
        break;
      }
    }
    if (!OK)
      continue;

    for (InstSequence *Seq : Cand.Group->Members)
      Occupied[Seq->BB].push_back(
          {Seq->StartIdx, Seq->StartIdx + Seq->Length});

    Selected.push_back(Cand);
  }

  // Step 6: create outlined functions + replacement plans
  std::unordered_map<BinaryBasicBlock *, std::vector<Replacement>> ReplsByBB;
  unsigned OutlinedId = 0;

  OutlineSafetyPolicy Policy(BC);

  constexpr unsigned MinSeqLen = 4;
  constexpr int CallRetCost = 2;      

  for (auto &Sel : Selected) {
    SequenceGroup *G = Sel.Group;
    InstSequence *Rep = G->Members.front();

    // profit gate 1: sequence length 
    if (Rep->Length < MinSeqLen)
      continue;

    // safety gate: correctness-first filter
    if (!Policy.isSafeSequence(*Rep->BB, Rep->StartIdx, Rep->Length))
      continue;

    // profit gate 2: rough saved instruction count
    // Saved per occurrence: (Len - 1) because we replace Len insns with 1 call.
    // Total saved: (Len - 1) * Occurrences - overhead(call+ret inside helper).
    const unsigned Occ = static_cast<unsigned>(G->Members.size());
    const int Saved = static_cast<int>((Rep->Length - 1) * Occ) - CallRetCost;

    if (Saved <= 0)
      continue;

    BinaryFunction *OutlinedFunc =
      BC.createInjectedBinaryFunction("outlined_func_" +
                                      std::to_string(OutlinedId++));

    std::vector<std::unique_ptr<BinaryBasicBlock>> NewBBs;
    auto EntryBBUP = OutlinedFunc->createBasicBlock();
    BinaryBasicBlock *EntryBB = EntryBBUP.get();
    NewBBs.push_back(std::move(EntryBBUP));

    OutlinedFunc->insertBasicBlocks(/*Start=*/nullptr, std::move(NewBBs),
                                    /*UpdateLayout=*/true,
                                    /*UpdateCFIState=*/false,
                                    /*RecomputeLandingPads=*/false);

    for (unsigned i = 0; i < Rep->Length; ++i) {
      MCInst Inst = Rep->BB->getInstructionAtIndex(Rep->StartIdx + i);

      stripAllAnnotations(BC, Inst);
      EntryBB->addInstruction(Inst);

      stripAllAnnotations(BC,
                        EntryBB->getInstructionAtIndex(EntryBB->size() - 1));
    }

    MCInst Ret;
    BC.MIB->createReturn(Ret);
    stripAllAnnotations(BC, Ret);
    EntryBB->addInstruction(Ret);

    const MCSymbol *TargetSym = OutlinedFunc->getSymbol();
    for (InstSequence *Seq : G->Members) {
      ReplsByBB[Seq->BB].push_back(
        Replacement{Seq->StartIdx, Seq->Length, TargetSym});
    }
  }


  // Step7: apply replacements per BB

  for (auto &KV : ReplsByBB) {
    BinaryBasicBlock *BB = KV.first;
    auto &Repls = KV.second;

    llvm::sort(Repls, [](const Replacement &A, const Replacement &B) {
      return A.Start > B.Start;
    });

  // strip on real instructions BEFORE rewrite
    for (unsigned i = 0; i < BB->size(); ++i) {
      llvm::MCInst &Ref = BB->getInstructionAtIndex(i);
      stripAllAnnotations(BC, Ref);
    }

  // snapshot
    std::vector<llvm::MCInst> Curr;
    Curr.reserve(BB->size());
    for (unsigned i = 0; i < BB->size(); ++i)
      Curr.push_back(BB->getInstructionAtIndex(i));

  // apply replacements
    for (const Replacement &R : Repls) {
      if (R.Start + R.Len > Curr.size())
        continue;

      Curr.erase(Curr.begin() + R.Start,
               Curr.begin() + R.Start + R.Len);

      llvm::MCInst Call;
      BC.MIB->createCall(Call, R.Target, BC.Ctx.get());
      stripAllAnnotations(BC, Call);
      Curr.insert(Curr.begin() + R.Start, Call);
    }

    while (BB->size() > 0)
      BB->eraseInstructionAtIndex(0);

    for (llvm::MCInst &I : Curr) {
      BB->addInstruction(I);
      stripAllAnnotations(BC,
                        BB->getInstructionAtIndex(BB->size() - 1));
    }
  }

  outs() << "[PostLinkOutlining] Done (no frame outlining)\n";

  return Error::success();
}