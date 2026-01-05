#ifndef BOLT_PASSES_POSTLINKOUTLINING_H
#define BOLT_PASSES_POSTLINKOUTLINING_H

#include "bolt/Passes/BinaryPasses.h"

namespace llvm {

namespace bolt {

/// the pass I work on
class PostLinkOutlining : public BinaryFunctionPass {
public:
  explicit PostLinkOutlining(const cl::opt<bool> &PrintPass)
    : BinaryFunctionPass(PrintPass){}

  const char *getName() const override { return "post-link-outlining"; }

  Error runOnFunctions(BinaryContext &BC) override;
};

}   // namespace bolt
}   // namespace llvm

#endif // BOLT_PASSES_POSTLINKOUTLINING_H