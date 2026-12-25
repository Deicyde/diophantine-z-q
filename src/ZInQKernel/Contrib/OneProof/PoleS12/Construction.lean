import ZInQKernel.Contrib.OneProof.PoleS12.Realization
import ZInQKernel.Contrib.OneProof.PoleS12.CountS12
import ZInQKernel.Contrib.OneProof.PoleS12.GoodUnram

/-!
# The dimension-three count and the simultaneous construction

`dimThreeCount : DimThreeCount` and `simultaneousConstruction : SimultaneousConstruction`, moved
unchanged from `ZInQKernel/Contrib/OneProof/PoleCompletenessFromRCGenuine.lean`, which was not
otherwise used by the solution.
-/

namespace ZInQ.Manuscript.PoleS12

open ZInQ.Manuscript.PoleRC

/-- **The dimension-three count** (tex L1061–1074), proved: S12's `par:descent` with every local
condition in Lean. -/
theorem dimThreeCount : DimThreeCount := dimThreeCount_S12 localGoodUnram

/-- **The simultaneous construction** (tex L1033–1074), proved (S12's `par:simultaneous-matrices`
and `par:descent`). -/
theorem simultaneousConstruction : SimultaneousConstruction :=
  simultaneousConstruction_of matrixRealization dimThreeCount

end ZInQ.Manuscript.PoleS12
