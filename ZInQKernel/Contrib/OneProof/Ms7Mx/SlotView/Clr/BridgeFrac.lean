import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.BridgeLam
import ZInQKernel.Contrib.OneProof.Ms7E3.Coordinate.Comparison

/-!
# The bridge on `Frac Λ`

* **`kHatEquivFracOO_fracLambda`** (PROVED): on `Frac Λ ⊆ KHat`, the bridge `KHat ≃ Frac OO` is
  the tree's `iotaO : Frac Λ →+* Frac OO` (both extend `lamToO` on `Λ`).

Provenance (c).
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (OO lamToO)
open ZInQ.Manuscript.RC.Rings (iotaO iotaO_algebraMap)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun (KHat)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

/-- **The bridge is `iotaO` on `Frac Λ`.** PROVED. -/
theorem kHatEquivFracOO_fracLambda (a : FractionRing Lambda) :
    kHatEquivFracOO (algebraMap (FractionRing Lambda) KHat a) = iotaO a := by
  have h : (kHatEquivFracOO.toRingHom.comp (algebraMap (FractionRing Lambda) KHat)) = iotaO :=
    IsLocalization.ringHom_ext (nonZeroDivisors Lambda) (RingHom.ext fun x => by
      change kHatEquivFracOO (algebraMap Lambda KHat x) = iotaO (algebraMap Lambda _ x)
      rw [kHatEquivFracOO_algebraMapLambda, iotaO_algebraMap])
  exact RingHom.congr_fun h a

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
