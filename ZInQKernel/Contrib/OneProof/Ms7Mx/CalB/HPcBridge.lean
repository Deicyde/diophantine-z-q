import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.ClusterC.Fields
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.CentralSplit

/-!
# The Kummer model's coordinate at `t = 0`

* `central_calZK_mul_calWK` (PROVED): `z_K(0) · w_K(0) = u_K(0)` for cluster C's Kummer model
  `z_K = a₀ e₁`, `w_K = b₀ δ e₂*`, `u_K = a₀ b₀ δ`, i.e. the right side of `CentralSpecValAt` is the
  central Kummer coordinate.

Kind: PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalB.HPc

open ZInQ.Contrib.CloudB3RC53.Torsion ZInQ.Contrib.OneProof.Ms3StageMaps
open ZInQ.Manuscript.RC.Wiring.KmIdent
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Contrib.OneProof.Ms7Mx.CalB.ClusterC (calZK calWK calUK)

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}
  {G : GenuineKummerData K E₀ hZ}
  {hfinite : ∀ n : ℤ, Module.Finite ℤ_[2] ((compactCentralComplex G).homology n)}
  {H : CalibrationCohomologyShape (compactCentralComplex G)}

/-- **The Kummer model's coordinate at `t = 0`**: `z_K(0) · w_K(0) = u_K(0)`. PROVED. -/
theorem central_calZK_mul_calWK (Z : CentralClassFunctional G hfinite H) :
    ZInQ.Manuscript.RC.central (calZK Z 0) * ZInQ.Manuscript.RC.central (calWK Z 0) =
      ZInQ.Manuscript.RC.central (calUK Z) := by
  simp only [calZK, calWK, calUK, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.central_mul]

end ZInQ.Contrib.OneProof.Ms7Mx.CalB.HPc
