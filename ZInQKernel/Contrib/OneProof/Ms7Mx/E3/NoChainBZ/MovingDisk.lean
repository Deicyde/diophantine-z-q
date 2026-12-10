import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.DiskLimit
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.MovingFrob
import ZInQKernel.Contrib.OneProof.Ms2Calibration.MovingTrace

/-!
# Rank 10, Phase 2: the moving-pair disk at a stage, and its bounded valuation

* **`det_twoPlaceBlock_movFr`**: the stage disk `twoPlaceBlock (movFr …) r 1 1` has determinant the
  integer `(r (r + 1 − a_r))²` (D2's `movFr_trace`, `movFr_det`);
* **`not_dvd_moving_det`**: the moving character's trace bound (`TraceBounds`, its fourth clause)
  and `r` odd give `¬ 2^(2 c_E + 1) ∣ (r (r + 1 − a_r))²`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms3StageInverseD2 (movFr movFr_trace movFr_det)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (C : TateCoef (Ecurve ℓ)) (s : ℕ) {k : Type} [CommRing k]
  (φ : StageRing s →+* k)

/-- **The moving-pair stage disk has an integer determinant** `(r (r + 1 − a_r))²`. -/
theorem det_twoPlaceBlock_movFr (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace (Ecurve ℓ))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hgood : ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) r) :
    (ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock (movFr C s φ r) (r : k) 1 1).det =
      ((((r : ℤ) * ((r : ℤ) + 1 - (Ecurve ℓ).LFunction r)) ^ 2 : ℤ) : k) := by
  have htr : (movFr C s φ r).trace = (((Ecurve ℓ).LFunction r : ℤ) : k) := by
    rw [movFr_trace C s φ hT hr hr2 hgood]
    simp only [map_intCast]
    rfl
  rw [det_twoPlaceBlock_one, det_sub_smul_one_fin_two _ _ _ htr (movFr_det C s φ hr hr2)]
  push_cast
  ring

omit [(Ecurve ℓ).IsElliptic] in
/-- **The trace bound bounds the valuation of the moving determinant.** -/
theorem not_dvd_moving_det {cE r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hb : ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE r) :
    ¬ (2 : ℤ) ^ (2 * cE + 1) ∣ ((r : ℤ) * ((r : ℤ) + 1 - (Ecurve ℓ).LFunction r)) ^ 2 := by
  apply not_two_pow_dvd_sq (r : ℤ) _ cE
  · exact_mod_cast hr.odd_of_ne_two hr2
  · exact hb.2.2.2

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
