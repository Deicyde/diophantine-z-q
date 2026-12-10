import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.BudgetSrc
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ULim

/-!
# Central fibre lane, D: the central matrices of the family limit are ultralimits of stage matrices

For the family models `M : FamModels b` and `C = familyLimit M U hU`, the central old
differentials `cd0 C`, `cd1 C`, `cd2 C` (`φc b` of the limit matrices; trivial character, `t = 0`)
are the `mlim` (the ring-hom ultralimit of `ULim.lean`) of the stage matrices `M.c0 s`, `M.P s`,
`M.U s` under the stage central map `φcS b s : ℤ/2^s[t]/(tˢ)[G] → ℤ/2^s` (augmentation, then
`t ↦ 0`).

* `ev0`, `φcS`: the stage central map;
* `ulim_eq_ulimZ`: the topological ultralimit `ulim` of a sequence in `ℤ₂` is `ulimZ` of its
  reductions;
* **`phic_ulimGA`**: `φc b (ulimGA U hU x) = ulimZ U hU (s ↦ φcS b s (x s))`;
* **`cd0_familyLimit`, `cd1_familyLimit`, `cd2_familyLimit`**.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Filter
open ZInQ.Manuscript.RC.Limits (StageA stageMap ulim eventually_sub_ulim_mem)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA liftA stageMap_liftA aug_ulimGA
  ulimA_apply)
open ZInQ.Manuscript.RC.Determinant (aug SignGroup)
open ZInQ.Contrib.OneProof.MsFamilySelmer (FamModels)
open ZInQ.Contrib.OneProof.Ms7E3 (familyLimit)

/-- Evaluation at `t = 0` on a stage `ℤ/2^i[t]/(tⁱ)`. -/
def ev0 (i : ℕ) : StageA i →+* ZMod (2 ^ i) :=
  Ideal.Quotient.lift (Ideal.span {Polynomial.X ^ i}) (Polynomial.evalRingHom 0) (by
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      exact (show Subsingleton (ZMod 1) by infer_instance).elim _ _
    · simp [Polynomial.eval_mul, zero_pow h.ne'])

theorem ev0_mk (i : ℕ) (p : Polynomial (ZMod (2 ^ i))) :
    ev0 i (Ideal.Quotient.mk _ p) = p.eval 0 := rfl

/-- `t = 0` commutes with the stage map. -/
theorem ev0_stageMap (i : ℕ) (f : ZInQ.Manuscript.RC.Limits.Lambda) :
    ev0 i (stageMap i f) = PadicInt.toZModPow i (PowerSeries.constantCoeff f) := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    exact (show Subsingleton (ZMod 1) by infer_instance).elim _ _
  · show (PowerSeries.trunc i (PowerSeries.map (PadicInt.toZModPow i) f)).eval 0 = _
    rw [← Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc]
    simp only [h, ↓reduceIte, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]

variable (b : ℕ)

/-- **The stage central map** `ℤ/2^s[t]/(tˢ)[G] → ℤ/2^s`: augmentation, then `t ↦ 0`. -/
def φcS (s : ℕ) : MonoidAlgebra (StageA s) (SignGroup b) →+* ZMod (2 ^ s) :=
  (ev0 s).comp (aug (O := StageA s) (G := SignGroup b)).toRingHom

theorem toZModPow_stageEntry0 (s : ℕ) (y : MonoidAlgebra (StageA s) (SignGroup b)) :
    PadicInt.toZModPow s (PowerSeries.constantCoeff (liftA s (aug y))) = φcS b s y := by
  rw [← ev0_stageMap, stageMap_liftA]
  rfl

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)

theorem isOpen_span_two_pow (n : ℕ) : IsOpen ((Ideal.span {(2 : ℤ_[2]) ^ n} : Ideal ℤ_[2]) :
    Set ℤ_[2]) := by
  have : ((Ideal.span {(2 : ℤ_[2]) ^ n} : Ideal ℤ_[2]) : Set ℤ_[2]) =
      Metric.closedBall 0 ((2 : ℝ) ^ (-(n : ℤ))) := by
    ext x
    rw [SetLike.mem_coe, Metric.mem_closedBall, dist_zero_right]
    have h := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) x n
    push_cast at h
    exact h.symm
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall 0 (by positivity)

/-- **The topological ultralimit is `ulimZ` of the reductions.** -/
theorem ulim_eq_ulimZ (y : ℕ → ℤ_[2]) :
    ulim U y = ulimZ U hU (fun s => PadicInt.toZModPow s (y s)) := by
  apply (PadicInt.ext_of_toZModPow (p := 2)).mp
  intro n
  obtain ⟨s, hs1, hs2⟩ := ((eventually_sub_ulim_mem (isOpen_span_two_pow n) U y).and
    (ulimZ_spec U hU n (fun s => PadicInt.toZModPow s (y s)))).exists
  obtain ⟨hns, hs2⟩ := hs2
  have h1 : PadicInt.toZModPow n (y s) = PadicInt.toZModPow n (ulim U y) := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact_mod_cast hs1
  have h3 : ZMod.castHom (pow_dvd_pow 2 hns) (ZMod (2 ^ n)) (PadicInt.toZModPow s (y s)) =
      PadicInt.toZModPow n (y s) :=
    congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow n s hns)) (y s)
  rw [← hs2, h3, h1]

/-- **`φc` of a group-ring ultralimit is the `ulimZ` of the stage central values.** -/
theorem phic_ulimGA (x : ∀ i, MonoidAlgebra (StageA i) (SignGroup b)) :
    ZInQ.Contrib.OneProof.ClearingLeaf.φc b (ulimGA U hU x) =
      ulimZ U hU (fun s => φcS b s (x s)) := by
  show PowerSeries.constantCoeff (aug (ulimGA U hU x)) = _
  rw [aug_ulimGA hU x, ulimA_apply hU, ← ZInQ.Manuscript.RC.BaseZeroLimit.ulim_constantCoeff,
    ulim_eq_ulimZ U hU]
  congr 1
  funext s
  exact toZModPow_stageEntry0 b s (x s)

variable {b}

/-- **`d⁰` of the central old complex of the family limit is the ultralimit of the stage
matrices.** -/
theorem cd0_familyLimit (M : FamModels b) :
    cd0 (familyLimit M U hU) = mlim U hU (fun s => (M.c0 s).map (φcS b s)) := by
  funext a c
  exact phic_ulimGA b U hU (fun i => M.c0 i a c)

/-- The same for `d¹`. -/
theorem cd1_familyLimit (M : FamModels b) :
    cd1 (familyLimit M U hU) = mlim U hU (fun s => (M.P s).map (φcS b s)) := by
  funext a c
  exact phic_ulimGA b U hU (fun i => M.P i a c)

/-- The same for `d²`. -/
theorem cd2_familyLimit (M : FamModels b) :
    cd2 (familyLimit M U hU) = mlim U hU (fun s => (M.U s).map (φcS b s)) := by
  funext a c
  exact phic_ulimGA b U hU (fun i => M.U i a c)

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
