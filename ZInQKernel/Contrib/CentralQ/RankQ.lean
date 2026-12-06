import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeHEquiv

/-!
# Rank 10 `central`, part (a1): ranks of matrix cohomology under `ℤ₂ → ℚ₂`

For an integral matrix `A`, `mq A` is its image over `ℚ₂`.

* `isLocalizedModule_rangeMap`: the inclusion `range A → range (mq A)` is a localization at the
  nonzero divisors of `ℤ₂` (clear denominators);
* `finrank_range_mq`, `finrank_ker_mq`, `finrank_coker_mq`: the ranks of the range, the kernel and
  the cokernel agree over `ℤ₂` and `ℚ₂`;
* `finrank_HK_mq`: the rank of the cohomology `HK (lin A) (lin B)` (`B * A = 0`) agrees over `ℤ₂` and
  `ℚ₂`; `finrank_HK_zero_mq` is the top-degree (cokernel) form.

Kinds: definitions and PROVED theorems. No arithmetic input.
-/

noncomputable section

namespace ZInQ.Contrib.CentralQ

open Module Matrix nonZeroDivisors
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (HK lin comapRangeEquiv)

section Generic

variable {R : Type} [CommRing R] [HasRankNullity.{0} R] [StrongRankCondition R]
  {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃]

omit [StrongRankCondition R] in
/-- `rank HK f g + rank (range f) = rank (ker g)` for `g ∘ f = 0`. PROVED. -/
theorem finrank_HK_add_range {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (h : g ∘ₗ f = 0)
    [Module.Finite R (LinearMap.ker g)] :
    finrank R (HK f g) + finrank R (LinearMap.range f) = finrank R (LinearMap.ker g) := by
  have hq := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range f).comap (LinearMap.ker g).subtype)
  rw [(comapRangeEquiv h).finrank_eq] at hq
  exact hq

end Generic

section Rat

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-- The image over `ℚ₂` of an integral matrix. -/
abbrev mq (A : Matrix κ ι ℤ_[2]) : Matrix κ ι ℚ_[2] := A.map PadicInt.Coe.ringHom

/-- The coordinatewise inclusion `ℤ₂^ι → ℚ₂^ι`. -/
def incl (ι : Type) : (ι → ℤ_[2]) →ₗ[ℤ_[2]] (ι → ℚ_[2]) where
  toFun v i := (v i : ℚ_[2])
  map_add' v w := funext fun i => PadicInt.coe_add (v i) (w i)
  map_smul' a v := funext fun i => by
    change ((a * v i : ℤ_[2]) : ℚ_[2]) = a • ((v i : ℤ_[2]) : ℚ_[2])
    rw [Algebra.smul_def, PadicInt.coe_mul]
    rfl

omit [Fintype ι] [DecidableEq ι] in
theorem incl_apply (v : ι → ℤ_[2]) (i : ι) : incl ι v i = (v i : ℚ_[2]) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem incl_injective : Function.Injective (incl ι) := fun _ _ h =>
  funext fun i => Subtype.ext (congrFun h i)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem mulVec_incl (A : Matrix κ ι ℤ_[2]) (v : ι → ℤ_[2]) :
    mq A *ᵥ incl ι v = incl κ (A *ᵥ v) :=
  funext fun i => (RingHom.map_mulVec PadicInt.Coe.ringHom A v i).symm

omit [DecidableEq ι] in
/-- Every rational vector has a nonzero integral multiple. PROVED. -/
theorem exists_integral_multiple (w : ι → ℚ_[2]) :
    ∃ c : ℤ_[2]⁰, ∃ v : ι → ℤ_[2], incl ι v = (c : ℤ_[2]) • w := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples ℤ_[2]⁰ Finset.univ w
  choose v hv using fun i => hb i (Finset.mem_univ i)
  exact ⟨b, v, funext fun i => hv i⟩

/-- The inclusion of the integral range into the rational range. -/
def rangeMap (A : Matrix κ ι ℤ_[2]) :
    LinearMap.range (Matrix.toLin' A) →ₗ[ℤ_[2]] LinearMap.range (Matrix.toLin' (mq A)) where
  toFun x := ⟨incl κ x.1, by
    obtain ⟨v, hv⟩ := x.2
    refine ⟨incl ι v, ?_⟩
    rw [Matrix.toLin'_apply, mulVec_incl, ← hv, Matrix.toLin'_apply]⟩
  map_add' x y := Subtype.ext ((incl κ).map_add x.1 y.1)
  map_smul' a x := Subtype.ext ((incl κ).map_smul a x.1)

omit [Fintype κ] [DecidableEq κ] in
/-- **The rational range is the localization of the integral range.** PROVED. -/
theorem isLocalizedModule_rangeMap (A : Matrix κ ι ℤ_[2]) :
    IsLocalizedModule ℤ_[2]⁰ (rangeMap A) := by
  refine ⟨fun c => ?_, fun y => ?_, fun {x₁ x₂} h => ?_⟩
  · have hc : algebraMap ℤ_[2] ℚ_[2] (c : ℤ_[2]) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors c.2
    rw [Module.End.isUnit_iff]
    refine ⟨fun y z hyz => ?_, fun y => ?_⟩
    · have h2 : ((c : ℤ_[2]) • y : LinearMap.range (Matrix.toLin' (mq A))) = (c : ℤ_[2]) • z := hyz
      apply Subtype.ext
      have h3 := congrArg Subtype.val h2
      rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
        ← algebraMap_smul ℚ_[2] (c : ℤ_[2]) (y : κ → ℚ_[2]),
        ← algebraMap_smul ℚ_[2] (c : ℤ_[2]) (z : κ → ℚ_[2])] at h3
      exact smul_right_injective _ hc h3
    · refine ⟨(algebraMap ℤ_[2] ℚ_[2] (c : ℤ_[2]))⁻¹ • y, ?_⟩
      change (c : ℤ_[2]) • ((algebraMap ℤ_[2] ℚ_[2] (c : ℤ_[2]))⁻¹ • y) = y
      apply Subtype.ext
      rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
        ← algebraMap_smul ℚ_[2] (c : ℤ_[2]), smul_smul, mul_inv_cancel₀ hc, one_smul]
  · obtain ⟨w, hw⟩ := y.2
    obtain ⟨c, v, hv⟩ := exists_integral_multiple w
    refine ⟨(⟨Matrix.toLin' A v, v, rfl⟩, c), ?_⟩
    apply Subtype.ext
    change (c : ℤ_[2]) • (y : κ → ℚ_[2]) = incl κ (Matrix.toLin' A v)
    rw [Matrix.toLin'_apply, ← mulVec_incl, hv, ← hw, Matrix.toLin'_apply,
      ← algebraMap_smul ℚ_[2] (c : ℤ_[2]) w, ← algebraMap_smul ℚ_[2] (c : ℤ_[2]),
      Matrix.mulVec_smul]
  · refine ⟨1, ?_⟩
    rw [one_smul, one_smul]
    exact Subtype.ext (incl_injective (congrArg Subtype.val h))

omit [Fintype κ] [DecidableEq κ] in
/-- **The rank of the range is the same over `ℤ₂` and `ℚ₂`.** PROVED. -/
theorem finrank_range_mq (A : Matrix κ ι ℤ_[2]) :
    finrank ℚ_[2] (LinearMap.range (Matrix.toLin' (mq A))) =
      finrank ℤ_[2] (LinearMap.range (Matrix.toLin' A)) := by
  have := isLocalizedModule_rangeMap A
  rw [IsFractionRing.finrank_right_eq ℤ_[2] ℚ_[2]]
  exact IsLocalizedModule.finrank_eq ℤ_[2]⁰ (rangeMap A) le_rfl

omit [Fintype κ] [DecidableEq κ] in
/-- The rank of the kernel is the same over `ℤ₂` and `ℚ₂`. PROVED. -/
theorem finrank_ker_mq (A : Matrix κ ι ℤ_[2]) :
    finrank ℚ_[2] (LinearMap.ker (Matrix.toLin' (mq A))) =
      finrank ℤ_[2] (LinearMap.ker (Matrix.toLin' A)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (mq A))
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  rw [finrank_range_mq] at h1
  simp only [Module.finrank_fintype_fun_eq_card] at h1 h2
  omega

omit [DecidableEq κ] in
/-- The rank of the cokernel is the same over `ℤ₂` and `ℚ₂`. PROVED. -/
theorem finrank_coker_mq (A : Matrix κ ι ℤ_[2]) :
    finrank ℚ_[2] ((κ → ℚ_[2]) ⧸ LinearMap.range (Matrix.toLin' (mq A))) =
      finrank ℤ_[2] ((κ → ℤ_[2]) ⧸ LinearMap.range (Matrix.toLin' A)) := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (Matrix.toLin' (mq A)))
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (Matrix.toLin' A))
  rw [finrank_range_mq] at h1
  simp only [Module.finrank_fintype_fun_eq_card] at h1 h2
  omega

omit [Fintype μ] [DecidableEq μ] in
theorem toLin'_comp_eq_zero {R : Type} [CommRing R] {A : Matrix κ ι R} {B : Matrix μ κ R}
    (h : B * A = 0) : Matrix.toLin' B ∘ₗ Matrix.toLin' A = 0 := by
  rw [← Matrix.toLin'_mul, h, map_zero]

omit [Fintype μ] [DecidableEq μ] in
/-- **The rank of matrix cohomology is the same over `ℤ₂` and `ℚ₂`.** PROVED. -/
theorem finrank_HK_mq (A : Matrix κ ι ℤ_[2]) (B : Matrix μ κ ℤ_[2]) (h : B * A = 0) :
    finrank ℚ_[2] (HK (Matrix.toLin' (mq A)) (Matrix.toLin' (mq B))) =
      finrank ℤ_[2] (HK (Matrix.toLin' A) (Matrix.toLin' B)) := by
  have hq : mq B * mq A = 0 := by rw [← Matrix.map_mul, h, Matrix.map_zero _ (map_zero _)]
  have h1 := finrank_HK_add_range (toLin'_comp_eq_zero hq)
  have h2 := finrank_HK_add_range (R := ℤ_[2]) (toLin'_comp_eq_zero h)
  rw [finrank_range_mq, finrank_ker_mq] at h1
  omega

omit [DecidableEq κ] in
/-- The top-degree form: cohomology into a zero target is the cokernel. PROVED. -/
theorem finrank_HK_zero_mq (A : Matrix κ ι ℤ_[2]) {Z : Type} [AddCommGroup Z] [Module ℤ_[2] Z] :
    finrank ℚ_[2] ((κ → ℚ_[2]) ⧸ LinearMap.range (Matrix.toLin' (mq A))) =
      finrank ℤ_[2] (HK (Matrix.toLin' A) (0 : (κ → ℤ_[2]) →ₗ[ℤ_[2]] Z)) := by
  rw [finrank_coker_mq]
  have h1 := finrank_HK_add_range (R := ℤ_[2]) (f := Matrix.toLin' A)
    (g := (0 : (κ → ℤ_[2]) →ₗ[ℤ_[2]] Z)) (LinearMap.zero_comp _)
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (Matrix.toLin' A))
  have h3 : finrank ℤ_[2] (LinearMap.ker (0 : (κ → ℤ_[2]) →ₗ[ℤ_[2]] Z)) =
      finrank ℤ_[2] (κ → ℤ_[2]) := by
    rw [LinearMap.ker_zero, finrank_top]
  omega

end Rat

end ZInQ.Contrib.CentralQ
