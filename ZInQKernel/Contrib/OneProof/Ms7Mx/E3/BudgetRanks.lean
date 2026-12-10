import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.BudgetSrc
import ZInQKernel.Contrib.OneProof.Ms3StageMaps.DiskAlgebra

/-!
# The central Smith ranks from the fixed-field budget

The exact sequence in (5.7d) gives rank one in degrees one and two and rank zero in
degree three. For the old complex of the dimensions in Lemma 9.7, rank-nullity then
forces the three central differential ranks used to obtain the constant Smith bases in
Proposition 9.8 (`diophantine_zq.tex`, lines 5355–5392 and 5522–5530).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms3StageMaps (length_padicInt_top)

private theorem finrank_zero_of_length_lt_top {M : Type} [AddCommGroup M] [Module ℤ_[2] M]
    (hM : Module.length ℤ_[2] M < ⊤) : Module.finrank ℤ_[2] M = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro x
  by_contra h
  have hi : Function.Injective (LinearMap.toSpanSingleton ℤ_[2] M x) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    exact h ⟨r, hr0, by rwa [LinearMap.toSpanSingleton_apply] at hr⟩
  have hle := Module.length_le_of_injective _ hi
  rw [length_padicInt_top] at hle
  exact hM.not_ge hle

/-- The cohomological ranks of the central old complex follow from the fixed-field exact
sequence and the finite lengths of the moving term and the terminal cohomology. -/
theorem BudgetSrc.centralFinranks {b dK hK cE tK : ℕ}
    {C : FullPreComplex (MonoidAlgebra Lam (SignGroup b))}
    (h : BudgetSrc C dK hK cE tK) :
    Module.finrank ℤ_[2] (Hc1 C) = 1 ∧
    Module.finrank ℤ_[2] (Hc2 C) = 1 ∧
    Module.finrank ℤ_[2] (Hc3 C) = 0 := by
  obtain ⟨_, H1C, H2C, J, H3C, _, _, _, _, _, _, _, _, e, i, j, _, l,
    ⟨hi, hij, _, _, hl⟩, _, ht3, _, hJ, hr1, hr2⟩ := h
  refine ⟨e.finrank_eq.trans hr1, ?_, ?_⟩
  · have hJ' : Module.length ℤ_[2] J < ⊤ := by
      apply hJ.trans_lt
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using ENat.natCast_lt_top (2 * cE)
    have hj : Module.finrank ℤ_[2] (LinearMap.range j) = 0 :=
      finrank_zero_of_length_lt_top
        ((Module.length_le_of_injective _ (LinearMap.range j).subtype_injective).trans_lt hJ')
    have hsum := (LinearMap.ker j).finrank_quotient_add_finrank
    rw [j.quotKerEquivRange.finrank_eq, hj, hij.linearMap_ker_eq,
      LinearMap.finrank_range_of_inj hi, zero_add, hr2] at hsum
    exact hsum.symm
  · apply finrank_zero_of_length_lt_top
    apply (Module.length_le_of_surjective l hl).trans_lt
    rw [ht3]
    exact ENat.natCast_lt_top tK

private theorem finrank_homAt_add {L M P : Type}
    [AddCommGroup L] [Module ℤ_[2] L]
    [AddCommGroup M] [Module ℤ_[2] M] [Module.Finite ℤ_[2] M]
    [AddCommGroup P] [Module ℤ_[2] P]
    (f : L →ₗ[ℤ_[2]] M) (g : M →ₗ[ℤ_[2]] P) (hgf : g.comp f = 0) :
    Module.finrank ℤ_[2] (HomAt f g) + Module.finrank ℤ_[2] (LinearMap.range f) =
      Module.finrank ℤ_[2] (LinearMap.ker g) := by
  let K := LinearMap.ker g
  let B := (LinearMap.range f).comap K.subtype
  have hB : B.map K.subtype = LinearMap.range f := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · rintro ⟨y, rfl⟩
      have hy : f y ∈ K := by
        change g (f y) = 0
        exact LinearMap.congr_fun hgf y
      exact ⟨⟨f y, hy⟩, ⟨y, rfl⟩, rfl⟩
  have hsum := B.finrank_quotient_add_finrank
  rw [(Submodule.equivMapOfInjective K.subtype K.subtype_injective B).finrank_eq, hB] at hsum
  exact hsum

private theorem toLin'_comp_eq_zero {I J K : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix J I ℤ_[2]) (B : Matrix K J ℤ_[2]) (h : B * A = 0) :
    (Matrix.toLin' B).comp (Matrix.toLin' A) = 0 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
    Matrix.mulVec_mulVec, h, Matrix.zero_mulVec, LinearMap.zero_apply]

/-- Rank-nullity in degrees three, two and one, in that order, derives the central
differential ranks from (5.7), giving the Smith construction the ranks it needs. -/
theorem BudgetSrc.rankPattern {b dK hK cE tK : ℕ}
    {C : FullPreComplex (MonoidAlgebra Lam (SignGroup b))}
    (hY0 : C.Y.map (augR b) = 0) (hT0 : C.T.map (augR b) = 0)
    (h : BudgetSrc C dK hK cE tK) : RankPattern C hY0 hT0 := by
  let A := (C.map (augR b)).old hY0 hT0
  have h10 : cd1 C * cd0 C = 0 := by
    rw [← old_d1_central C hY0 hT0, ← old_d0_central C hY0 hT0, ← Matrix.map_mul,
      A.d1_d0, Matrix.map_zero _ (map_zero _)]
  have h21 : cd2 C * cd1 C = 0 := by
    rw [← old_d2_central C hY0 hT0, ← old_d1_central C hY0 hT0, ← Matrix.map_mul,
      A.d2_d1, Matrix.map_zero _ (map_zero _)]
  obtain ⟨hH1, hH2, hH3⟩ := h.centralFinranks
  let f0 := Matrix.toLin' (cd0 C)
  let f1 := Matrix.toLin' (cd1 C)
  let f2 := Matrix.toLin' (cd2 C)
  let f3 : (Fin C.m2 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]) := 0
  have h1 := finrank_homAt_add f0 f1 (toLin'_comp_eq_zero _ _ h10)
  have h2 := finrank_homAt_add f1 f2 (toLin'_comp_eq_zero _ _ h21)
  have h3 := finrank_homAt_add f2 f3 (by simp [f3])
  change Module.finrank ℤ_[2] (Hc1 C) + (cd0 C).rank =
    Module.finrank ℤ_[2] (LinearMap.ker f1) at h1
  change Module.finrank ℤ_[2] (Hc2 C) + (cd1 C).rank =
    Module.finrank ℤ_[2] (LinearMap.ker f2) at h2
  change Module.finrank ℤ_[2] (Hc3 C) + (cd2 C).rank =
    Module.finrank ℤ_[2] (LinearMap.ker f3) at h3
  have hr3 : Module.finrank ℤ_[2] (LinearMap.ker f3) = C.m2 := by
    simp [f3, Module.finrank_fintype_fun_eq_card]
  have hr1 := (LinearMap.ker f1).finrank_quotient_add_finrank
  rw [f1.quotKerEquivRange.finrank_eq, Module.finrank_fintype_fun_eq_card] at hr1
  change (cd1 C).rank + Module.finrank ℤ_[2] (LinearMap.ker f1) = Fintype.card C.D1 at hr1
  simp only [FullPreComplex.D1, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hr1
  have hr2 := (LinearMap.ker f2).finrank_quotient_add_finrank
  rw [f2.quotKerEquivRange.finrank_eq, Module.finrank_fintype_fun_eq_card] at hr2
  change (cd2 C).rank + Module.finrank ℤ_[2] (LinearMap.ker f2) = Fintype.card C.D2 at hr2
  simp only [FullPreComplex.D2, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hr2
  unfold RankPattern
  rw [old_d0_central, old_d1_central, old_d2_central]
  exact ⟨by omega, by omega, by omega⟩

/-- Construct the constant central Smith bases from the budget of the same old complex. -/
theorem BudgetSrc.nonempty_smithData {b dK hK cE tK : ℕ}
    {C : FullPreComplex (MonoidAlgebra Lam (SignGroup b))}
    (hY0 : C.Y.map (augR b) = 0) (hT0 : C.T.map (augR b) = 0)
    (h : BudgetSrc C dK hK cE tK) : Nonempty (ClrSmithData C hY0 hT0) :=
  nonempty_clrSmithData C hY0 hT0 (h.rankPattern hY0 hT0)

end ZInQ.Contrib.OneProof.Ms7Mx.E3
