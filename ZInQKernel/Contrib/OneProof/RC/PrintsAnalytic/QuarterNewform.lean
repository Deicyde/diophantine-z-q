import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.QuarterFricke
import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.TwistedFE
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.HeckeSlash.LevelSupported

/-! The bad-prime eigenvalues at level 24 give the Fricke sign at level 48. -/

open HeckeRing.GL2 UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open ZInQ.Manuscript.RC.PrintsAnalytic
open scoped MatrixGroups ModularForm Pointwise

noncomputable section
namespace ZInQ.Manuscript.LevelTwentyFour

private def offset (p : ℕ) (b : Fin p) := GeneralLinearGroup.map (algebraMap ℚ ℝ) (upperTriRep p b)

private theorem offset_val (p : ℕ) (b : Fin p) :
    (offset p b).val = !![(1 : ℝ), (b.val : ℝ); 0, (p : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [offset]

private theorem offset_slash (F : ℍ → ℂ) (p : ℕ) (b : Fin p) :
    F ∣[(2 : ℤ)] upperTriRep p b = F ∣[(2 : ℤ)] offset p b := rfl

private theorem bad_sum (f : Newform 24 2) {p : ℕ} [NeZero p] (hp : p.Prime) (h : p ∣ 24) :
    (∑ i : Fin p, ⇑f.toCuspForm ∣[(2 : ℤ)] offset p i) =
      (qExpansion 1 f.toCuspForm).coeff p • ⇑f.toCuspForm := by
  simp only [← offset_slash, ← heckeSlashUpperTri_def]
  rw [← coe_heckeTCuspNat_of_primeFactors_subset 2 p (Nat.primeFactors_mono h (by decide)),
    f.heckeTCuspNat_eq_qExpansion_coeff_smul hp, FunLike.coe_smul]

theorem trans_val (x : ℝ) : (trans x).val = !![1, x; 0, 1] := rfl

private theorem half_period (f : Newform 24 2) (h2 : (qExpansion 1 f.toCuspForm).coeff 2 = 0) :
    ⇑f.toCuspForm ∣[(2 : ℤ)] trans (-1/2) = -⇑f.toCuspForm := by
  have h := bad_sum f Nat.prime_two (by decide)
  rw [Fin.sum_univ_two, h2, zero_smul] at h
  have hm : trans (-1/2) * offset 2 1 = offset 2 0 := by
    apply Units.ext
    norm_num [offset_val, trans_val, Matrix.mul_fin_two]
  rw [← hm, SlashAction.slash_mul] at h
  have he : (⇑f.toCuspForm ∣[(2 : ℤ)] trans (-1/2) + ⇑f.toCuspForm) ∣[(2 : ℤ)] offset 2 1 = 0 := by
    rw [SlashAction.add_slash, h]
  have e := congrArg (fun a : ℍ → ℂ => a ∣[(2 : ℤ)] (offset 2 1)⁻¹) he
  apply eq_neg_of_add_eq_zero_left
  simpa only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
    SlashAction.zero_slash] using e

private theorem uthree (f : Newform 24 2) (h3 : (qExpansion 1 f.toCuspForm).coeff 3 = -1) :
    ⇑f.toCuspForm ∣[(2 : ℤ)] up 0 + ⇑f.toCuspForm ∣[(2 : ℤ)] up 1 +
      ⇑f.toCuspForm ∣[(2 : ℤ)] up 2 = -⇑f.toCuspForm := by
  have h := bad_sum f Nat.prime_three (by decide)
  have hv (x : ℝ) : (up x).val = !![1, x; 0, 3] := rfl
  have hm : ∀ i : Fin 3, offset 3 i = up (i.val : ℝ) := by
    intro i
    apply Units.ext
    norm_num [offset_val, hv]
  rw [Fin.sum_univ_three, h3, neg_one_smul, hm, hm, hm] at h
  simpa [add_assoc] using h

/-- The quarter-period translate of the level-24 newform has Fricke eigenvalue
`-1` at level 48. Only the second and third Fourier coefficients are needed. -/
theorem quarter_fricke_newform (f : Newform 24 2) (hχ : f.χ = 1)
    (h2 : (qExpansion 1 f.toCuspForm).coeff 2 = 0)
    (h3 : (qExpansion 1 f.toCuspForm).coeff 3 = -1) :
    (⇑f.toCuspForm ∣[(2 : ℤ)] trans (1/4)) ∣[(2 : ℤ)] TauCeti.frickeGL ℝ 48 =
      -(⇑f.toCuspForm ∣[(2 : ℤ)] trans (1/4)) := by
  have e48 : TauCeti.frickeGL ℝ 48 = at48 := by
    apply Units.ext
    rw [TauCeti.coe_frickeGL]
    change _ = !![(0 : ℝ), -1; 48, 0]
    norm_num
  have e24 : TauCeti.frickeGL ℝ 24 = at24 := by
    apply Units.ext
    rw [TauCeti.coe_frickeGL]
    change _ = !![(0 : ℝ), -1; 24, 0]
    norm_num
  rw [e48]
  refine quarter_fricke (TwistedFE.slash_Gamma0_of_newform f hχ) (uthree f h3) ?_ (half_period f h2)
  have he := TwistedFE.normalizer_smul_slash_frickeGL_of_newform f hχ
  rw [TauCeti.atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul, e24] at he
  rcases f.frickeSign_eq_one_or_neg_one hχ with hs | hs
  · left; rwa [hs, one_smul] at he
  · right; rwa [hs, neg_one_smul] at he

end ZInQ.Manuscript.LevelTwentyFour

#print axioms ZInQ.Manuscript.LevelTwentyFour.quarter_fricke_newform
