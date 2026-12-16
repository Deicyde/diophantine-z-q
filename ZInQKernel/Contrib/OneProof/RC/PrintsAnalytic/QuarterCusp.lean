import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.QuarterNewform

/-! A level-48 cusp form obtained by translating by a quarter period. -/

open HeckeRing.GL2 UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open ZInQ.Manuscript.RC.PrintsAnalytic
open scoped MatrixGroups ModularForm Pointwise

noncomputable section
namespace ZInQ.Manuscript.LevelTwentyFour

private theorem diag_mod_four (a b c d : ℤ) (h : a * d - b * (48 * c) = 1) :
    ∃ w : ℤ, d - a = 4 * w := by
  have hh := congrArg (fun x : ℤ => (x : ZMod 4)) h
  change (((a * d - b * (48 * c) : ℤ)) : ZMod 4) = ((1 : ℤ) : ZMod 4) at hh
  push_cast at hh
  rw [show (48 : ZMod 4) = 0 by decide, zero_mul, mul_zero, sub_zero] at hh
  have t : ∀ x y : ZMod 4, x * y = 1 → x = y := by decide
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub a d 4).mp (t _ _ hh)

private theorem quarter_conjugation : (Gamma0 48).map (mapGL ℝ) ≤
    ConjAct.toConjAct (trans (1/4))⁻¹ • (Gamma0 24).map (mapGL ℝ) := by
  intro g hg
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  obtain ⟨c, hc⟩ : ((48 : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  push_cast at hc
  have hd := Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) ℤ)
  rw [Matrix.SpecialLinearGroup.det_coe, hc] at hd
  obtain ⟨w, hw⟩ := diag_mod_four _ _ _ _ hd.symm
  let δ : SL(2, ℤ) := ⟨!![γ 0 0 + 12*c, γ 0 1 + w - 3*c; 48*c, γ 1 1 - 12*c], by
    rw [det_fin_two_of]
    linear_combination -hd + 12 * c * hw⟩
  have hm : δ ∈ Gamma0 24 := by
    rw [Gamma0_mem]
    change (((48 * c : ℤ)) : ZMod 24) = 0
    push_cast
    rw [show (48 : ZMod 24) = 0 by decide, zero_mul]
  refine ⟨δ, hm, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  have hv : (δ : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 0 0 + 12*c, γ 0 1 + w - 3*c; 48*c, γ 1 1 - 12*c] := rfl
  have hwR : (γ 1 1 : ℝ) - γ 0 0 = 4 * w := by exact_mod_cast hw
  ext i j
  rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, trans_val,
    mapGL_coe_matrix, mapGL_coe_matrix]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hv, hc] <;>
    first | ring1 | linear_combination -hwR / 4

/-- The translated function, at the smaller level obtained by conjugation. -/
def quarterForm (f : Newform 24 2) (hχ : f.χ = 1) : CuspForm ((Gamma1 48).map (mapGL ℝ)) 2 :=
  let f₀ := TauCeti.cuspFormCharSpaceOneEquiv 24 2
    ⟨f.toCuspForm, by have h := f.mem_charSpace; rwa [hχ] at h⟩
  let hΓ : Gamma1 48 ≤ Gamma0 48 := fun γ hγ => Gamma0_mem.mpr ((Gamma1_mem _ γ).mp hγ).2.2
  CuspForm.restrict ((Subgroup.map_mono hΓ).trans quarter_conjugation)
    (CuspForm.translate f₀ (trans (1/4)))

theorem quarterForm_coe (f : Newform 24 2) (hχ : f.χ = 1) :
    ⇑(quarterForm f hχ) = ⇑f.toCuspForm ∣[(2 : ℤ)] trans (1/4) := by
  unfold quarterForm
  rw [CuspForm.coe_restrict, CuspForm.coe_translate, TauCeti.coe_cuspFormCharSpaceOneEquiv_apply]

theorem quarterForm_invariant (f : Newform 24 2) (hχ : f.χ = 1) (γ : Gamma0 48) :
    ⇑(quarterForm f hχ) ∣[(2 : ℤ)] mapGL ℝ (γ : SL(2, ℤ)) = ⇑(quarterForm f hχ) := by
  have hx := quarter_conjugation (Subgroup.mem_map_of_mem (mapGL ℝ) γ.property)
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul] at hx
  obtain ⟨δ, hδ, he⟩ := Subgroup.mem_map.mp hx
  rw [eq_mul_inv_iff_mul_eq] at he
  rw [quarterForm_coe, ← SlashAction.slash_mul, ← he, SlashAction.slash_mul,
    TwistedFE.slash_Gamma0_of_newform f hχ ⟨δ, hδ⟩]

/-- The Fourier coefficients acquire the factor `iⁿ` under the quarter shift. -/
theorem quarterForm_coeff (f : Newform 24 2) (hχ : f.χ = 1) (n : ℕ) :
    (qExpansion 1 (quarterForm f hχ)).coeff n = Complex.I ^ n * nfCoeff f n := by
  have : Fact (IsCusp OnePoint.infty ((Gamma1 24).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map 24)⟩
  have key : ∀ z : ℍ, HasSum (fun m : ℕ => (Complex.I ^ m * nfCoeff f m) •
      Function.Periodic.qParam 1 (z : ℂ) ^ m) (quarterForm f hχ z) := by
    intro z
    have hpos : 0 < (trans (1/4)).val.det := by rw [trans_val, det_fin_two_of]; norm_num
    have htr : trans (1/4) • z = (1/4 : ℝ) +ᵥ z := by
      apply UpperHalfPlane.ext
      rw [coe_smul_of_det_pos (by rw [GeneralLinearGroup.val_det_apply]; exact hpos), coe_vadd]
      simp [num, denom, trans_val, add_comm]
    have hq : Function.Periodic.qParam 1 (((1/4 : ℝ) +ᵥ z : ℍ) : ℂ) =
        Complex.I * Function.Periodic.qParam 1 (z : ℂ) := by
      rw [← Complex.exp_pi_div_two_mul_I]
      simp only [Function.Periodic.qParam, coe_vadd, Complex.ofReal_one, div_one, ← Complex.exp_add]
      push_cast
      ring_nf
    have ha : quarterForm f hχ z = f.toCuspForm ((1/4 : ℝ) +ᵥ z) := by
      rw [quarterForm_coe, ModularForm.slash_apply, σ_eq_refl_of_det_pos hpos, htr]
      simp [denom, trans_val, GeneralLinearGroup.val_det_apply, det_fin_two_of]
    rw [ha]
    refine (ModularForm.hasSum_qExpansion f.toCuspForm one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map 24) ((1/4 : ℝ) +ᵥ z)).congr_fun fun m => ?_
    rw [hq, mul_pow, smul_eq_mul, nfCoeff]
    ring
  exact (ModularFormClass.qExpansion_coeff_unique one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 48) key n).symm

end ZInQ.Manuscript.LevelTwentyFour

#print axioms ZInQ.Manuscript.LevelTwentyFour.quarterForm_invariant
#print axioms ZInQ.Manuscript.LevelTwentyFour.quarterForm_coeff
