import Mathlib

/-!
# The quarter-translate of a weight two form of level 24

A direct calculation at the bad primes. The trace from level 24 to level 8
and its conjugate give the partial involution at three; the quarter-translate
then has Fricke eigenvalue minus one at level 48.
-/

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable section
namespace ZInQ.Manuscript.LevelTwentyFour

private def mat (a b c d : ℝ) (h : a * d - b * c ≠ 0) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rwa [det_fin_two_of])

private theorem mat_val (a b c d : ℝ) (h : a * d - b * c ≠ 0) :
    (mat a b c d h).val = !![a, b; c, d] := rfl

/-- Representatives for the weight-two `U₃` sum. -/
def up (i : ℝ) := mat 1 i 0 3 (by norm_num)
private def down (i : ℝ) := mat 3 0 (-24 * i) 1 (by norm_num)
private def lower := mat 1 0 12 1 (by norm_num)
private def aux := mat 1 (-1) (-8) 9 (by norm_num)
private def diagThree := mat 3 0 0 1 (by norm_num)
private def scalarThree := mat 3 0 0 3 (by norm_num)
private def scalarFour := mat 4 0 0 4 (by norm_num)
/-- Partial involution at three, determinant three. -/
def atThree := mat 3 (-1) (-24) 9 (by norm_num)
/-- The standard Fricke matrix at level 24. -/
def at24 := mat 0 (-1) 24 0 (by norm_num)
/-- The standard Fricke matrix at level 48. -/
def at48 := mat 0 (-1) 48 0 (by norm_num)
/-- Translation by a real number. -/
def trans (x : ℝ) := mat 1 x 0 1 (by norm_num)

variable {f : ℍ → ℂ}

private theorem gamma_eq (hΓ : ∀ γ : Gamma0 24, f ∣[(2 : ℤ)] mapGL ℝ (γ : SL(2, ℤ)) = f)
    (M N : GL (Fin 2) ℝ) (a b c d : ℤ) (hdet : a * d - b * (24 * c) = 1)
    (he : M.val = !![(a : ℝ), (b : ℝ); 24 * (c : ℝ), (d : ℝ)] * N.val) :
    f ∣[(2 : ℤ)] M = f ∣[(2 : ℤ)] N := by
  let γ : SL(2, ℤ) := ⟨!![a,b; 24*c,d], by rwa [det_fin_two_of]⟩
  have hγ : γ ∈ Gamma0 24 := by
    rw [Gamma0_mem]
    change (((24 * c : ℤ)) : ZMod 24) = 0
    push_cast
    rw [show (24 : ZMod 24) = 0 by decide, zero_mul]
  have hm : M = mapGL ℝ γ * N := by
    apply Units.ext
    rw [Units.val_mul, he]
    congr 1
    rw [mapGL_coe_matrix]
    change _ = (!![a,b; 24*c,d]).map (Int.castRingHom ℝ)
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hm, SlashAction.slash_mul, hΓ ⟨γ, hγ⟩]

private theorem scalar_action (r : ℝ) (hr : 0 < r) (F : ℍ → ℂ) :
    F ∣[(2 : ℤ)] mat r 0 0 r (by simpa using (mul_pos hr hr).ne') = F := by
  let M := mat r 0 0 r (by simpa using (mul_pos hr hr).ne')
  have hm : M.val.det = r * r := by simp [M, mat_val, det_fin_two_of]
  have hpos : 0 < M.val.det := hm.symm ▸ mul_pos hr hr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  change F ∣[(2 : ℤ)] M = F
  funext z
  have hz : M • z = z := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos (by rw [GeneralLinearGroup.val_det_apply]; exact hpos)]
    simp [num, denom, M, mat_val]
    field_simp
  have hpos' : 0 < M.det.val := by rwa [GeneralLinearGroup.val_det_apply]
  rw [ModularForm.slash_apply, σ, ite_eq_left hpos', hz,
    GeneralLinearGroup.val_det_apply, abs_of_pos hpos, hm]
  norm_num [denom, M, mat_val]
  field_simp

private theorem trace_relation (hΓ : ∀ γ : Gamma0 24, f ∣[(2 : ℤ)] mapGL ℝ (γ : SL(2, ℤ)) = f)
    (hu : f ∣[(2 : ℤ)] up 0 + f ∣[(2 : ℤ)] up 1 + f ∣[(2 : ℤ)] up 2 = -f) :
    ((f ∣[(2 : ℤ)] atThree) + -f) ∣[(2 : ℤ)] aux = (f ∣[(2 : ℤ)] atThree) + -f := by
  have h0 := gamma_eq hΓ (atThree * aux) (up 0) 11 (-4) (-4) 35 (by decide)
    (by norm_num [atThree, aux, up, mat_val, mul_fin_two])
  have h1 := gamma_eq hΓ (up 0 * aux) (up 2) 1 (-1) (-1) 25 (by decide)
    (by norm_num [aux, up, mat_val, mul_fin_two])
  have h2 := gamma_eq hΓ (up 1 * aux) (up 1) (-7) 5 (-1) 17 (by decide)
    (by norm_num [aux, up, mat_val, mul_fin_two])
  have h3 := gamma_eq hΓ (up 2 * aux) atThree 91 12 6 19 (by decide)
    (by norm_num [aux, up, atThree, mat_val, mul_fin_two])
  rw [← hu, SlashAction.add_slash, SlashAction.add_slash, SlashAction.add_slash,
    ← SlashAction.slash_mul, ← SlashAction.slash_mul, ← SlashAction.slash_mul,
    ← SlashAction.slash_mul, h0, h1, h2, h3]
  abel

private theorem slash_cancel {F G : ℍ → ℂ} (M : GL (Fin 2) ℝ)
    (h : F ∣[(2 : ℤ)] M = G ∣[(2 : ℤ)] M) : F = G := by
  have e := congrArg (fun a : ℍ → ℂ => a ∣[(2 : ℤ)] M⁻¹) h
  simpa only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] using e

private theorem down_relation
    (hu : f ∣[(2 : ℤ)] up 0 + f ∣[(2 : ℤ)] up 1 + f ∣[(2 : ℤ)] up 2 = -f)
    (hw : f ∣[(2 : ℤ)] at24 = f ∨ f ∣[(2 : ℤ)] at24 = -f) :
    f ∣[(2 : ℤ)] down 0 + f ∣[(2 : ℤ)] down 1 + f ∣[(2 : ℤ)] down 2 = -f := by
  have hm (i : ℝ) : down i * at24 = at24 * up i := by
    apply Units.ext
    norm_num [down, at24, up, mat_val, mul_fin_two]
  apply slash_cancel at24
  simp only [SlashAction.add_slash, SlashAction.neg_slash, ← SlashAction.slash_mul, hm]
  rw [SlashAction.slash_mul, SlashAction.slash_mul, SlashAction.slash_mul]
  rcases hw with hw | hw
  · rwa [hw]
  · rw [hw, SlashAction.neg_slash, SlashAction.neg_slash, SlashAction.neg_slash]
    rw [← neg_add, ← neg_add, hu]

private theorem up_conjugate (hΓ : ∀ γ : Gamma0 24, f ∣[(2 : ℤ)] mapGL ℝ (γ : SL(2, ℤ)) = f)
    (hu : f ∣[(2 : ℤ)] up 0 + f ∣[(2 : ℤ)] up 1 + f ∣[(2 : ℤ)] up 2 = -f)
    (hw : f ∣[(2 : ℤ)] at24 = f ∨ f ∣[(2 : ℤ)] at24 = -f) :
    (f ∣[(2 : ℤ)] atThree) ∣[(2 : ℤ)] up 0 + (f ∣[(2 : ℤ)] atThree) ∣[(2 : ℤ)] up 1 +
      (f ∣[(2 : ℤ)] atThree) ∣[(2 : ℤ)] up 2 = -(f ∣[(2 : ℤ)] atThree) := by
  have h0 := gamma_eq hΓ (atThree * up 0) (down 0 * atThree) (-5) (-2) 2 19 (by decide)
    (by norm_num [atThree, down, up, mat_val, mul_fin_two])
  have h1 := gamma_eq hΓ (atThree * up 1) (down 2 * atThree) 19 1 (-4) (-5) (by decide)
    (by norm_num [atThree, down, up, mat_val, mul_fin_two])
  have h2 := gamma_eq hΓ (atThree * up 2) (down 1 * atThree) 43 4 (-13) (-29) (by decide)
    (by norm_num [atThree, down, up, mat_val, mul_fin_two])
  rw [← SlashAction.slash_mul, ← SlashAction.slash_mul, ← SlashAction.slash_mul, h0, h1, h2,
    SlashAction.slash_mul, SlashAction.slash_mul, SlashAction.slash_mul, add_right_comm,
    ← SlashAction.add_slash, ← SlashAction.add_slash, down_relation hu hw, SlashAction.neg_slash]

private theorem translate_difference
    (hΓ : ∀ γ : Gamma0 24, f ∣[(2 : ℤ)] mapGL ℝ (γ : SL(2, ℤ)) = f) (n : ℤ) :
    ((f ∣[(2 : ℤ)] atThree) + -f) ∣[(2 : ℤ)] trans n = (f ∣[(2 : ℤ)] atThree) + -f := by
  have h1 := gamma_eq hΓ (trans n) 1 1 n 0 1 (by ring) (by simp [trans, mat_val])
  have h2 := gamma_eq hΓ (atThree * trans n) atThree (1 + 24*n) (3*n) (-8*n) (1 - 24*n)
    (by ring) (by
      simp only [Units.val_mul, atThree, trans, mat_val, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring)
  rw [SlashAction.add_slash, SlashAction.neg_slash, ← SlashAction.slash_mul, h2, h1,
    SlashAction.slash_one]

private theorem difference_up
    (hΓ : ∀ γ : Gamma0 24, f ∣[(2 : ℤ)] mapGL ℝ (γ : SL(2, ℤ)) = f)
    (hu : f ∣[(2 : ℤ)] up 0 + f ∣[(2 : ℤ)] up 1 + f ∣[(2 : ℤ)] up 2 = -f) (n : ℤ) :
    ((f ∣[(2 : ℤ)] atThree) + -f) ∣[(2 : ℤ)] up n = -((f ∣[(2 : ℤ)] atThree) + -f) := by
  let g := (f ∣[(2 : ℤ)] atThree) + -f
  have hW := gamma_eq hΓ (atThree * atThree) scalarThree 11 (-4) (-4) 35 (by decide)
    (by norm_num [atThree, scalarThree, mat_val, mul_fin_two])
  have hA : aux * diagThree = atThree := by
    apply Units.ext
    norm_num [aux, diagThree, atThree, mat_val, mul_fin_two]
  have hD : g ∣[(2 : ℤ)] diagThree = -g := by
    have hg : g ∣[(2 : ℤ)] aux = g := trace_relation hΓ hu
    calc
      _ = (g ∣[(2 : ℤ)] aux) ∣[(2 : ℤ)] diagThree := by rw [hg]
      _ = -g := by
        rw [← SlashAction.slash_mul, hA]
        unfold g
        rw [SlashAction.add_slash, SlashAction.neg_slash, ← SlashAction.slash_mul, hW,
          scalarThree, scalar_action 3 (by norm_num)]
        abel
  have hM : diagThree * up n = scalarThree * trans n := by
    apply Units.ext
    norm_num [diagThree, up, scalarThree, trans, mat_val, mul_fin_two]
  have he := congrArg (fun M => g ∣[(2 : ℤ)] M) hM
  change g ∣[(2 : ℤ)] (diagThree * up n) = g ∣[(2 : ℤ)] (scalarThree * trans n) at he
  rw [SlashAction.slash_mul, hD, SlashAction.neg_slash, SlashAction.slash_mul, scalarThree,
    scalar_action 3 (by norm_num), show g ∣[(2 : ℤ)] trans n = g from translate_difference hΓ n] at he
  simpa only [neg_neg] using congrArg Neg.neg he

/-- The partial involution at three acts by `+1`. In fact the difference
`g = f|W₃ - f` transforms by `-1` under each of the three summands of `U₃`,
but also by `-1` under their sum, forcing `g = 0` in characteristic zero. -/
theorem atThree_invariant
    (hΓ : ∀ γ : Gamma0 24, f ∣[(2 : ℤ)] mapGL ℝ (γ : SL(2, ℤ)) = f)
    (hu : f ∣[(2 : ℤ)] up 0 + f ∣[(2 : ℤ)] up 1 + f ∣[(2 : ℤ)] up 2 = -f)
    (hw : f ∣[(2 : ℤ)] at24 = f ∨ f ∣[(2 : ℤ)] at24 = -f) :
    f ∣[(2 : ℤ)] atThree = f := by
  let g := (f ∣[(2 : ℤ)] atThree) + -f
  have hsum : g ∣[(2 : ℤ)] up 0 + g ∣[(2 : ℤ)] up 1 + g ∣[(2 : ℤ)] up 2 = -g := by
    unfold g
    simp only [SlashAction.add_slash, SlashAction.neg_slash]
    funext z
    have e1 := congrFun (up_conjugate hΓ hu hw) z
    have e2 := congrFun hu z
    simp only [Pi.add_apply, Pi.neg_apply] at e1 e2 ⊢
    linear_combination e1 - e2
  have h0 : g ∣[(2 : ℤ)] up 0 = -g := by simpa [g] using difference_up hΓ hu 0
  have h1 : g ∣[(2 : ℤ)] up 1 = -g := by simpa [g] using difference_up hΓ hu 1
  have h2 : g ∣[(2 : ℤ)] up 2 = -g := by simpa [g] using difference_up hΓ hu 2
  rw [h0, h1, h2] at hsum
  funext z
  have hz := congrFun hsum z
  simp only [Pi.add_apply, Pi.neg_apply, g] at hz
  linear_combination -hz / 2

private theorem lower_sign (hf : f ∣[(2 : ℤ)] trans (-1/2) = -f)
    (hw : f ∣[(2 : ℤ)] at24 = f ∨ f ∣[(2 : ℤ)] at24 = -f) :
    f ∣[(2 : ℤ)] lower = -f := by
  have hm : at24 * lower = trans (-1/2) * at24 := by
    apply Units.ext
    norm_num [at24, lower, trans, mat_val, mul_fin_two]
  have he := congrArg (fun M => f ∣[(2 : ℤ)] M) hm
  change f ∣[(2 : ℤ)] (at24 * lower) = f ∣[(2 : ℤ)] (trans (-1/2) * at24) at he
  rw [SlashAction.slash_mul, SlashAction.slash_mul, hf, SlashAction.neg_slash] at he
  rcases hw with hw | hw
  · rwa [hw] at he
  · rw [hw, SlashAction.neg_slash] at he
    exact neg_injective he

/-- Translating by one quarter changes the level-24 eigenrelation into the
level-48 relation of eigenvalue `-1`, independently of the original sign.
The half-period relation comes from the vanishing of even coefficients. -/
theorem quarter_fricke
    (hΓ : ∀ γ : Gamma0 24, f ∣[(2 : ℤ)] mapGL ℝ (γ : SL(2, ℤ)) = f)
    (hu : f ∣[(2 : ℤ)] up 0 + f ∣[(2 : ℤ)] up 1 + f ∣[(2 : ℤ)] up 2 = -f)
    (hw : f ∣[(2 : ℤ)] at24 = f ∨ f ∣[(2 : ℤ)] at24 = -f)
    (hf : f ∣[(2 : ℤ)] trans (-1/2) = -f) :
    (f ∣[(2 : ℤ)] trans (1/4)) ∣[(2 : ℤ)] at48 = -(f ∣[(2 : ℤ)] trans (1/4)) := by
  have hm : trans (1/4) * at48 = lower * atThree * trans (1/4) * scalarFour := by
    apply Units.ext
    norm_num [trans, at48, lower, atThree, scalarFour, mat_val, mul_fin_two]
  rw [← SlashAction.slash_mul, hm, SlashAction.slash_mul, scalarFour, scalar_action 4 (by norm_num),
    SlashAction.slash_mul, SlashAction.slash_mul, lower_sign hf hw, SlashAction.neg_slash,
    atThree_invariant hΓ hu hw, SlashAction.neg_slash]

end ZInQ.Manuscript.LevelTwentyFour

#print axioms ZInQ.Manuscript.LevelTwentyFour.atThree_invariant
#print axioms ZInQ.Manuscript.LevelTwentyFour.quarter_fricke
