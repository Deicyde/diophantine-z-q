import ZInQKernel.Qualitative.Multiplication
import ZInQKernel.Contrib.OneProof.BhargavaBurungale.HeightFromABC
import ZInQKernel.Multiplication.Certificate.ConstantsProperties
import ZInQKernel.Size.Constants.Pow
import OAI.NumberTheory.ABC.Effective.Main

/-!
# An explicit six-contact estimate from effective abc

At exponent increment `1/11`, an abc multiplier `3 ^ t` gives the uniform height
coefficient `4 * t` as soon as the two numerical hypotheses of `uniform_of_abc` hold.

The private primitive-triple construction below is adapted from the project's
`ZInQKernel/Contrib/OneProof/BhargavaBurungale/HeightFromABC.lean` (Apache-2.0).
The power and logarithm arguments adapt `ABCAlgebra.lean`, `ABCHeight.lean` and
`LogHeight.lean` from the same directory to retain the explicit constants.
-/

namespace ZInQ.DegreeBound

open BhargavaBurungale Size.AmbientPow

private def contactBudget (S : Finset ℕ) : ℕ :=
  30 ^ 2 * 3907 ^ 2 * 15884400 * S.prod id

private theorem contactTriple_of_rational {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℚ} (hu : u ∉ contactSet) : Nonempty (ContactTriple S u (contactBudget S)) := by
  let a := u.num
  let b : ℤ := u.den
  let Δ := (quadratic a b).natAbs
  let f := (firstCubic a b).natAbs
  let k := (secondCubic a b).natAbs
  let X := 243 * f ^ 2
  let Y := 100 * k ^ 2
  let g := X.gcd Y
  let x := X / g
  let y := Y / g
  let z := (X + Y) / g
  have hDelta : ContactHeight.delta a b = quadratic a b := ContactHeight.delta_eq_sum_sq a b
  have hN : contactNumerators u = f * k := by
    simpa only [firstCubic, secondCubic, Int.natAbs_mul, a, b, f, k] using
      ContactHeight.contactNumerators_eq_natAbs u
  have hfk : f * k ≠ 0 := hN ▸ contactNumerators_ne_zero hu
  have hf : 0 < f := Nat.pos_of_ne_zero (left_ne_zero_of_mul hfk)
  have hk : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hfk)
  have hX : 0 < X := by dsimp only [X]; positivity
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hident : X + Y = Δ ^ 3 := (sixContact_identity_nat a b).symm
  obtain ⟨-, hx, hy, -, hsum, hcop, hgZ, -, -, -⟩ :=
    RatABCPrimitive.primitive_triple (g := g) (x := x) (y := y) (z := z) hX hY rfl rfl rfl rfl
  have hgdvd : g ∣ 24300 * contactGcdConstant ^ 4 :=
    gcd_scaled_contact_dvd f k (gcd_contact_cubics_dvd u.num u.den u.reduced)
  have hgLe : g ≤ 24300 * contactGcdConstant ^ 4 :=
    Nat.le_of_dvd (by unfold contactGcdConstant; positivity) hgdvd
  have hDeltaPos : 0 < Δ := by
    have h := ContactHeight.delta_pos u
    change 0 < ContactHeight.delta a b at h
    rw [hDelta] at h
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr h.ne')
  have hDeltaUpper : Δ ≤ 3907 * (max u.num.natAbs u.den) ^ 2 := by
    show (quadratic a b).natAbs ≤ _
    rw [← hDelta]
    exact ContactHeight.delta_natAbs_le u
  have hH : (max u.num.natAbs u.den) ^ 2 ≤ 2 * Δ := by
    show _ ≤ 2 * (quadratic a b).natAbs
    rw [← hDelta]
    exact ContactHeight.height_sq_le_twice_delta_natAbs u
  refine ⟨⟨x, y, z, g, hx, hy, hsum, hcop, hgLe, ?_, ?_⟩⟩
  · calc
      _ = ((max u.num.natAbs u.den) ^ 2) ^ 3 := by ring
      _ ≤ (2 * Δ) ^ 3 := by gcongr
      _ = 8 * (Δ ^ 3) := by ring
      _ = 8 * g * z := by rw [← hident, ← hgZ]; ring
  · have hr : radical (x * y * z) ∣ 30 * Δ * radical (contactNumerators u) := by
      rw [hN]
      exact RatABCPrimitive.prod_primeFactors_dvd hX hY rfl rfl rfl rfl hident rfl rfl rfl
    exact contact_radical_size hS hu hDeltaUpper hDeltaPos (ContactHeight.contactNumerators_le u) hr

/-- Keep the actual multiplier when raising the effective abc inequality to power eleven. -/
private theorem explicitTripleBound {t : ℕ}
    (hK : OAI.NumberTheory.ABC.Effective.cutoff (1 / 11) = 3 ^ t) :
    TripleBound ((3 ^ t) ^ 11) := by
  intro x y z hx hy hsum hco
  have habc := OAI.NumberTheory.ABC.Effective.explicit_abc_bound (1 / 11) (by norm_num)
    x y z hx hy hsum hco
  rw [hK] at habc
  let R : ℝ := radical (x * y * z)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hpow : (R ^ (1 + 1 / 11 : ℝ)) ^ (11 : ℕ) = R ^ (12 : ℕ) := by
    calc
      _ = (R ^ (1 + 1 / 11 : ℝ)) ^ (11 : ℝ) := (Real.rpow_natCast _ 11).symm
      _ = R ^ ((1 + 1 / 11 : ℝ) * 11) := (Real.rpow_mul hR _ _).symm
      _ = R ^ (12 : ℝ) := by norm_num
      _ = _ := Real.rpow_natCast _ 12
  have hbound : (z : ℝ) ^ (11 : ℕ) ≤ ((3 ^ t : ℕ) : ℝ) ^ (11 : ℕ) * R ^ (12 : ℕ) := by
    calc
      _ ≤ (((3 ^ t : ℕ) : ℝ) * R ^ (1 + 1 / 11 : ℝ)) ^ (11 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg z) habc 11
      _ = _ := by rw [mul_pow, hpow]
  dsimp only [R] at hbound
  exact_mod_cast hbound

/-- The arithmetic is proved in variables so that Lean does not expand a tower of powers. -/
private theorem budget_bound {t e p g : ℕ} (he : 2200 ≤ e) (het : 32 * e ≤ t)
    (hp : p ≤ 2 ^ e) (hg : g ≤ 24300 * contactGcdConstant ^ 4) :
    (8 * g) ^ 11 * (3 ^ t) ^ 11 * (30 ^ 2 * 3907 ^ 2 * 15884400 * p) ^ 6 ≤
      2 ^ (24 * t) := by
  have hg' : 8 * g ≤ 2 ^ 200 :=
    (Nat.mul_le_mul_left 8 hg).trans (by unfold contactGcdConstant; decide)
  have h3 : 3 ^ t ≤ 2 ^ (2 * t) := by
    rw [natPow_mul]
    exact natPow_le_natPow_left (by decide) _
  have hA : 30 ^ 2 * 3907 ^ 2 * 15884400 * p ≤ 2 ^ (58 + e) := by
    rw [natPow_add]
    exact Nat.mul_le_mul (by decide) hp
  calc
    _ ≤ (2 ^ 200) ^ 11 * (2 ^ (2 * t)) ^ 11 * (2 ^ (58 + e)) ^ 6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (natPow_le_natPow_left hg' _)
        (natPow_le_natPow_left h3 _)) (natPow_le_natPow_left hA _)
    _ = 2 ^ (200 * 11 + (2 * t) * 11 + (58 + e) * 6) := by
      rw [← natPow_mul, ← natPow_mul, ← natPow_mul, ← natPow_add, ← natPow_add]
    _ ≤ 2 ^ (24 * t) := natPow_le_natPow_right (by decide) (by omega)

private theorem shift_exponent (k : ℕ) : 32 * 2 ^ k = 2 ^ (5 + k) := by
  rw [natPow_add, show (2 : ℕ) ^ 5 = 32 by decide]

private theorem room_for_budget {t i j : ℕ} (hij : 5 + i ≤ j) (ht : 2 ^ 2 ^ j ≤ t) :
    32 * 2 ^ i ≤ t :=
  calc
    32 * 2 ^ i = 2 ^ (5 + i) := shift_exponent i
    _ ≤ 2 ^ j := natPow_le_natPow_right (by decide) hij
    _ ≤ 2 ^ 2 ^ j := (lt_two_natPow _).le
    _ ≤ t := ht

/-- The logarithmic step with all height constants still visible. -/
private theorem uniform_of_power {t M : ℕ} {u : ℚ} (ht : 1 ≤ t) (hM : 0 < M)
    (h : (max u.num.natAbs u.den) ^ 6 ≤ 2 ^ (24 * t) * M ^ 6) :
    ratHeight u ≤ ((4 * t : ℕ) : ℝ) * (M : ℝ) ^ 24 := by
  have hH : 0 < max u.num.natAbs u.den := (Rat.den_pos u).trans_le (le_max_right _ _)
  have hHr : 0 < ((max u.num.natAbs u.den : ℕ) : ℝ) := by exact_mod_cast hH
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hc : ((max u.num.natAbs u.den : ℕ) : ℝ) ^ (6 : ℕ) ≤
      (2 : ℝ) ^ (24 * t) * (M : ℝ) ^ (6 : ℕ) := by exact_mod_cast h
  have hl := Real.log_le_log (pow_pos hHr 6) hc
  rw [Real.log_mul (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) (pow_ne_zero 6 hMr.ne'),
    Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs] at hl
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    exact this
  have h2t := mul_le_mul_of_nonneg_left h2
    (show (0 : ℝ) ≤ ((24 * t : ℕ) : ℝ) from Nat.cast_nonneg _)
  have hb : ratHeight u ≤ ((4 * t : ℕ) : ℝ) + Real.log M := by
    unfold ratHeight
    push_cast at hl h2t ⊢
    linarith only [hl, h2t]
  have ht1 : (1 : ℝ) ≤ ((4 * t : ℕ) : ℝ) := Nat.one_le_cast.2 (by omega)
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM1
  calc
    _ ≤ _ := hb
    _ ≤ ((4 * t : ℕ) : ℝ) * (1 + Real.log M) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 ht1) hlog]
    _ ≤ ((4 * t : ℕ) : ℝ) * (M : ℝ) ^ 24 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (show 1 + Real.log M ≤ (M : ℝ) by
        linarith only [Real.log_le_sub_one_of_pos hMr]).trans (le_self_pow₀ hM1 (by norm_num))

private theorem uniform_aux {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p)
    {i j t : ℕ} (hi : 2200 ≤ i) (hij : 5 + i ≤ j)
    (ht : 2 ^ 2 ^ j ≤ t) (hK : TripleBound ((3 ^ t) ^ 11))
    (hs : S.prod id ≤ 2 ^ 2 ^ i) (u : ℚ) (hu : u ∉ contactSet) :
    ratHeight u ≤ ((4 * t : ℕ) : ℝ) * (contactSupport S u : ℝ) ^ 24 := by
  obtain ⟨c⟩ := contactTriple_of_rational hp hu
  have hH : 0 < max u.num.natAbs u.den := (Rat.den_pos u).trans_le (le_max_right _ _)
  have hpow := heightPow_of_primitive_triple hK hH c.x_pos c.y_pos
    c.sum_eq c.coprime c.height_le c.rad_le
  have he : 2200 ≤ 2 ^ i := hi.trans (lt_two_natPow i).le
  have hsmall := budget_bound he (room_for_budget hij ht) hs c.common_le
  have ht1 : 1 ≤ t := (one_le_natPow (by decide : 0 < 2) _).trans ht
  exact uniform_of_power ht1 (contactSupport_pos _ _) (hpow.trans (Nat.mul_le_mul_right _ hsmall))

/-- An explicit uniform height bound at the prime set used for multiplication. -/
theorem uniform_of_abc {t : ℕ} (ht : 2 ^ 2 ^ 4624 ≤ t)
    (hK : OAI.NumberTheory.ABC.Effective.cutoff (1 / 11) = 3 ^ t)
    (hs : (Mult.S_mul.prod id) ≤ 2 ^ 2 ^ 4618) :
    Qualitative.UniformHeight ((4 * t : ℕ) : ℝ) :=
  uniform_aux (S := Mult.S_mul) (fun _ hp => Mult.prime_of_mem_S_mul hp)
    (i := 4618) (j := 4624) (by decide) (by decide) ht (explicitTripleBound hK) hs

end ZInQ.DegreeBound
