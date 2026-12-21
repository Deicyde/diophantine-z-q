import ZInQKernel.Hypotheses.Height

namespace ZInQ.BhargavaBurungale

/-- The contact support is a finite product of positive primes. The alternate
height route does not import the fixed-threshold hypothesis. -/
theorem contactSupport_pos (S : Finset ℕ) (u : ℚ) : 0 < contactSupport S u := by
  classical
  unfold contactSupport
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)

/-- The rational height input in the height criterion, for six marks and exponent one quarter. -/
def RationalHeightInput (S : Finset ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : ℚ, u ∉ contactSet →
    ratHeight u ≤ C * (contactSupport S u : ℝ) ^ (1 / 4 : ℝ)

/-- A logarithmic contact bound implies the rational height input with no fixed numerical budget. -/
theorem rationalHeightInput_of_log_contact (S : Finset ℕ) (B : ℝ)
    (h : ∀ u : ℚ, u ∉ contactSet →
      ratHeight u ≤ Real.log (contactSupport S u : ℝ) + B) : RationalHeightInput S := by
  refine ⟨4 + max B 0, by positivity, ?_⟩
  intro u hu
  let m : ℝ := contactSupport S u
  let x : ℝ := m ^ (1 / 4 : ℝ)
  have hm : 1 ≤ m := by
    change (1 : ℝ) ≤ (contactSupport S u : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (contactSupport_pos S u)
  have hmpos : 0 < m := zero_lt_one.trans_le hm
  have hx : 1 ≤ x := Real.one_le_rpow hm (by norm_num)
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hlog : Real.log m = 4 * Real.log x := by
    dsimp only [x]
    rw [Real.log_rpow hmpos]
    ring
  have hB : B ≤ max B 0 * x :=
    (le_max_left B 0).trans (le_mul_of_one_le_right (le_max_right B 0) hx)
  have hlogx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  change ratHeight u ≤ (4 + max B 0) * x
  calc
    ratHeight u ≤ Real.log m + B := h u hu
    _ = 4 * Real.log x + B := by rw [hlog]
    _ ≤ 4 * x + max B 0 * x := add_le_add (mul_le_mul_of_nonneg_left hlogx (by norm_num)) hB
    _ = (4 + max B 0) * x := by ring

/-- An integer-power estimate on reduced coordinates supplies the analytic height input. -/
theorem rationalHeightInput_of_power_contact (S : Finset ℕ) (A : ℕ) (hA : 0 < A)
    (h : ∀ u : ℚ, u ∉ contactSet →
      max u.num.natAbs u.den ^ 6 ≤ A * contactSupport S u ^ 6) : RationalHeightInput S := by
  apply rationalHeightInput_of_log_contact S (Real.log (A : ℝ) / 6)
  intro u hu
  have hH : 0 < max u.num.natAbs u.den := (Rat.den_pos u).trans_le (le_max_right _ _)
  have hM : 0 < contactSupport S u := contactSupport_pos S u
  have hAr : 0 < (A : ℝ) := by exact_mod_cast hA
  have hHr : 0 < ((max u.num.natAbs u.den : ℕ) : ℝ) := by exact_mod_cast hH
  have hMr : 0 < (contactSupport S u : ℝ) := by exact_mod_cast hM
  have hc : ((max u.num.natAbs u.den : ℕ) : ℝ) ^ (6 : ℕ) ≤
      (A : ℝ) * (contactSupport S u : ℝ) ^ (6 : ℕ) := by exact_mod_cast h u hu
  have hl := Real.log_le_log (pow_pos hHr 6) hc
  rw [Real.log_pow, Real.log_mul hAr.ne' (pow_ne_zero 6 hMr.ne'), Real.log_pow] at hl
  have he : ratHeight u = Real.log ((max u.num.natAbs u.den : ℕ) : ℝ) := by
    unfold ratHeight
    rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  rw [he, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  norm_num at hl
  linarith only [hl]

end ZInQ.BhargavaBurungale
