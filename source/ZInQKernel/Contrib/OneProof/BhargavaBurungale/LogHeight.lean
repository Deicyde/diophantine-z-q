import ZInQKernel.Contrib.OneProof.BhargavaBurungale.HeightInput

namespace ZInQ.BhargavaBurungale

/-- Logarithmic rather than power-law control of the marked rational height. -/
def RationalLogHeightInput (S : Finset ℕ) : Prop :=
  ∃ B : ℝ, ∀ u : ℚ, u ∉ contactSet →
    ratHeight u ≤ B + Real.log (contactSupport S u : ℝ)

/-- Taking logarithms gives the stronger contact estimate needed for
simultaneous congruence recovery. -/
theorem log_height_of_power_contact (S : Finset ℕ) (A : ℕ) (hA : 0 < A)
    (h : ∀ u : ℚ, u ∉ contactSet →
      max u.num.natAbs u.den ^ 6 ≤ A * contactSupport S u ^ 6) : RationalLogHeightInput S := by
  refine ⟨Real.log (A : ℝ) / 6, ?_⟩
  intro u hu
  have hH : 0 < max u.num.natAbs u.den := (Rat.den_pos u).trans_le (le_max_right _ _)
  have hM : 0 < contactSupport S u := contactSupport_pos S u
  have hAr : 0 < (A : ℝ) := by exact_mod_cast hA
  have hHr : 0 < ((max u.num.natAbs u.den : ℕ) : ℝ) := by exact_mod_cast hH
  have hMr : 0 < (contactSupport S u : ℝ) := by exact_mod_cast hM
  have hc : ((max u.num.natAbs u.den : ℕ) : ℝ) ^ (6 : ℕ) ≤
      (A : ℝ) * (contactSupport S u : ℝ) ^ (6 : ℕ) := by exact_mod_cast h u hu
  have hl := Real.log_le_log (pow_pos hHr 6) hc
  change Real.log (max |(u.num : ℝ)| (u.den : ℝ)) ≤ _
  rw [Real.log_pow, Real.log_mul hAr.ne' (pow_ne_zero 6 hMr.ne'), Real.log_pow,
    Nat.cast_max, Nat.cast_natAbs, Int.cast_abs] at hl
  norm_num at hl
  linarith only [hl]

/-- Averaging logarithmic heights over an indexed family reduces the slope by
its cardinality when the contact factors divide one common budget. -/
theorem average_log_height {ι : Type*} [Fintype ι] (hcard : 0 < Fintype.card ι)
    (H B : ℝ) (M : ℕ) (m : ι → ℕ) (hM : 0 < M) (hm : ∀ i, 0 < m i)
    (hprod : ∏ i, m i ∣ M)
    (h : ∀ i, H ≤ B + Real.log (m i : ℝ)) :
    H ≤ B + Real.log (M : ℝ) / Fintype.card ι := by
  classical
  have hco : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul, Finset.card_univ] at hsum
  have hlog : ∑ i, Real.log (m i : ℝ) = Real.log (∏ i, (m i : ℝ)) := by
    symm
    exact Real.log_prod (fun i _ => (by exact_mod_cast (hm i).ne' : (m i : ℝ) ≠ 0))
  have hp : 0 < ∏ i, (m i : ℝ) := Finset.prod_pos (fun i _ => by exact_mod_cast hm i)
  have hdvd : (∏ i, (m i : ℝ)) ≤ (M : ℝ) := by
    exact_mod_cast (Nat.le_of_dvd hM hprod)
  rw [hlog] at hsum
  have hLogLe := Real.log_le_log hp hdvd
  have hmul : (H - B) * (Fintype.card ι : ℝ) ≤ Real.log (M : ℝ) := by
    nlinarith only [hsum, hLogLe]
  have hdiff := (le_div_iff₀ hco).mpr hmul
  linarith only [hdiff]

end ZInQ.BhargavaBurungale
