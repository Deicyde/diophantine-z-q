import ZInQKernel.Assembly.Local.TestCompleteness
import ZInQKernel.Assembly.Local.PoleObstruction

/-! A single pole test for integrality at 11. -/

namespace ZInQ.Marker

open Assembly

/-- The extra factor permits real approximation without hiding a pole at 11. -/
def Gate (y : ℚ) : Prop :=
  ∃ a c t : ℚ, y * (1 + 11 * c) = a ∧
    PoleSoluble (11 * (2730 ^ 2 * (a ^ 2 + 11 * c ^ 2) * (1 - 11 * t ^ 2)) ^ 2)

namespace Gate

theorem val_eleven : padicValRat 11 11 = 1 := by
  simpa using padicValRat.self (p := 11) (by decide)

theorem val_scale : padicValRat 11 2730 = 0 := by
  rw [show (2730 : ℚ) = ((2730 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (by decide)]
  rfl

/-- Distinct valuations rule out cancellation, including a zero sum. -/
theorem unequal_sum {u v : ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : padicValRat 11 u ≠ padicValRat 11 v) :
    u + v ≠ 0 ∧ padicValRat 11 (u + v) = min (padicValRat 11 u) (padicValRat 11 v) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h : u + v ≠ 0 := by
    intro e
    apply hne
    rw [eq_neg_of_add_eq_zero_left e, padicValRat.neg]
  exact ⟨h, padicValRat.add_eq_min h hu hv hne⟩

theorem val_weighted_sq {x : ℚ} (hx : x ≠ 0) :
    padicValRat 11 (11 * x ^ 2) = 1 + 2 * padicValRat 11 x := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hx), val_eleven, padicValRat.pow]
  norm_num

/-- The two nonzero summands have respectively even and odd valuation. -/
theorem form_integral {a c : ℚ} (h : 0 ≤ padicValRat 11 (a ^ 2 + 11 * c ^ 2)) :
    0 ≤ padicValRat 11 a ∧ 0 ≤ padicValRat 11 c := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  by_cases hc : c = 0
  · rw [hc, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, padicValRat.pow] at h
    rw [hc, padicValRat.zero]
    norm_num at h
    omega
  have hv := val_weighted_sq hc
  by_cases ha : a = 0
  · rw [ha, zero_pow (by decide : 2 ≠ 0), zero_add, hv] at h
    rw [ha, padicValRat.zero]
    omega
  have he : padicValRat 11 (a ^ 2) = 2 * padicValRat 11 a := by
    rw [padicValRat.pow]; norm_num
  have hn := unequal_sum (pow_ne_zero 2 ha)
    (mul_ne_zero (by norm_num : (11 : ℚ) ≠ 0) (pow_ne_zero 2 hc)) (by omega)
  rw [hn.2] at h
  omega

theorem adjustment (t : ℚ) : 1 - 11 * t ^ 2 ≠ 0 ∧ padicValRat 11 (1 - 11 * t ^ 2) ≤ 0 := by
  by_cases ht : t = 0
  · simp [ht]
  rw [sub_eq_add_neg]
  have hv := val_weighted_sq ht
  obtain ⟨hn, he⟩ := unequal_sum (one_ne_zero : (1 : ℚ) ≠ 0)
    (neg_ne_zero.mpr (mul_ne_zero (by norm_num : (11 : ℚ) ≠ 0) (pow_ne_zero 2 ht)))
    (by rw [padicValRat.one, padicValRat.neg, hv]; omega)
  exact ⟨hn, by rw [he, padicValRat.one]; exact min_le_left _ _⟩

theorem pole_integral {x t : ℚ}
    (h : PoleSoluble (11 * (2730 ^ 2 * x * (1 - 11 * t ^ 2)) ^ 2)) :
    0 ≤ padicValRat 11 x := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨ht, hv⟩ := adjustment t
  have hs : (2730 : ℚ) ^ 2 ≠ 0 := by norm_num
  have hz := mul_ne_zero (mul_ne_zero hs hx) ht
  have hn := poleSoluble_no_negative_odd (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz)) h
    (p := 11) (by decide) (by decide)
  rw [val_weighted_sq hz] at hn
  have h0 : 0 ≤ padicValRat 11 (2730 ^ 2 * x * (1 - 11 * t ^ 2)) := by
    by_contra! hneg
    exact hn ⟨by omega, ⟨_, add_comm _ _⟩⟩
  rw [padicValRat.mul (mul_ne_zero hs hx) ht, padicValRat.mul hs hx,
    padicValRat.pow, val_scale, mul_zero, zero_add] at h0
  omega

theorem denominator_unit {c : ℚ} (hc : 0 ≤ padicValRat 11 c) :
    1 + 11 * c ≠ 0 ∧ padicValRat 11 (1 + 11 * c) = 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  by_cases h : c = 0
  · simp [h]
  have hv : 0 < padicValRat 11 (11 * c) := by
    rw [padicValRat.mul (by norm_num) h, val_eleven]; omega
  obtain ⟨hn, he⟩ := unequal_sum (one_ne_zero : (1 : ℚ) ≠ 0)
    (mul_ne_zero (by norm_num : (11 : ℚ) ≠ 0) h) (by rw [padicValRat.one]; exact hv.ne)
  exact ⟨hn, by rw [he, padicValRat.one, min_eq_left hv.le]⟩

end Gate

theorem gate_sound {y : ℚ} (h : Gate y) : 0 ≤ padicValRat 11 y := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨a, c, t, e, hp⟩ := h
  obtain ⟨ha, hc⟩ := Gate.form_integral (Gate.pole_integral hp)
  obtain ⟨hn, hv⟩ := Gate.denominator_unit hc
  by_cases hy : y = 0
  · simp [hy]
  rwa [← e, padicValRat.mul hy hn, hv, add_zero] at ha

namespace Gate

/-- Clear the reduced denominator by a multiple congruent to one modulo 11. -/
theorem clear_den {y : ℚ} (h : 0 ≤ padicValRat 11 y) :
    ∃ a c : ℤ, y * (1 + 11 * (c : ℚ)) = a := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hd : ¬ 11 ∣ y.den := by
    intro hd
    have := den_val y 11
    have := one_le_padicValNat_of_dvd y.den_nz hd
    omega
  have hc := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr hd
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hc
  have he : 1 + 11 * ((-u : ℤ) : ℚ) = y.den * (v : ℚ) := by
    have he' : 1 + 11 * (-u) = (y.den : ℤ) * v := by
      norm_num at huv
      linear_combination -huv
    exact_mod_cast he'
  refine ⟨y.num * v, -u, ?_⟩
  rw [he, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul]

/-- At primes dividing the integer parameter, the adjustment is a unit. -/
theorem adjusted_val {R : ℕ} (hR : R ≠ 0) {q : ℚ} (hcop : q.den.Coprime R)
    (hn : 1 - (R : ℚ) * q ^ 2 ≠ 0) {p : ℕ} (hp : p.Prime) (hd : p ∣ R) :
    padicValRat p (R * (1 - (R : ℚ) * q ^ 2) ^ 2) = (padicValNat p R : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hr : (R : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hu : padicValRat p (1 - (R : ℚ) * q ^ 2) = 0 := by
    by_cases hq : q = 0
    · simp [hq]
    have hv : 0 < padicValRat p ((R : ℚ) * q ^ 2) := by
      rw [padicValRat.mul hr (pow_ne_zero 2 hq), padicValRat.of_nat, padicValRat.pow]
      have := padicValRat_nonneg_of_coprime hcop hp hd
      have := one_le_padicValNat_of_dvd hR hd
      rw [Nat.cast_ofNat]
      omega
    rw [sub_eq_add_neg, padicValRat.add_eq_of_lt (by rwa [← sub_eq_add_neg]) one_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero hr (pow_ne_zero 2 hq)))
      (by rw [padicValRat.one, padicValRat.neg]; exact hv), padicValRat.one]
  rw [padicValRat.mul hr (pow_ne_zero 2 hn), padicValRat.of_nat, padicValRat.pow, hu,
    mul_zero, add_zero]

/-- The parameter absorbs both the integer form and the exceptional prime powers. -/
theorem small_pole (hPC : PoleCompleteness) {R : ℕ} (hR : 1 < R) (hd : 2730 ^ 4 ∣ R) :
    ∃ q : ℚ, PoleSoluble (R * (1 - (R : ℚ) * q ^ 2) ^ 2) := by
  obtain ⟨q, hcop, hn, hsmall⟩ := exists_q_small hR (r := 1 / 2) (by norm_num)
  have hR0 : R ≠ 0 := by omega
  have hr : (0 : ℚ) < R := Nat.cast_pos.mpr (by omega)
  refine ⟨q, hPC _ (isSquare_den_of _ ?_) (by positivity) ?_ ?_⟩
  · intro p hp
    by_cases h : p ∣ R
    · left
      rw [adjusted_val hR0 hcop hn hp h]
      exact Nat.cast_nonneg _
    · have : Fact p.Prime := ⟨hp⟩
      right
      rw [padicValRat.mul hr.ne' (pow_ne_zero 2 hn), padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd h, padicValRat.pow]
      exact ⟨padicValRat p (1 - (R : ℚ) * q ^ 2), by push_cast; ring⟩
  · exact Rat.cast_lt (K := ℝ) |>.mp (by simpa only [Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using hsmall)
  · intro p hp
    have hpr : p.Prime ∧ p ∣ 2730 := by
      simp only [poleS0, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    have : Fact p.Prime := ⟨hpr.1⟩
    have hp4 : p ^ 4 ∣ R := (pow_dvd_pow_of_dvd hpr.2 4).trans hd
    rw [adjusted_val hR0 hcop hn hpr.1 ((dvd_pow_self p (by decide : 4 ≠ 0)).trans hp4)]
    exact_mod_cast ((padicValNat_dvd_iff 4 R).mp hp4).resolve_left hR0

theorem integer_pole (hPC : PoleCompleteness) (n : ℤ) :
    ∃ t : ℚ, PoleSoluble (11 * (2730 ^ 2 * (n : ℚ) * (1 - 11 * t ^ 2)) ^ 2) := by
  by_cases hn : n = 0
  · refine ⟨0, fun _ => 0, 0, 0, 0, 0, 0, ?_⟩
    simp [hn, polePoly]
  let R : ℕ := 11 * 2730 ^ 4 * n.natAbs ^ 2
  have hR : 1 < R := by
    have : 0 < n.natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hn) 2
    unfold R
    omega
  have hd : 2730 ^ 4 ∣ R := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨q, hq⟩ := small_pole hPC hR hd
  have he : (R : ℚ) = 11 * (2730 ^ 2 * (n : ℚ)) ^ 2 := by
    unfold R
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    push_cast
    ring
  refine ⟨2730 ^ 2 * (n : ℚ) * q, ?_⟩
  rw [he] at hq
  convert hq using 1
  ring

end Gate

theorem gate_complete (hPC : PoleCompleteness) {y : ℚ} (h : 0 ≤ padicValRat 11 y) : Gate y := by
  obtain ⟨a, c, he⟩ := Gate.clear_den h
  obtain ⟨t, ht⟩ := Gate.integer_pole hPC (a ^ 2 + 11 * c ^ 2)
  push_cast at ht
  exact ⟨a, c, t, he, ht⟩

#print axioms gate_sound
#print axioms gate_complete

end ZInQ.Marker
