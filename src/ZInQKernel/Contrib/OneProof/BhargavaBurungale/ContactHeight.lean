import ZInQKernel.Contrib.OneProof.BhargavaBurungale.Contacts

namespace ZInQ.BhargavaBurungale.ContactHeight

private theorem num_at_negative_nat (u : ℚ) (c : ℕ) :
    (u - (-(c : ℚ))).num = u.num + (c : ℤ) * (u.den : ℤ) := by
  simpa [neg_mul, sub_neg_eq_add] using num_sub_integral u (-(c : ℤ))

/-- The product of the reduced contact numerators in homogeneous coordinates. -/
theorem contactNumerators_eq_natAbs (u : ℚ) :
    let a := u.num
    let b : ℤ := u.den
    contactNumerators u =
      Int.natAbs ((a * (a + 20 * b) * (a + 30 * b)) *
        ((a + 15 * b) * (a + 24 * b) * (a + 60 * b))) := by
  dsimp only
  have hset : contactSet = ({0, -20, -30, -15, -24, -60} : Finset ℚ) := by decide
  have h15 : (u - (-15 : ℚ)).num = u.num + 15 * (u.den : ℤ) := by
    simpa using num_at_negative_nat u 15
  have h20 : (u - (-20 : ℚ)).num = u.num + 20 * (u.den : ℤ) := by
    simpa using num_at_negative_nat u 20
  have h24 : (u - (-24 : ℚ)).num = u.num + 24 * (u.den : ℤ) := by
    simpa using num_at_negative_nat u 24
  have h30 : (u - (-30 : ℚ)).num = u.num + 30 * (u.den : ℤ) := by
    simpa using num_at_negative_nat u 30
  have h60 : (u - (-60 : ℚ)).num = u.num + 60 * (u.den : ℤ) := by
    simpa using num_at_negative_nat u 60
  unfold contactNumerators
  rw [hset]
  simp (disch := norm_num) only [Finset.prod_insert, Finset.prod_singleton,
    sub_zero, h15, h20, h24, h30, h60, Int.natAbs_mul]
  ac_rfl

private theorem linear_natAbs_le (a : ℤ) (b c H : ℕ)
    (ha : a.natAbs ≤ H) (hb : b ≤ H) :
    (a + (c : ℤ) * (b : ℤ)).natAbs ≤ (1 + c) * H := by
  calc
    _ ≤ a.natAbs + ((c : ℤ) * (b : ℤ)).natAbs := Int.natAbs_add_le _ _
    _ = a.natAbs + c * b := by simp [Int.natAbs_mul]
    _ ≤ H + c * H := Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)
    _ = _ := by ring

/-- Here 15884400 is the product of one plus the absolute value of each mark. -/
theorem contactNumerators_le (u : ℚ) :
    contactNumerators u ≤ 15884400 * (max u.num.natAbs u.den) ^ 6 := by
  let H := max u.num.natAbs u.den
  have ha : u.num.natAbs ≤ H := le_max_left _ _
  have hb : u.den ≤ H := le_max_right _ _
  have h (c : ℕ) := linear_natAbs_le u.num u.den c H ha hb
  rw [contactNumerators_eq_natAbs]
  simp only [Int.natAbs_mul]
  calc
    _ ≤ (H * ((1 + 20) * H) * ((1 + 30) * H)) *
        (((1 + 15) * H) * ((1 + 24) * H) * ((1 + 60) * H)) :=
      Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul ha (h 20)) (h 30))
        (Nat.mul_le_mul (Nat.mul_le_mul (h 15) (h 24)) (h 60))
    _ = 15884400 * H ^ 6 := by ring

/-- The discriminant form in homogeneous coordinates. -/
def delta (a b : ℤ) : ℤ := 7 * a ^ 2 + 300 * a * b + 3600 * b ^ 2

theorem delta_eq_sum_sq (a b : ℤ) :
    delta a b = (2 * a + 30 * b) ^ 2 + 3 * (a + 30 * b) ^ 2 := by
  unfold delta
  ring

theorem delta_pos_of_den_ne_zero (a b : ℤ) (hb : b ≠ 0) : 0 < delta a b := by
  rw [delta_eq_sum_sq]
  by_cases hx : 2 * a + 30 * b = 0
  · have hy : a + 30 * b ≠ 0 := by omega
    have h := sq_pos_of_ne_zero hy
    nlinarith only [h, sq_nonneg (2 * a + 30 * b)]
  · have h := sq_pos_of_ne_zero hx
    nlinarith only [h, sq_nonneg (a + 30 * b)]

theorem delta_pos (u : ℚ) : 0 < delta u.num (u.den : ℤ) :=
  delta_pos_of_den_ne_zero _ _ (by exact_mod_cast u.den_ne_zero)

theorem delta_natAbs_le (u : ℚ) :
    (delta u.num (u.den : ℤ)).natAbs ≤ 3907 * (max u.num.natAbs u.den) ^ 2 := by
  let H := max u.num.natAbs u.den
  have ha : u.num.natAbs ≤ H := le_max_left _ _
  have hb : u.den ≤ H := le_max_right _ _
  unfold delta
  calc
    _ ≤ (7 * u.num ^ 2 + 300 * u.num * (u.den : ℤ)).natAbs +
        (3600 * (u.den : ℤ) ^ 2).natAbs := Int.natAbs_add_le _ _
    _ ≤ (7 * u.num ^ 2).natAbs + (300 * u.num * (u.den : ℤ)).natAbs +
        (3600 * (u.den : ℤ) ^ 2).natAbs :=
      Nat.add_le_add_right (Int.natAbs_add_le _ _) _
    _ = 7 * u.num.natAbs ^ 2 + 300 * u.num.natAbs * u.den + 3600 * u.den ^ 2 := by
      simp [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ 7 * H ^ 2 + 300 * H * H + 3600 * H ^ 2 := by gcongr
    _ = 3907 * H ^ 2 := by ring

theorem delta_le (u : ℚ) :
    delta u.num (u.den : ℤ) ≤ 3907 * (max u.num.natAbs u.den : ℤ) ^ 2 := by
  have h : ((delta u.num (u.den : ℤ)).natAbs : ℤ) ≤
      3907 * (max u.num.natAbs u.den : ℤ) ^ 2 := by
    exact_mod_cast delta_natAbs_le u
  simpa only [Int.natAbs_of_nonneg (delta_pos u).le] using h

/-- The same quadratic form controls the square of the naive height from below. -/
theorem height_sq_le_twice_delta_natAbs (u : ℚ) :
    (max u.num.natAbs u.den) ^ 2 ≤ 2 * (delta u.num (u.den : ℤ)).natAbs := by
  let a := u.num
  let b : ℤ := u.den
  have ha : a ^ 2 ≤ 2 * delta a b := by
    rw [delta_eq_sum_sq]
    nlinarith only [sq_nonneg ((2 * a + 30 * b) + (a + 30 * b)), sq_nonneg (a + 30 * b)]
  have hb : b ^ 2 ≤ 2 * delta a b := by
    rw [delta_eq_sum_sq]
    nlinarith only [sq_nonneg (2 * a + 30 * b), sq_nonneg (a + 30 * b),
      sq_nonneg ((2 * a + 30 * b) + 2 * (a + 30 * b))]
  have hδ : ((delta a b).natAbs : ℤ) = delta a b := Int.natAbs_of_nonneg (delta_pos u).le
  have ha' : a.natAbs ^ 2 ≤ 2 * (delta a b).natAbs := by
    have hs : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by
      rw [← Int.natAbs_pow, Int.natAbs_of_nonneg (sq_nonneg _)]
    exact_mod_cast (show ((a.natAbs ^ 2 : ℕ) : ℤ) ≤ 2 * ((delta a b).natAbs : ℤ) by
      rwa [hs, hδ])
  have hb' : u.den ^ 2 ≤ 2 * (delta a b).natAbs := by
    exact_mod_cast (show (u.den : ℤ) ^ 2 ≤ 2 * ((delta a b).natAbs : ℤ) by
      rw [hδ]
      exact hb)
  rcases le_total a.natAbs u.den with h | h
  · rw [max_eq_right h]
    exact hb'
  · rw [max_eq_left h]
    exact ha'

end ZInQ.BhargavaBurungale.ContactHeight
