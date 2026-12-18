import Mathlib

namespace ZInQ.BhargavaBurungale

/-- The product of the distinct prime divisors of a natural number. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The positive primitive triple bound at exponent twelve elevenths. -/
def TripleBound (L : ℕ) : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → x + y = z → Nat.Coprime x y →
    z ^ 11 ≤ L * radical (x * y * z) ^ 12

/-- Classical ABC stated independently for positive primitive triples. -/
def ClassicalABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε)

theorem exists_tripleBound_of_classical (hABC : ClassicalABC) : ∃ L : ℕ, TripleBound L := by
  obtain ⟨K, _, hb⟩ := hABC (1 / 11) (by norm_num)
  obtain ⟨L, hL⟩ := exists_nat_gt (K ^ (11 : ℕ))
  refine ⟨L, ?_⟩
  intro x y z hx hy hsum hco
  have hz : 0 < z := by omega
  let R : ℝ := radical (x * y * z)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hpow : (R ^ (1 + 1 / 11 : ℝ)) ^ (11 : ℕ) = R ^ (12 : ℕ) := by
    calc
      _ = (R ^ (1 + 1 / 11 : ℝ)) ^ (11 : ℝ) := (Real.rpow_natCast _ 11).symm
      _ = R ^ ((1 + 1 / 11 : ℝ) * 11) := (Real.rpow_mul hR _ _).symm
      _ = R ^ (12 : ℝ) := by norm_num
      _ = _ := Real.rpow_natCast _ 12
  have hbound : (z : ℝ) ^ (11 : ℕ) ≤ (L : ℝ) * R ^ (12 : ℕ) := by
    calc
      _ ≤ (K * R ^ (1 + 1 / 11 : ℝ)) ^ (11 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg z) (hb x y z hx hy hz hsum hco) 11
      _ = K ^ (11 : ℕ) * R ^ (12 : ℕ) := by rw [mul_pow, hpow]
      _ ≤ _ := mul_le_mul_of_nonneg_right hL.le (by positivity)
  dsimp only [R] at hbound
  exact_mod_cast hbound

/-- The two cubic products in the six-contact identity. -/
def firstCubic (a b : ℤ) : ℤ := a * (a + 20 * b) * (a + 30 * b)

def secondCubic (a b : ℤ) : ℤ := (a + 15 * b) * (a + 24 * b) * (a + 60 * b)

/-- The positive quadratic form in the six-contact identity. -/
def quadratic (a b : ℤ) : ℤ := (2 * a + 30 * b) ^ 2 + 3 * (a + 30 * b) ^ 2

theorem sixContact_identity (a b : ℤ) :
    quadratic a b ^ 3 = 243 * firstCubic a b ^ 2 + 100 * secondCubic a b ^ 2 := by
  unfold quadratic firstCubic secondCubic
  ring

theorem sixContact_identity_nat (a b : ℤ) :
    (quadratic a b).natAbs ^ 3 =
      243 * (firstCubic a b).natAbs ^ 2 + 100 * (secondCubic a b).natAbs ^ 2 := by
  have ha : 0 ≤ quadratic a b := by unfold quadratic; positivity
  have hf : 0 ≤ 243 * (firstCubic a b) ^ 2 := by positivity
  have hg : 0 ≤ 100 * (secondCubic a b) ^ 2 := by positivity
  have he := congrArg Int.natAbs (sixContact_identity a b)
  rwa [Int.natAbs_pow, Int.natAbs_add_of_nonneg hf hg, Int.natAbs_mul, Int.natAbs_mul,
    Int.natAbs_pow, Int.natAbs_pow] at he

/-- Power-only contraction, after primitive normalization and the radical comparison. -/
theorem heightPow_of_primitive_triple {L H x y z g D M : ℕ}
    (hABC : TripleBound L) (hH : 0 < H)
    (hx : 0 < x) (hy : 0 < y) (hadd : x + y = z) (hcop : Nat.Coprime x y)
    (hsize : H ^ 6 ≤ 8 * g * z)
    (hrad : radical (x * y * z) ^ 2 ≤ D * H ^ 10 * M) :
    H ^ 6 ≤ (8 * g) ^ 11 * L * D ^ 6 * M ^ 6 := by
  have habc := hABC x y z hx hy hadd hcop
  have hmul : H ^ 6 * H ^ 60 ≤ ((8 * g) ^ 11 * L * D ^ 6 * M ^ 6) * H ^ 60 := by
    calc
      _ = (H ^ 6) ^ 11 := by ring
      _ ≤ (8 * g * z) ^ 11 := by gcongr
      _ = (8 * g) ^ 11 * z ^ 11 := by ring
      _ ≤ (8 * g) ^ 11 * (L * radical (x * y * z) ^ 12) := by gcongr
      _ = (8 * g) ^ 11 * (L * (radical (x * y * z) ^ 2) ^ 6) := by ring
      _ ≤ (8 * g) ^ 11 * (L * (D * H ^ 10 * M) ^ 6) := by gcongr
      _ = _ := by ring
  by_contra hn
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right (lt_of_not_ge hn) (pow_pos hH _))

end ZInQ.BhargavaBurungale
