import Mathlib

/-!
# Primitive normalization of a positive sum

For positive naturals `X, Y` put `g = Nat.gcd X Y`, `x = X / g`, `y = Y / g` and
`z = (X + Y) / g`. Then `x, y, z` are positive, `x + y = z`, `x` and `y` are coprime,
`g * z = X + Y`, and `x ∣ X`, `y ∣ Y`, `z ∣ X + Y`.

Separate radical interface: if moreover `X + Y = n`, `n = Δ ^ 3`, `X = 243 * f ^ 2` and
`Y = 100 * g₀ ^ 2`, then every prime factor of `x * y * z` divides `30`, `Δ`, `f` or `g₀`;
hence the prime support of `x * y * z` lies in that of `30 * Δ * (f * g₀)`, and
`radical (x * y * z) ∣ 30 * Δ * radical (f * g₀)` as well as
`radical (x * y * z) ∣ radical (30 * Δ * (f * g₀))`.
-/

namespace RatABCPrimitive

/-- The primitive triple attached to positive naturals `X, Y`. -/
theorem primitive_triple {X Y g x y z : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (hg : g = X.gcd Y) (hx : x = X / g) (hy : y = Y / g) (hz : z = (X + Y) / g) :
    0 < g ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y = z ∧ Nat.Coprime x y ∧ g * z = X + Y ∧
      x ∣ X ∧ y ∣ Y ∧ z ∣ X + Y := by
  have hg0 : 0 < g := by
    rw [hg]
    exact Nat.gcd_pos_of_pos_left Y hX
  have hgX : g ∣ X := by
    rw [hg]
    exact Nat.gcd_dvd_left X Y
  have hgY : g ∣ Y := by
    rw [hg]
    exact Nat.gcd_dvd_right X Y
  have hgXY : g ∣ X + Y := dvd_add hgX hgY
  have hx0 : 0 < x := by
    rw [hx]
    exact Nat.div_pos (Nat.le_of_dvd hX hgX) hg0
  have hy0 : 0 < y := by
    rw [hy]
    exact Nat.div_pos (Nat.le_of_dvd hY hgY) hg0
  have hsum : x + y = z := by
    rw [hx, hy, hz]
    exact (Nat.add_div_of_dvd_right hgX).symm
  have hz0 : 0 < z := by
    rw [← hsum]
    exact Nat.lt_of_lt_of_le hx0 (Nat.le_add_right x y)
  refine ⟨hg0, hx0, hy0, hz0, hsum, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx, hy, hg]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left Y hX)
  · rw [hz]
    exact Nat.mul_div_cancel' hgXY
  · rw [hx]
    exact Nat.div_dvd_of_dvd hgX
  · rw [hy]
    exact Nat.div_dvd_of_dvd hgY
  · rw [hz]
    exact Nat.div_dvd_of_dvd hgXY

/-- Non-vanishing of `f`, `g₀`, `Δ` in the radical interface. -/
theorem contact_ne_zero {X Y n Δ f g₀ : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (hn : X + Y = n) (hΔ : n = Δ ^ 3) (hXf : X = 243 * f ^ 2) (hYg : Y = 100 * g₀ ^ 2) :
    f ≠ 0 ∧ g₀ ≠ 0 ∧ Δ ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rw [hXf, h0] at hX
    simp at hX
  · intro h0
    rw [hYg, h0] at hY
    simp at hY
  · intro h0
    have h : X + Y = Δ ^ 3 := hn.trans hΔ
    rw [h0] at h
    simp at h
    omega

/-- Every prime factor of `x * y * z` divides `30`, `Δ`, `f` or `g₀`. -/
theorem prime_dvd_cases {X Y g x y z n Δ f g₀ p : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (hg : g = X.gcd Y) (hx : x = X / g) (hy : y = Y / g) (hz : z = (X + Y) / g)
    (hn : X + Y = n) (hΔ : n = Δ ^ 3) (hXf : X = 243 * f ^ 2) (hYg : Y = 100 * g₀ ^ 2)
    (hp : p.Prime) (hpd : p ∣ x * y * z) :
    p ∣ 30 ∨ p ∣ Δ ∨ p ∣ f ∨ p ∣ g₀ := by
  obtain ⟨-, -, -, -, -, -, -, hxX, hyY, hzS⟩ := primitive_triple hX hY hg hx hy hz
  rcases (hp.dvd_mul).1 hpd with h | h
  · rcases (hp.dvd_mul).1 h with h | h
    · have hpX : p ∣ X := dvd_trans h hxX
      have e : (243 : ℕ) = 3 ^ 5 := by norm_num
      rw [hXf, e] at hpX
      rcases (hp.dvd_mul).1 hpX with h3 | hf
      · left
        exact dvd_trans (hp.dvd_of_dvd_pow h3) (by norm_num)
      · right; right; left
        exact hp.dvd_of_dvd_pow hf
    · have hpY : p ∣ Y := dvd_trans h hyY
      have e : (100 : ℕ) = 2 ^ 2 * 5 ^ 2 := by norm_num
      rw [hYg, e] at hpY
      rcases (hp.dvd_mul).1 hpY with h25 | hg'
      · left
        rcases (hp.dvd_mul).1 h25 with h2 | h5
        · exact dvd_trans (hp.dvd_of_dvd_pow h2) (by norm_num)
        · exact dvd_trans (hp.dvd_of_dvd_pow h5) (by norm_num)
      · right; right; right
        exact hp.dvd_of_dvd_pow hg'
  · right; left
    have hpD : p ∣ Δ ^ 3 := by
      rw [← hΔ, ← hn]
      exact dvd_trans h hzS
    exact hp.dvd_of_dvd_pow hpD

/-- Prime support bound. -/
theorem primeFactors_subset {X Y g x y z n Δ f g₀ : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (hg : g = X.gcd Y) (hx : x = X / g) (hy : y = Y / g) (hz : z = (X + Y) / g)
    (hn : X + Y = n) (hΔ : n = Δ ^ 3) (hXf : X = 243 * f ^ 2) (hYg : Y = 100 * g₀ ^ 2) :
    (x * y * z).primeFactors ⊆ (30 * Δ * (f * g₀)).primeFactors := by
  obtain ⟨hf0, hg0, hΔ0⟩ := contact_ne_zero hX hY hn hΔ hXf hYg
  intro p hp
  obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
  refine Nat.mem_primeFactors.2 ⟨hpp, ?_, mul_ne_zero (mul_ne_zero (by norm_num) hΔ0)
    (mul_ne_zero hf0 hg0)⟩
  rcases prime_dvd_cases hX hY hg hx hy hz hn hΔ hXf hYg hpp hpd with h | h | h | h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h Δ) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 30) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h g₀) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h f) _

/-- Radical bound, product-over-prime-factors form. -/
theorem prod_primeFactors_dvd {X Y g x y z n Δ f g₀ : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (hg : g = X.gcd Y) (hx : x = X / g) (hy : y = Y / g) (hz : z = (X + Y) / g)
    (hn : X + Y = n) (hΔ : n = Δ ^ 3) (hXf : X = 243 * f ^ 2) (hYg : Y = 100 * g₀ ^ 2) :
    (∏ p ∈ (x * y * z).primeFactors, p) ∣ 30 * Δ * ∏ p ∈ (f * g₀).primeFactors, p := by
  obtain ⟨hf0, hg0, -⟩ := contact_ne_zero hX hY hn hΔ hXf hYg
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Nat.mem_primeFactors.1 hp).1.prime
  · intro p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
    rcases prime_dvd_cases hX hY hg hx hy hz hn hΔ hXf hYg hpp hpd with h | h | h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h Δ) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 30) _
    · apply dvd_mul_of_dvd_right
      exact Finset.dvd_prod_of_mem (fun q : ℕ => q)
        (Nat.mem_primeFactors.2 ⟨hpp, dvd_mul_of_dvd_left h g₀, mul_ne_zero hf0 hg0⟩)
    · apply dvd_mul_of_dvd_right
      exact Finset.dvd_prod_of_mem (fun q : ℕ => q)
        (Nat.mem_primeFactors.2 ⟨hpp, dvd_mul_of_dvd_right h f, mul_ne_zero hf0 hg0⟩)

/-- Radical bound: `radical (x * y * z) ∣ 30 * Δ * radical (f * g₀)`. -/
theorem radical_dvd {X Y g x y z n Δ f g₀ : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (hg : g = X.gcd Y) (hx : x = X / g) (hy : y = Y / g) (hz : z = (X + Y) / g)
    (hn : X + Y = n) (hΔ : n = Δ ^ 3) (hXf : X = 243 * f ^ 2) (hYg : Y = 100 * g₀ ^ 2) :
    UniqueFactorizationMonoid.radical (x * y * z) ∣
      30 * Δ * UniqueFactorizationMonoid.radical (f * g₀) := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors]
  exact prod_primeFactors_dvd hX hY hg hx hy hz hn hΔ hXf hYg

/-- Stronger radical bound: `radical (x * y * z) ∣ radical (30 * Δ * (f * g₀))`. -/
theorem radical_dvd_radical {X Y g x y z n Δ f g₀ : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (hg : g = X.gcd Y) (hx : x = X / g) (hy : y = Y / g) (hz : z = (X + Y) / g)
    (hn : X + Y = n) (hΔ : n = Δ ^ 3) (hXf : X = 243 * f ^ 2) (hYg : Y = 100 * g₀ ^ 2) :
    UniqueFactorizationMonoid.radical (x * y * z) ∣
      UniqueFactorizationMonoid.radical (30 * Δ * (f * g₀)) := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors]
  exact Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q)
    (primeFactors_subset hX hY hg hx hy hz hn hΔ hXf hYg)

end RatABCPrimitive

#print axioms RatABCPrimitive.primitive_triple
#print axioms RatABCPrimitive.contact_ne_zero
#print axioms RatABCPrimitive.prime_dvd_cases
#print axioms RatABCPrimitive.primeFactors_subset
#print axioms RatABCPrimitive.prod_primeFactors_dvd
#print axioms RatABCPrimitive.radical_dvd
#print axioms RatABCPrimitive.radical_dvd_radical
