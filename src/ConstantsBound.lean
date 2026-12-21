import OAI.NumberTheory.ABC.Effective.Statement
import ZInQKernel.Progressions.Final.Instance
import ZInQKernel.Size.Constants.FormalMultiple
import ZInQKernel.Multiplication.Completeness.SbIntegrality

/-!
# Explicit constants for the qualitative height estimate

All power identities are proved with variable exponents. The only arithmetic specific to
the abc cutoff is the evaluation of its innermost ceiling and multiplication by 50.
-/

namespace ZInQ.DegreeBound

open ZInQ.Size.AmbientPow
open OAI.NumberTheory.ABC

/-- The exponent in the effective abc multiplier, parametrized by its innermost index. -/
noncomputable def tower (j : ℕ) : ℕ := 2 ^ (2 ^ (3 * 2 ^ j))

/-- The exponent at δ = 1/11. -/
noncomputable def threshold : ℕ := tower 41600000

private theorem tower_lower_bound {i j : ℕ} (h : i ≤ j) : 2 ^ 2 ^ i ≤ tower j := by
  have h' : i ≤ 3 * 2 ^ j :=
    h.trans ((lt_two_natPow j).le.trans (Nat.le_mul_of_pos_left _ (by decide)))
  exact natPow_le_natPow_right (by decide) (natPow_le_natPow_right (by decide) h')

theorem threshold_large : 2 ^ 2 ^ 4624 ≤ threshold :=
  tower_lower_bound (j := 41600000) (by decide)

private theorem tower_eq (m : ℕ) :
    (2 : ℕ) ^ ((2 ^ ((2 ^ m) ^ 50)) ^ 3) = tower (m * 50) := by
  unfold tower
  rw [← natPow_mul, ← natPow_mul, Nat.mul_comm _ 3]

private theorem cutoff_formula (δ : ℝ) :
    Effective.cutoff δ = 3 ^ tower (⌈64000 / Effective.eta δ⌉₊ * 50) :=
  congrArg (fun n : ℕ => (3 : ℕ) ^ n) (tower_eq ⌈64000 / Effective.eta δ⌉₊)

private theorem cutoff_of {δ : ℝ} {j t : ℕ} (h : ⌈64000 / Effective.eta δ⌉₊ * 50 = j)
    (ht : t = tower j) : Effective.cutoff δ = 3 ^ t := by
  rw [ht, cutoff_formula δ, h]

theorem cutoff_eq : Effective.cutoff (1 / 11) = 3 ^ threshold := by
  have hc : 64000 / Effective.eta (1 / 11) = ((832000 : ℕ) : ℝ) := by
    norm_num [Effective.eta]
  have hm : ⌈64000 / Effective.eta (1 / 11)⌉₊ * 50 = 41600000 := by
    rw [hc, Nat.ceil_natCast]
  exact cutoff_of (δ := 1 / 11) (j := 41600000) (t := threshold) hm rfl

private theorem prime_dvd_one {p : ℕ} (hp : p ∈ Mult.S_mul) :
    p ∣ Syntax.Ns ∨ p ∣ Syntax.cstar := by
  rcases Mult.mem_S_mul.mp hp with h | h | ⟨_, h, _⟩
  · exact .inl (Mult.dvd_Ns_of_mem_S_b (Mult.mem_S_b.mpr (.inl h)))
  · exact .inl (Mult.dvd_Ns_of_mem_S_b (Mult.mem_S_b.mpr (.inr h)))
  · exact .inr h

/-- Each prime is counted only once, even if it divides both factors. -/
private theorem primes_dvd {S : Finset ℕ} {a b : ℕ}
    (hS : ∀ {p : ℕ}, p ∈ S → p.Prime) (hd : ∀ {p : ℕ}, p ∈ S → p ∣ a ∨ p ∣ b) :
    S.prod id ∣ a * b := by
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (hS hp).prime
  · intro p hp
    rcases hd hp with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _

private theorem product_bound {a b j k n : ℕ} (h : j ≤ k) (hn : k + 1 = n)
    (ha : a < 2 ^ 2 ^ j) (hb : b < 2 ^ 2 ^ k) : a * b ≤ 2 ^ 2 ^ n := by
  subst n
  have ha' : a ≤ 2 ^ 2 ^ k :=
    ha.le.trans (natPow_le_natPow_right (by decide) (natPow_le_natPow_right (by decide) h))
  calc
    a * b ≤ 2 ^ 2 ^ k * 2 ^ 2 ^ k := Nat.mul_le_mul ha' hb.le
    _ = 2 ^ 2 ^ (k + 1) := by rw [← natPow_add, ← Nat.mul_two, pow_succ]

private theorem primes_le_of {S : Finset ℕ} {a b j k n : ℕ}
    (hS : ∀ {p : ℕ}, p ∈ S → p.Prime) (hd : ∀ {p : ℕ}, p ∈ S → p ∣ a ∨ p ∣ b)
    (ha₀ : 0 < a) (hb₀ : 0 < b) (h : j ≤ k) (hn : k + 1 = n)
    (ha : a < 2 ^ 2 ^ j) (hb : b < 2 ^ 2 ^ k) : S.prod id ≤ 2 ^ 2 ^ n :=
  (Nat.le_of_dvd (Nat.mul_pos ha₀ hb₀) (primes_dvd hS hd)).trans (product_bound h hn ha hb)

theorem primes_le : Mult.S_mul.prod id ≤ 2 ^ 2 ^ 4618 :=
  primes_le_of (S := Mult.S_mul) (a := Syntax.Ns) (b := Syntax.cstar)
    (j := 4613) (k := 4617) (n := 4618) Mult.prime_of_mem_S_mul prime_dvd_one
    Syntax.Ns_pos Mult.cstar_pos (by decide) rfl
    (Size.Ns_bounds catalogueBound8).2 (Size.cstar_lt catalogueBound8)

end ZInQ.DegreeBound
