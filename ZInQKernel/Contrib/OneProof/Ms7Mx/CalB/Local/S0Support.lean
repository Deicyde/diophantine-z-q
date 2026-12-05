import ZInQKernel.Contrib.OneProof.RC.Wiring.Data

/-!
# `cal`: the address input `S0 ℓ ⊆ S` from a level-support field

* **`S0_subset_of_twoN`** (PROVED): if every prime dividing `2·N` lies in `S` and every prime
  dividing `3ℓ` divides `2·N`, then `S0 ℓ = {2, 3} ∪ primes(ℓ)` lies in `S`. Generic in `S` and `N`:
  at the headline, `S := W.S`, the support field `hS2N` of the package and `calM`'s own `hN`.

Kind: PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalB.Local

open ZInQ.Manuscript.RC.Wiring (S0)

/-- **`S0 ℓ ⊆ S`** from a `2N`-support field and `3ℓ ∣ 2N` on primes. PROVED. -/
theorem S0_subset_of_twoN {ℓ : ℕ} {S : Finset ℕ} {N : ℕ}
    (hS2N : ∀ p : ℕ, Nat.Prime p → p ∣ 2 * N → p ∈ S)
    (hN : ∀ q : ℕ, Nat.Prime q → q ∣ 3 * ℓ → q ∣ 2 * N) : S0 ℓ ⊆ S := by
  intro p hp
  simp only [S0, Finset.mem_insert, Nat.mem_primeFactors] at hp
  rcases hp with rfl | rfl | ⟨hpp, hpl, -⟩
  · exact hS2N 2 Nat.prime_two (dvd_mul_right 2 N)
  · exact hS2N 3 Nat.prime_three (hN 3 Nat.prime_three (dvd_mul_right 3 ℓ))
  · exact hS2N p hpp (hN p hpp (dvd_mul_of_dvd_right hpl 3))

end ZInQ.Contrib.OneProof.Ms7Mx.CalB.Local
