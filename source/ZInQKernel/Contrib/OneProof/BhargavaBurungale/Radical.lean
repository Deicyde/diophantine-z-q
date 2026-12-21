import ZInQKernel.Contrib.OneProof.BhargavaBurungale.Contacts

namespace ZInQ.BhargavaBurungale

open scoped BigOperators

/-- The product of primes whose exponent in a natural number is odd. -/
noncomputable def oddRadical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with Odd (n.factorization p), p

/-- One further copy of each odd-multiplicity prime makes the squared radical divide. -/
theorem radical_sq_dvd_mul_oddRadical {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.prod id) ^ 2 ∣ n * oddRadical n := by
  classical
  calc
    (n.primeFactors.prod id) ^ 2 = ∏ p ∈ n.primeFactors, p ^ 2 :=
      (Finset.prod_pow n.primeFactors 2 id).symm
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p *
        (if Odd (n.factorization p) then p else 1) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ ?_
      intro p hp
      obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
      have h1 : 1 ≤ n.factorization p := (hpPrime.dvd_iff_one_le_factorization hn).mp hpDvd
      by_cases hodd : Odd (n.factorization p)
      · rw [ite_eq_left hodd, ← pow_succ]
        exact Nat.pow_dvd_pow p (by omega)
      · rw [ite_eq_right hodd, mul_one]
        rw [Nat.odd_iff] at hodd
        exact Nat.pow_dvd_pow p (by omega)
    _ = n * oddRadical n := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn, oddRadical,
        Finset.prod_filter]

open Classical in
private noncomputable def contactPrimes (S : Finset ℕ) (u : ℚ) : Finset ℕ :=
  (contactNumerators u).primeFactors.filter fun p =>
    p ∉ S ∧ ∃ c ∈ contactSet, 0 < padicValRat p (u - c) ∧ Odd (padicValRat p (u - c))

private theorem prod_contactPrimes (S : Finset ℕ) (u : ℚ) :
    (contactPrimes S u).prod id = contactSupport S u := rfl

private theorem mem_contactPrimes_of_dvd {S : Finset ℕ} {u : ℚ} {p : ℕ} (hp : p.Prime)
    (hd : p ∣ contactSupport S u) : p ∈ contactPrimes S u := by
  rw [← prod_contactPrimes] at hd
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff hp.prime id).mp hd
  have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqPrime).mp hdq
  simpa only [hpq] using hq

/-- The positive odd contact product controls the excess of the squared radical
of the product of reduced numerators. -/
theorem radical_sq_dvd_contact_envelope {S : Finset ℕ} {u : ℚ} (hu : u ∉ contactSet) :
    ((contactNumerators u).primeFactors.prod id) ^ 2 ∣
      contactNumerators u * (S.prod id * contactSupport S u) := by
  classical
  have hdis : Disjoint S (contactPrimes S u) := by
    apply Finset.disjoint_left.mpr
    intro p hpS hpC
    exact (Finset.mem_filter.mp hpC).2.1 hpS
  apply (radical_sq_dvd_mul_oddRadical (contactNumerators_ne_zero hu)).trans
  apply Nat.mul_dvd_mul_left
  rw [← prod_contactPrimes, ← Finset.prod_union hdis]
  unfold oddRadical
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hmem, hodd⟩ := Finset.mem_filter.mp hp
  rw [Finset.mem_union]
  by_cases hpS : p ∈ S
  · exact Or.inl hpS
  · have hpPrime := Nat.prime_of_mem_primeFactors hmem
    exact Or.inr (mem_contactPrimes_of_dvd hpPrime
      (prime_dvd_contactSupport_of_odd_factorization hu hpPrime hpS hodd))

end ZInQ.BhargavaBurungale
