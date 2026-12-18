import ZInQKernel.Hypotheses.Height

namespace ZInQ.BhargavaBurungale

/-- Subtraction of an integral mark preserves the denominator and does not require
renormalizing the resulting numerator. -/
theorem num_sub_integral (u : ℚ) (c : ℤ) :
    (u - (c : ℚ)).num = u.num - c * (u.den : ℤ) := by
  have hd : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hu : (u.num : ℚ) = u * (u.den : ℚ) := (div_eq_iff hd).mp u.num_div_den
  have hv : ((u - (c : ℚ)).num : ℚ) = (u - (c : ℚ)) * (u.den : ℚ) := by
    have hh := (u - (c : ℚ)).num_div_den
    rw [Rat.sub_intCast_den] at hh
    exact (div_eq_iff hd).mp hh
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [hv, hu]
  ring

/-- A prime dividing a reduced numerator cannot also divide the denominator. -/
theorem prime_not_dvd_den {u : ℚ} {p : ℕ} (hp : p.Prime) (hn : p ∣ u.num.natAbs) :
    ¬ p ∣ u.den := by
  intro hd
  have hg : p ∣ u.num.natAbs.gcd u.den := Nat.dvd_gcd hn hd
  rw [u.reduced.gcd_eq_one] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

/-- At a prime dividing the reduced numerator, the rational valuation equals
the valuation of its absolute numerator. -/
theorem val_eq_of_dvd_num {u : ℚ} {p : ℕ} (hp : p.Prime) (hn : p ∣ u.num.natAbs) :
    padicValRat p u = (padicValNat p u.num.natAbs : ℤ) := by
  rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd (prime_not_dvd_den hp hn), Nat.cast_zero, sub_zero]
  rfl

open scoped BigOperators

/-- Product of the absolute reduced numerators at the six integral marks. -/
def contactNumerators (u : ℚ) : ℕ :=
  ∏ c ∈ contactSet, (u - c).num.natAbs

private theorem num_ne_zero_of_contact {u c : ℚ} (hu : u ∉ contactSet) (hc : c ∈ contactSet) :
    (u - c).num.natAbs ≠ 0 := by
  rw [Int.natAbs_ne_zero, Rat.num_ne_zero, sub_ne_zero]
  rintro rfl
  exact hu hc

/-- The contact numerator product is positive away from the marked values. -/
theorem contactNumerators_ne_zero {u : ℚ} (hu : u ∉ contactSet) : contactNumerators u ≠ 0 := by
  unfold contactNumerators
  exact Finset.prod_ne_zero_iff.mpr (fun _ hc => num_ne_zero_of_contact hu hc)

/-- Odd multiplicity in the numerator product forces a positive odd contact
valuation away from the excluded primes. The argument does not require uniqueness
of the mark at which the odd valuation occurs. -/
theorem prime_dvd_contactSupport_of_odd_factorization {S : Finset ℕ} {u : ℚ} {p : ℕ}
    (hu : u ∉ contactSet) (hp : p.Prime) (hS : p ∉ S)
    (ho : Odd ((contactNumerators u).factorization p)) : p ∣ contactSupport S u := by
  classical
  have heq : (contactNumerators u).factorization p =
      ∑ c ∈ contactSet, (u - c).num.natAbs.factorization p := by
    unfold contactNumerators
    rw [Nat.factorization_prod (fun _ hc => num_ne_zero_of_contact hu hc), Finsupp.finsetSum_apply]
  rw [heq] at ho
  have hex : ∃ c ∈ contactSet, Odd ((u - c).num.natAbs.factorization p) := by
    by_contra! h
    have hd : 2 ∣ ∑ c ∈ contactSet, (u - c).num.natAbs.factorization p := by
      apply Finset.dvd_sum
      intro c hc
      have hn := h c hc
      rw [Nat.odd_iff] at hn
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    rw [Nat.odd_iff] at ho
    have hm := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  obtain ⟨c, hc, hodd⟩ := hex
  have hpos : 0 < (u - c).num.natAbs.factorization p := by
    rw [Nat.odd_iff] at hodd
    omega
  have hnum : p ∣ (u - c).num.natAbs :=
    (hp.dvd_iff_one_le_factorization (num_ne_zero_of_contact hu hc)).mpr hpos
  apply (prime_dvd_contactSupport_iff hu hp).mpr
  refine ⟨hS, c, hc, ?_⟩
  rw [val_eq_of_dvd_num hp hnum, ← Nat.factorization_def _ hp]
  exact ⟨by exact_mod_cast hpos, (Int.odd_coe_nat _).mpr hodd⟩

end ZInQ.BhargavaBurungale
