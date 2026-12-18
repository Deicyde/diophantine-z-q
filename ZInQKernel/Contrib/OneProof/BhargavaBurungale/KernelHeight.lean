import ZInQKernel.Contrib.OneProof.BhargavaBurungale.HeightFromABC
import ZInQKernel.Contrib.OneProof.FiniteHeightTest

/-!
# Classical ABC at the kernel's multiplication prime set

The coefficient-one logarithmic estimate applies directly to `Mult.S_mul`.
The implied constant is existential. The kernel's fixed threshold is not
asserted, even though only finitely many rational inputs can violate it.
-/

namespace ZInQ.BhargavaBurungale

private theorem mul_primes : ∀ p ∈ Mult.S_mul, Nat.Prime p := by
  intro p hp
  rcases Mult.mem_S_mul.mp hp with hs | hc | hd
  · exact (Mult.mem_S_ht.mp hs).1
  · obtain ⟨r, i, hr, hcop, _, rfl⟩ := Mult.mem_catalogue.mp hc
    rw [Syntax.cataloguePrime_catalogueModulus]
    exact Syntax.cataloguePrime_prime (Syntax.mem_unitResidues_catalogueModulus.mpr ⟨hr, hcop⟩) i
  · exact hd.1

/-- A witness for the precise normalization in `LogContactMin`. -/
theorem exists_kernel_log_bound (h : ClassicalABC) : ∃ C : ℝ, 1 ≤ C ∧ HeightBox.Bound C := by
  obtain ⟨B, hB⟩ := rationalLogHeightInput_of_classicalABC h Mult.S_mul mul_primes
  refine ⟨max B 1, le_max_right _ _, fun u hu => ?_⟩
  have h1 : (1 : ℝ) ≤ (contactSupport Mult.S_mul u : ℝ) :=
    Nat.one_le_cast.mpr (contactSupport_pos _ _)
  refine (hB u hu).trans ?_
  rw [mul_add, mul_one]
  exact add_le_add (le_max_left _ _) (le_mul_of_one_le_left (Real.log_nonneg h1) (le_max_right _ _))

theorem logContactMin_of_classicalABC (h : ClassicalABC) : LogContactMin := by
  obtain ⟨C, _, hC⟩ := exists_kernel_log_bound h
  exact ⟨C, hC⟩

theorem sixContactMinExists_of_classicalABC (h : ClassicalABC) : SixContactMinExists :=
  sixContactMinExists_of_logContactMin (logContactMin_of_classicalABC h)

/-- Finitely many possible failures of the original fixed six-contact inequality. -/
theorem finite_failures_of_classicalABC (h : ClassicalABC) :
    {u : ℚ | u ∉ contactSet ∧ heightH6 (heightD : ℝ) * (contactSupport Mult.S_mul u : ℝ) ^ 24 <
      ratHeight u}.Finite := HeightBox.finite_failures (logContactMin_of_classicalABC h)

end ZInQ.BhargavaBurungale

#print axioms ZInQ.BhargavaBurungale.logContactMin_of_classicalABC
#print axioms ZInQ.BhargavaBurungale.sixContactMinExists_of_classicalABC
#print axioms ZInQ.BhargavaBurungale.finite_failures_of_classicalABC
