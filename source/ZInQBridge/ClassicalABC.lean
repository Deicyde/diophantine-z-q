import OAI.NumberTheory.ABC.Main
import ZInQKernel.Contrib.OneProof.BhargavaBurungale.ABCAlgebra

/-!
# Classical abc in the kernel's form, from OpenAI's theorem

`ZInQ.BhargavaBurungale.ClassicalABC` is the hypothesis of the kernel's derivation of the contact-height bounds
(`ZInQKernel/Contrib/OneProof/BhargavaBurungale/`): for every `ε > 0` there is `K > 0` with
`c ≤ K · rad(abc)^(1+ε)` for all coprime positive `a + b = c`.

OpenAI's `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` (`lean/OAI/NumberTheory/ABC/Main.lean` in openai/math;
its statement is the one in `lean/ComparatorChallenges/ClassicalABC.lean`) is the same inequality with three
differences: it asks that `a`, `b`, `c` be pairwise coprime, it is strict, and it does not say that the constant is
positive. The two radicals are the same function, `n.primeFactors.prod id`, defined once in each project.
-/

namespace ZInQ.Bridge

/-- OpenAI's radical and the kernel's are the same function. -/
theorem radical_eq (n : ℕ) :
    OAI.NumberTheory.ABC.radical n = ZInQ.BhargavaBurungale.radical n := rfl

/-- **Classical abc**, as the kernel states it, from OpenAI's `abc.variants.lt_constant_mul`. -/
theorem classicalABC : ZInQ.BhargavaBurungale.ClassicalABC := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  refine ⟨max K 1, lt_max_of_lt_right one_pos, fun a b c ha hb hc hsum hcop => ?_⟩
  -- `a` and `b` are coprime to `c = a + b` because they are coprime to each other.
  have hac : Nat.Coprime a c := by
    rw [← hsum]
    exact Nat.coprime_self_add_right.mpr hcop
  have hbc : Nat.Coprime b c := by
    rw [← hsum]
    exact Nat.coprime_add_self_right.mpr hcop.symm
  have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hcop
      | exact hcop.symm
      | exact hac
      | exact hac.symm
      | exact hbc
      | exact hbc.symm
  calc (c : ℝ) ≤ K * (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) :=
        (hK a b c ha hb hc hpair hsum).le
    _ ≤ max K 1 * (ZInQ.BhargavaBurungale.radical (a * b * c) : ℝ) ^ (1 + ε) := by
        rw [radical_eq]
        exact mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end ZInQ.Bridge
