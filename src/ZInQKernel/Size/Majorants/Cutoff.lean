import ZInQKernel.Size.Majorants.RecipeHeights
import ZInQKernel.Size.Constants.FormalMultiple
import ZInQKernel.Size.Norms.Defs
import ZInQKernel.Size.Norms.Estimates
import ZInQKernel.Size.Norms.Substitution
import ZInQKernel.Size.Norms.Pair
import ZInQKernel.Size.Norms.Quadratic
import ZInQKernel.Size.Norms.DivisionPolynomials
import ZInQKernel.Size.Norms.Coordinates
import ZInQKernel.Size.Norms.Guard
import ZInQKernel.Size.Norms.Constructors

/-!
# Helper bounds for admissible cutoffs

Blueprint: `size/majorants/admissible-cutoff.md`.

Helper inequalities used by `TemplateBound` to show that the variable cutoff base satisfies the
hypotheses of the template majorant for the constructed library with the specification constructors.
-/

namespace ZInQ.Size

open MvPolynomial ZInQ.Syntax AmbientPow

/-- `2 · 2^(2^k) ≤ 2^(2^(k+1))`. -/
theorem two_mul_two_pow_two_pow_le (k : ℕ) : 2 * 2 ^ 2 ^ k ≤ 2 ^ 2 ^ (k + 1) := by
  have h1 : 1 ≤ 2 ^ k := one_le_natPow (by norm_num) k
  calc 2 * 2 ^ 2 ^ k = 2 ^ (2 ^ k + 1) := by rw [natPow_add, pow_one, mul_comm]
    _ ≤ 2 ^ 2 ^ (k + 1) := natPow_le_natPow_right (by norm_num) (by rw [pow_succ]; omega)

theorem two_pow_two_pow_mono {j k : ℕ} (h : j ≤ k) : 2 ^ 2 ^ j ≤ 2 ^ 2 ^ k :=
  natPow_le_natPow_right (by norm_num) (natPow_le_natPow_right (by norm_num) h)

/-- The constructors of the specification satisfy the uniform bounds at every `B ≥ 2^20`. -/
theorem specConstructors_bounds {B : ℕ} (hB : 2 ^ 20 ≤ B) : ConstructorBounds specConstructors B :=
  ⟨fun n hn c => psi_uniform hB n hn c, fun T h0 hT => guard_uniform hB T h0 (by omega)⟩

theorem natAbs_psi_le {ε n : ℤ} (hn : n ∈ [ε, ε + 1, ε + -1, 2 * ε]) :
    n.natAbs + 1 ≤ 2 * ε.natAbs + 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> omega

/-- The guard condition for a natural cutoff `t` and `B = t + 1` (proved for a variable, so
that the kernel never meets `T` in two different forms). -/
theorem guard_cond_of (t : ℕ) : 0 ≤ (t : ℤ) ∧ (t : ℤ).natAbs + 1 ≤ t + 1 :=
  ⟨Int.natCast_nonneg t, by rw [Int.natAbs_natCast]⟩

theorem fixed_cond_of {l t : ℕ} (h : l ≤ t) : (l : ℤ).natAbs + 1 ≤ t + 1 := by
  rw [Int.natAbs_natCast]; omega

theorem two_mul_add_two_le {a X : ℕ} (h : a < X) : 2 * a + 2 ≤ 2 * X := by omega

end ZInQ.Size
