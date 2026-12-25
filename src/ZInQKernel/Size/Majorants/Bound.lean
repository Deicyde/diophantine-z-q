import ZInQKernel.Size.Majorants.Cutoff

/-!
# Degree and coefficient bounds from a height-256 majorant

Blueprint: `size/majorants/degree-coefficient-bound.md` and `size/syntax-bounds.md`.

`maj_two_fifty_six` extracts the degree bound `B^2048` and `ℓ¹` coefficient-norm bound
`2^(B^2048)` from `Maj B 256 P`.
-/

namespace ZInQ.Size

open MvPolynomial ZInQ.Syntax ZInQ.Compiler.Universal

/-- The majorant at height `256`: degree at most `B^2048` and norm at most `2^(B^2048)`. -/
theorem maj_two_fifty_six {σ : Type*} {B : ℕ} {P : MvPolynomial σ ℤ} (h : Maj B 256 P) :
    P.totalDegree ≤ B ^ 2048 ∧ l1 P ≤ 2 ^ B ^ 2048 := by
  rw [maj_iff_of_ne_zero (by norm_num), show 8 * 256 = 2048 from rfl] at h
  exact h

end ZInQ.Size
