import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas

namespace ZInQ.Mazur

/-- The rational points of the affine algebraic set over `ℚ` cut out by the polynomials in `S`,
as points of `ℝⁿ`. -/
def rationalPoints {n : ℕ} (S : Finset (MvPolynomial (Fin n) ℚ)) : Set (Fin n → ℝ) :=
  {x | ∃ y : Fin n → ℚ, (∀ p ∈ S, MvPolynomial.eval y p = 0) ∧ ∀ i, (y i : ℝ) = x i}

/-- **Mazur's conjecture** on the topology of rational points, for affine algebraic sets over `ℚ`:
the closure of the rational points has only finitely many connected components. As `V(ℝ)` is closed
in `ℝⁿ`, this closure is the closure of `V(ℚ)` in `V(ℝ)`. -/
def MazurConjecture : Prop :=
  ∀ (n : ℕ) (S : Finset (MvPolynomial (Fin n) ℚ)),
    Finite (ConnectedComponents (closure (rationalPoints S)))

/-- Mazur's conjecture is false. -/
theorem conjecture_false : ¬ MazurConjecture := by
  sorry

end ZInQ.Mazur
