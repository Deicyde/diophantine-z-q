import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The definitions of `comparator/Mazur.lean`, for the solution

The solution proves a theorem of the same name as the one that `comparator/Mazur.lean` leaves open,
so it cannot import that file. This module repeats the challenge's definitions word for word. The
checker requires each of them to be identical to the challenge's, and
`scripts/lean/check_source.py` compares the text. The statement to read is the challenge, which also
gives the sources of the conjecture; this copy is part of the proof.

`target` is not in the challenge: it is the statement of the challenge's theorem, and
`src/Corollaries/Mazur.lean` proves it from a Diophantine definition of `ℤ` in `ℚ`.
-/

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

/-- The statement of the challenge's theorem: Mazur's conjecture is false. -/
def target : Prop := ¬ MazurConjecture

end ZInQ.Mazur
