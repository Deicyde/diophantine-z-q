import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Mazur's conjecture on the topology of rational points: the challenge

Mazur conjectured that for every variety `V` over `ℚ`, the closure of `V(ℚ)` in `V(ℝ)` has only
finitely many connected components (B. Mazur, *The topology of rational points*, Experiment. Math.
1 (1992), Conjecture 3; restated in *Speculations about the topology of rational points: an
up-date*, Astérisque 228 (1995)). No smoothness or irreducibility is assumed. Mazur observed that
the conjecture implies that `ℤ` is not Diophantine over `ℚ` (see also B. Poonen, *Hilbert's tenth
problem over rings of number-theoretic interest*, 2003, Corollary 12.12). The theorem at the end of
this file states that the conjecture is false.

It is stated here for affine algebraic sets over `ℚ`, the common zeros of finitely many polynomials
with rational coefficients. This is equivalent: a variety is covered by finitely many affine open
subsets, and the closure of a connected set is connected.

This is not Mazur's stronger Conjecture 1, about smooth varieties with Zariski-dense rational
points, which Colliot-Thélène, Skorobogatov and Swinnerton-Dyer disproved in 1997. Nor is it
related to Mazur's theorem on torsion points of elliptic curves.

This file imports three Mathlib modules and nothing else. Only its final theorem is deliberately
unproved: that `sorry` is the question, and the file has no other. The proof is
`comparator/solution.lean`, which does not import this file. The checker compares the two: the
solution must prove a theorem of the same name and statement, and each definition below must be
identical to the definition of the same name in the solution, where they come from
`comparator/SolutionDefinitions/Mazur.lean`.

The check shows that the solution proves this statement. Whether the statement says what it is
meant to say is for a reader of this file to judge.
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

/-- **Mazur's conjecture is false.** The proof is deliberately left open here. -/
theorem conjecture_false : ¬ MazurConjecture := by
  sorry

end ZInQ.Mazur
