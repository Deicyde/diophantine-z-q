import SolutionDefinitions.challenge
import SolutionDefinitions.Mazur
import SolutionDefinitions.Hilbert10Q

/-!
# Expected failure: weakened statements

Valid proofs, with no axioms, of a weaker statement under the name of the theorem of each challenge
file in `comparator/`. Every definition is the one of the challenge. The checker must reject this
module as a solution of each challenge, because the statement differs.
-/

/-- A statement that says nothing, under the name of the theorem of `challenge.lean`. -/
theorem ZInQ.DegreeBound.headline_bounded : True := trivial

/-- A statement that says nothing, under the name of the theorem of `Mazur.lean`. -/
theorem ZInQ.Mazur.conjecture_false : True := trivial

/-- A statement that says nothing, under the name of the theorem of `Hilbert10Q.lean`. -/
theorem ZInQ.Hilbert10.rationals_undecidable : True := trivial
