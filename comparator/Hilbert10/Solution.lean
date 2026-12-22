import solution
import Corollaries.Hilbert10Z

/-!
# Hilbert's tenth problem over `ℚ`: the solution

A proof of the reference statement `ZInQ.Hilbert10.rationals_undecidable` of
`comparator/Hilbert10/Challenge.lean`, from two theorems:

* `ZInQ.Hilbert10.rationals_of_integers` (`comparator/solution.lean`): a negative answer over `ℤ`
  gives one over `ℚ`, because `ℤ` has a Diophantine definition in `ℚ`;
* `ZInQ.Hilbert10.integers_undecidable` (`src/Corollaries/Hilbert10Z.lean`): the answer over `ℤ`
  is negative, by the theorem of Davis, Putnam, Robinson and Matiyasevich as proved in
  `cameronfreer/hilbert10`.

Neither this module nor anything it imports imports the reference statement. The definitions in
the statement are those of `comparator/Hilbert10Q.lean`, which the reference repeats.
-/

namespace ZInQ.Hilbert10

/-- **Hilbert's tenth problem over `ℚ` has a negative answer**: no algorithm decides whether an
integer polynomial has a rational zero. -/
theorem rationals_undecidable : ¬ ComputablePred RatCodeSolvable :=
  rationals_of_integers integers_undecidable

end ZInQ.Hilbert10

#print axioms ZInQ.Hilbert10.rationals_undecidable
