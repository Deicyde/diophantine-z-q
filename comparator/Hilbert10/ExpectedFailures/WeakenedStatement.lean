import Hilbert10Q

/-!
# Expected failure: a weakened statement

A valid proof, with no axioms, of a weaker statement under the name of the reference statement of
`comparator/Hilbert10/Challenge.lean`. Every definition is the one of the reference. The checker
must reject it because the statement differs.
-/

namespace ZInQ.Hilbert10

/-- A statement that says nothing, under the name of the reference statement. -/
theorem rationals_undecidable : True := trivial

end ZInQ.Hilbert10
