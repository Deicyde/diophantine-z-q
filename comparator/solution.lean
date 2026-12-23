import SolutionDefinitions.challenge
import SolutionDefinitions.Mazur
import SolutionDefinitions.Hilbert10Q
import ConstantsBound
import HeightBound
import TemplateBound
import SizeAssembly
import ZInQBridge.RootNumber.Sign
import Corollaries.Mazur
import Corollaries.Hilbert10Q
import Corollaries.Hilbert10Z

/-!
# The solution of the three challenges

Proofs of the theorems that `challenge.lean`, `Mazur.lean` and `Hilbert10Q.lean` leave open:

* `ZInQ.DegreeBound.headline_bounded`: one integer polynomial defines `ℤ` in `ℚ` and has the
  claimed variable count, total degree and coefficient bound. All tower comparisons are symbolic.
* `ZInQ.Mazur.conjecture_false`: Mazur's conjecture on the topology of rational points is false.
* `ZInQ.Hilbert10.rationals_undecidable`: Hilbert's tenth problem over `ℚ` has a negative answer.

The last two follow from the unbounded statement `ZInQ.Headline`, proved as `ZInQ.Bridge.headline`.
For Hilbert's tenth problem there are two steps:

* `ZInQ.Hilbert10.rationals_of_integers`: a negative answer over `ℤ` gives one over `ℚ`, because
  `ℤ` has a Diophantine definition in `ℚ`;
* `ZInQ.Hilbert10.integers_undecidable` (`src/Corollaries/Hilbert10Z.lean`): the answer over `ℤ`
  is negative, by the theorem of Davis, Putnam, Robinson and Matiyasevich as proved in
  `cameronfreer/hilbert10`.

Neither this module nor anything it imports imports a challenge file. The definitions in the three
statements are those of `comparator/SolutionDefinitions/`, which repeat the challenges' word for
word.
-/

namespace ZInQ.DegreeBound

/-- Apply the construction at any sufficiently large height threshold
that realizes the effective abc cutoff. -/
theorem headline_at {t : ℕ} (ht : 2 ^ 2 ^ 4624 ≤ t)
    (hK : OAI.NumberTheory.ABC.Effective.cutoff (1 / 11) = 3 ^ t) :
    BoundedHeadline 292890231498 (t ^ 65536) (2 ^ (t ^ 65536)) := by
  have hm : 2 ^ 2 ^ 4624 ≤ 4 * t :=
    ht.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hm1 : 1 ≤ 4 * t :=
    (Size.AmbientPow.one_le_natPow (by decide : 0 < (2 : ℕ)) _).trans hm
  have hpc : PoleCompleteness :=
    Bridge.poleCompleteness_of_vanishing
      (Bridge.vanishingAtOneCurves_of_rootNumber Bridge.rootNumberNegOneCurves)
  exact bounded_of_uniformHeight hm1 (uniform_of_abc ht hK primes_le) hpc
    Mult.slopeRepresentationAP (base_large hm) (degree_cap ht)
    (test_maj hm) (scale_maj hm) (close_bound hm)

-- Keep all exponents symbolic when identifying the proof constants with the
-- independently specified challenge. This avoids reducing a closed power.
private theorem at_index {t j : ℕ} (ht : 2 ^ 2 ^ 4624 ≤ t)
    (hK : OAI.NumberTheory.ABC.Effective.cutoff (1 / 11) = 3 ^ t) (he : t = tower j) :
    BoundedHeadline 292890231498 (Bounds.referenceDegree j) (Bounds.referenceCoefficient j) := by
  subst t
  exact headline_at ht hK

/-- **`ℤ` is Diophantine in `ℚ`**, by one polynomial within the three limits of `ZInQ.Bounds`:
the theorem that `challenge.lean` leaves open. -/
theorem headline_bounded : Bounds.target :=
  at_index (j := 41600000) threshold_large cutoff_eq rfl

#print axioms ZInQ.DegreeBound.headline_bounded

end ZInQ.DegreeBound

namespace ZInQ.Mazur

/-- **Mazur's conjecture is false**: the theorem that `Mazur.lean` leaves open. -/
theorem conjecture_false : ¬ MazurConjecture :=
  target_of_headline ZInQ.Bridge.headline

end ZInQ.Mazur

namespace ZInQ.Hilbert10

/-- A negative answer to Hilbert's tenth problem over `ℤ` gives one over `ℚ`. -/
theorem rationals_of_integers : target :=
  target_of_headline ZInQ.Bridge.headline

/-- **Hilbert's tenth problem over `ℚ` has a negative answer**: no algorithm decides whether an
integer polynomial has a rational zero. The theorem that `Hilbert10Q.lean` leaves open. -/
theorem rationals_undecidable : ¬ ComputablePred RatCodeSolvable :=
  rationals_of_integers integers_undecidable

end ZInQ.Hilbert10

#print axioms ZInQ.Mazur.conjecture_false
#print axioms ZInQ.Hilbert10.rationals_of_integers
#print axioms ZInQ.Hilbert10.rationals_undecidable
