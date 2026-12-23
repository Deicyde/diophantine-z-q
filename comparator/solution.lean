import BoundedStatement
import ConstantsBound
import HeightBound
import TemplateBound
import SizeAssembly
import ZInQBridge.RootNumber.Sign
import Corollaries.Mazur
import Corollaries.Hilbert10Q
import Corollaries.Hilbert10Z

/-!
# The solution

Proofs of the theorems that `challenge.lean`, `Mazur.lean` and `Hilbert10Q.lean` leave open. This
file does not import them: `src/BoundedStatement.lean` and `src/Corollaries/` repeat their definitions.
-/

namespace ZInQ
namespace DegreeBound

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

/-- `ℤ` is Diophantine in `ℚ`, by one polynomial within the three limits of `ZInQ.Bounds`. -/
theorem headline_bounded : Bounds.target :=
  at_index (j := 41600000) threshold_large cutoff_eq rfl

end DegreeBound
end ZInQ

namespace ZInQ.Mazur

/-- Mazur's conjecture is false. -/
theorem conjecture_false : ¬ MazurConjecture :=
  conjecture_false_of_headline ZInQ.Bridge.headline

end ZInQ.Mazur

namespace ZInQ.Hilbert10

/-- A negative answer to Hilbert's tenth problem over `ℤ` gives one over `ℚ`. -/
theorem rationals_of_integers : Hilbert10Z → Hilbert10Q :=
  rationals_of_integers_of_headline ZInQ.Bridge.headline

/-- Hilbert's tenth problem over `ℚ` has a negative answer: no algorithm decides whether an
integer polynomial has a rational zero. -/
theorem rationals_undecidable : ¬ ComputablePred RatCodeSolvable :=
  rationals_of_integers integers_undecidable

end ZInQ.Hilbert10
