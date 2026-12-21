import challenge
import Mazur
import Hilbert10Q
import ConstantsBound
import HeightBound
import TemplateBound
import SizeAssembly
import ZInQBridge.RootNumber.Sign
import Corollaries.Mazur
import Corollaries.Hilbert10Q

/-!
# A Diophantine definition of the integers with explicit size bounds

The same integer polynomial has the claimed variable count, total degree
and coefficient bound. All tower comparisons are symbolic.

The file also proves the challenges of `Mazur.lean` and `Hilbert10Q.lean` from the
unbounded statement `ZInQ.Headline`: `ZInQ.Mazur.conjecture_false` and
`ZInQ.Hilbert10.rationals_of_integers`.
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

/-- An unconditional solution of the current three-parameter challenge. -/
theorem headline_bounded : Bounds.target :=
  at_index (j := 41600000) threshold_large cutoff_eq rfl

#print axioms ZInQ.DegreeBound.headline_bounded

end ZInQ.DegreeBound

/-- **Mazur's conjecture on the topology of rational points is false**, the challenge of
`Mazur.lean`. -/
theorem ZInQ.Mazur.conjecture_false : ZInQ.Mazur.target :=
  ZInQ.Mazur.target_of_headline ZInQ.Bridge.headline

/-- **Hilbert's tenth problem over `ℚ` has a negative answer**, given the negative answer over `ℤ`:
the challenge of `Hilbert10Q.lean`. -/
theorem ZInQ.Hilbert10.rationals_of_integers : ZInQ.Hilbert10.target :=
  ZInQ.Hilbert10.target_of_headline ZInQ.Bridge.headline

#print axioms ZInQ.Mazur.conjecture_false
#print axioms ZInQ.Hilbert10.rationals_of_integers
