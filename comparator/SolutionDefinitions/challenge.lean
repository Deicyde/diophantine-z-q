import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The definitions of `comparator/challenge.lean`, for the solution

The solution proves a theorem of the same name as the one that `comparator/challenge.lean` leaves
open, so it cannot import that file. This module repeats the challenge's definitions word for word.
The checker requires each of them to be identical to the challenge's, and
`scripts/lean/check_source.py` compares the text. The statement to read is the challenge; this copy
is part of the proof.
-/

namespace ZInQ

/-- One polynomial over ℤ whose rational zeros project onto exactly ℤ.
All bounds are inclusive. The input q is counted among the variables. -/
def BoundedHeadline (maxVariables maxDegree maxAbsCoefficient : ℕ) : Prop :=
  ∃ n : ℕ, n + 1 ≤ maxVariables ∧ ∃ P : MvPolynomial (Fin (n + 1)) ℤ,
    P.totalDegree ≤ maxDegree ∧
    (∀ a : Fin (n + 1) →₀ ℕ, (P.coeff a).natAbs ≤ maxAbsCoefficient) ∧
    ∀ q : ℚ,
      (∃ w : Fin n → ℚ, MvPolynomial.eval₂ (Int.castRingHom ℚ) (Fin.cons q w) P = 0) ↔
        ∃ z : ℤ, (z : ℚ) = q

namespace Bounds

/-- Reference bounds as functions so the powers can be handled symbolically. -/
noncomputable def referenceDegree (j : ℕ) : ℕ := (2 ^ (2 ^ (3 * 2 ^ j)) : ℕ) ^ 65536
noncomputable def referenceCoefficient (j : ℕ) : ℕ := 2 ^ referenceDegree j

-- Edit these three limits independently to set a new challenge.
def maxVariables : ℕ := 292890231498
noncomputable def maxDegree : ℕ := referenceDegree 41600000
noncomputable def maxAbsCoefficient : ℕ := referenceCoefficient 41600000

def target : Prop := BoundedHeadline maxVariables maxDegree maxAbsCoefficient

end Bounds
end ZInQ
