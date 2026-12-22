import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.Tuple.Basic

/- Independent reference statement. The same P works for every input. -/
namespace ZInQ

def BoundedHeadline (varLimit degree magnitude : ℕ) : Prop :=
  ∃ m : ℕ, m + 1 ≤ varLimit ∧
    ∃ f : MvPolynomial (Fin (m + 1)) ℤ,
      f.totalDegree ≤ degree ∧
      (∀ u : Fin (m + 1) →₀ ℕ, (f.coeff u).natAbs ≤ magnitude) ∧
      ∀ x : ℚ,
        (∃ y : Fin m → ℚ, MvPolynomial.eval₂ (Int.castRingHom ℚ) (Fin.cons x y) f = 0) ↔
          ∃ k : ℤ, (k : ℚ) = x

namespace Bounds

noncomputable def referenceDegree (i : ℕ) : ℕ :=
  (2 ^ (2 ^ (3 * (2 ^ i))) : ℕ) ^ 65536

noncomputable def referenceCoefficient (i : ℕ) : ℕ :=
  2 ^ (referenceDegree i)

def maxVariables : ℕ := 292890231498
noncomputable def maxDegree : ℕ := referenceDegree 41600000
noncomputable def maxAbsCoefficient : ℕ := referenceCoefficient 41600000

def target : Prop := BoundedHeadline maxVariables maxDegree maxAbsCoefficient

end Bounds
end ZInQ
