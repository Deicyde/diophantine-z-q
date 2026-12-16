import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Hyperoperation

/-!
# The target statement

`ZInQ.FrozenTarget` is the statement of upstream's quarantined theorem
`ZInQ.exists_bounded_integer_polynomial_defining_integers` in
`lean/Frozen/BoundedIntegerPolynomial.lean`, Theorem 1.1 of the 11/5 manuscript.
`scripts/check_target.py` checks that the two statements agree token for token.

`ZInQ.Headline` is the qualitative headline: `ℤ` is a Diophantine subset of `ℚ`. It is `ZInQ.FrozenTarget`
with the number of variables quantified and without the bounds on the total degree and the coefficients, so
`ZInQ.headline_of_frozenTarget` derives it from the frozen target. Its statement is frozen too:
`scripts/check_target.py` checks it token for token against a copy of the maintainer's pick of 2026-12-13, which
`docs/DECISIONS.md` records.
-/

namespace ZInQ

/-- Theorem 1.1 of the 11/5 manuscript, exactly as frozen upstream. -/
def FrozenTarget : Prop :=
  ∃ P : MvPolynomial (Fin 292890231905) Int,
    P.totalDegree < hyperoperation 4 2 7 ∧
    (∀ m : Fin 292890231905 →₀ Nat,
      (P.coeff m).natAbs < hyperoperation 4 2 8) ∧
    ∀ q : Rat,
      (∃ w : Fin 292890231904 → Rat,
        MvPolynomial.eval₂ (Int.castRingHom Rat) (Fin.cons q w) P = 0) ↔
      ∃ z : Int, (z : Rat) = q

/-- The qualitative headline: `ℤ` is a Diophantine subset of `ℚ`. The integers are exactly the first coordinates
of the rational zeros of one polynomial with integer coefficients. -/
def Headline : Prop :=
  ∃ n : ℕ, ∃ P : MvPolynomial (Fin (n + 1)) ℤ, ∀ q : ℚ,
    (∃ w : Fin n → ℚ, MvPolynomial.eval₂ (Int.castRingHom ℚ) (Fin.cons q w) P = 0) ↔
      ∃ z : ℤ, (z : ℚ) = q

/-- The frozen target implies the headline, with `n = 292890231904`: drop the bounds on the total degree and the
coefficients. -/
theorem headline_of_frozenTarget (h : FrozenTarget) : Headline := by
  obtain ⟨P, -, -, hP⟩ := h
  exact ⟨292890231904, P, hP⟩

end ZInQ
