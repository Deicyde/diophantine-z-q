import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.Rat
import Mathlib.Computability.RE

/-!
# Hilbert's tenth problem over `ℚ`: the reference statement

Hilbert's tenth problem over a ring asks for an algorithm that decides whether a polynomial with
integer coefficients has a zero in the ring. Over `ℤ` there is none, by the theorem of Davis,
Putnam, Robinson and Matiyasevich (1970). Over `ℚ` the question was open. The theorem at the end
of this file states that there is none over `ℚ` either.

A pair `(n, k)` names an integer polynomial in `n` variables: `k` numbers a list of terms in
Mathlib's standard numbering of `PolynomialCode`, and the terms give the polynomial.
`RatCodeSolvable` says that this polynomial has a zero in `ℚⁿ`.

This file imports three Mathlib modules and nothing else. Only its final theorem is deliberately
unproved: that `sorry` is the question, and the file has no other. The proof is
`comparator/Hilbert10/Solution.lean`, which does not import this file. The checker compares the
two: the solution must prove a theorem of the same name and statement, and each definition below
must be identical to the definition of the same name in the solution, where they come from
`comparator/Hilbert10Q.lean`.

The check shows that the solution proves this statement. Whether the statement says what it is
meant to say is for a reader of this file to judge.
-/

namespace ZInQ.Hilbert10

open MvPolynomial

/-- A list of terms. The term `((a, b), v)` stands for `(a - b) * X v₁ * ⋯ * X vₖ`;
repeated indices give powers. -/
abbrev PolynomialCode := List ((ℕ × ℕ) × List ℕ)

/-- The variable with index `k` among `n` variables; an index `k ≥ n` stands for `0`. -/
noncomputable def codeVariable (n k : ℕ) : MvPolynomial (Fin n) ℤ :=
  if h : k < n then X ⟨k, h⟩ else 0

/-- The integer polynomial in `n` variables that a list of terms stands for. -/
noncomputable def decodePolynomial (n : ℕ) (c : PolynomialCode) : MvPolynomial (Fin n) ℤ :=
  (c.map fun t => C ((t.1.1 : ℤ) - t.1.2) * (t.2.map (codeVariable n)).prod).sum

/-- The list of terms with number `k` in Mathlib's standard numbering of `PolynomialCode`; every
list has a number. -/
def decodeCode (k : ℕ) : PolynomialCode :=
  (Encodable.decode (α := PolynomialCode) k).getD []

/-- The integer polynomial named by `(n, k)` has a zero in `ℚⁿ`. -/
def RatCodeSolvable (a : ℕ × ℕ) : Prop :=
  ∃ x : Fin a.1 → ℚ, eval₂ (Int.castRingHom ℚ) x (decodePolynomial a.1 (decodeCode a.2)) = 0

/-- **Hilbert's tenth problem over `ℚ` has a negative answer**: no algorithm decides whether an
integer polynomial has a rational zero. The proof is deliberately left open here. -/
theorem rationals_undecidable : ¬ ComputablePred RatCodeSolvable := by
  sorry

end ZInQ.Hilbert10
