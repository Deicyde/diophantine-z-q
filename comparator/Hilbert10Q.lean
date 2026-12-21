import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.Rat
import Mathlib.Computability.RE

/-!
# Hilbert's tenth problem over `ℚ`

A pair `(n, k)` names an integer polynomial in `n` variables: `k` numbers a list of terms in Mathlib's
standard numbering of `PolynomialCode`, and the terms give the polynomial. `IntCodeSolvable` and
`RatCodeSolvable` say that this polynomial has a zero in `ℤⁿ` or in `ℚⁿ`. Hilbert's tenth problem over
a ring asks for an algorithm that decides solvability over the ring; a negative answer says that the
predicate is not computable.

Over `ℤ` the answer is negative by Matiyasevich's theorem (1970), which completed work of Davis, Putnam
and Robinson. Over `ℚ` the question was open. A Diophantine definition of `ℤ` in `ℚ` reduces
solvability over `ℤ` to solvability over `ℚ`, so the negative answer over `ℤ` gives one over `ℚ`;
`target` states that implication.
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

/-- The integer polynomial named by `(n, k)` has a zero in `ℤⁿ`. -/
def IntCodeSolvable (a : ℕ × ℕ) : Prop :=
  ∃ z : Fin a.1 → ℤ, eval z (decodePolynomial a.1 (decodeCode a.2)) = 0

/-- The integer polynomial named by `(n, k)` has a zero in `ℚⁿ`. -/
def RatCodeSolvable (a : ℕ × ℕ) : Prop :=
  ∃ x : Fin a.1 → ℚ, eval₂ (Int.castRingHom ℚ) x (decodePolynomial a.1 (decodeCode a.2)) = 0

/-- **Hilbert's tenth problem over `ℤ`** has a negative answer: no algorithm decides whether an
integer polynomial has an integer zero. This is the theorem of Matiyasevich (1970), completing work
of Davis, Putnam and Robinson. -/
def Hilbert10Z : Prop := ¬ ComputablePred IntCodeSolvable

/-- **Hilbert's tenth problem over `ℚ`** has a negative answer: no algorithm decides whether an
integer polynomial has a rational zero. -/
def Hilbert10Q : Prop := ¬ ComputablePred RatCodeSolvable

/-- The challenge: the negative answer over `ℚ`, from the negative answer over `ℤ`. -/
def target : Prop := Hilbert10Z → Hilbert10Q

end ZInQ.Hilbert10
