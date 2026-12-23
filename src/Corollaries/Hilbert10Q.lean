import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.Rat
import Mathlib.Computability.RE
import ZInQKernel.Target
import ZInQKernel.Contrib.H10Reduction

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

/-- The integer polynomial named by `(n, k)` has a zero in `ℤⁿ`. -/
def IntCodeSolvable (a : ℕ × ℕ) : Prop :=
  ∃ z : Fin a.1 → ℤ, eval z (decodePolynomial a.1 (decodeCode a.2)) = 0

/-- Hilbert's tenth problem over `ℤ` has a negative answer: no algorithm decides whether an integer
polynomial has an integer zero. This is the theorem of Matiyasevich (1970), completing work of Davis,
Putnam and Robinson. -/
def Hilbert10Z : Prop := ¬ ComputablePred IntCodeSolvable

/-- Hilbert's tenth problem over `ℚ` has a negative answer: no algorithm decides whether an integer
polynomial has a rational zero. -/
def Hilbert10Q : Prop := ¬ ComputablePred RatCodeSolvable

/-- A negative answer to Hilbert's tenth problem over `ℤ` gives one over `ℚ`, given a Diophantine
definition of `ℤ` in `ℚ`. The reduction is `ZInQ.Contrib.H10Reduction.rational_not_computable`, whose
predicates unfold to the ones above. -/
theorem rationals_of_integers_of_headline (h : ZInQ.Headline) : Hilbert10Z → Hilbert10Q :=
  ZInQ.Contrib.H10Reduction.rational_not_computable h

end ZInQ.Hilbert10
