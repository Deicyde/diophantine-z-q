import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.Rat
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce

/-!
# Expected failure: altered semantics

A valid proof, with the standard axioms only, of the text of the reference statement of
`comparator/Hilbert10/Challenge.lean`, with one definition altered: `RatCodeSolvable (n, k)` here
says that the program with number `k` halts on the input `0`, so the theorem is the undecidability
of the halting problem. The other definitions are those of the reference. The checker must reject
it because `RatCodeSolvable` differs.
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

/-- Altered: the program with number `a.2` halts on the input `0`. -/
def RatCodeSolvable (a : ℕ × ℕ) : Prop :=
  (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code a.2) 0).Dom

/-- The text of the reference statement; with the altered definition it is the undecidability of
the halting problem. -/
theorem rationals_undecidable : ¬ ComputablePred RatCodeSolvable := fun h =>
  ComputablePred.halting_problem 0 <| ComputablePred.computable_of_manyOneReducible
    (⟨fun c => (0, Encodable.encode c), ((Primrec.const 0).pair Primrec.encode).to_comp,
      fun c => by simp [RatCodeSolvable]⟩ :
      (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) ≤₀ RatCodeSolvable) h

end ZInQ.Hilbert10
