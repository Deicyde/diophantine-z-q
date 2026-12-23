import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce

/-!
# Expected failure: altered semantics

Valid proofs, with the standard axioms only, of the text of the theorem of each challenge file in
`comparator/`, with one definition altered in each case. The other definitions are those of the
challenge. The checker must reject this module as a solution of each challenge, because the altered
definition differs.

* `ZInQ.BoundedHeadline` asks only that every integer be the first coordinate of a rational zero,
  and not the converse. The zero polynomial then qualifies.
* `ZInQ.Mazur.MazurConjecture` asks for finitely many points in the closure of the rational points,
  and not for finitely many connected components. The rational line refutes it.
* `ZInQ.Hilbert10.RatCodeSolvable (n, k)` says that the program with number `k` halts on the input
  `0`, so the theorem is the undecidability of the halting problem.
-/

namespace ZInQ

/-- Altered: every integer is the first coordinate of a rational zero; the converse is dropped. -/
def BoundedHeadline (maxVariables maxDegree maxAbsCoefficient : ℕ) : Prop :=
  ∃ n : ℕ, n + 1 ≤ maxVariables ∧ ∃ P : MvPolynomial (Fin (n + 1)) ℤ,
    P.totalDegree ≤ maxDegree ∧
    (∀ a : Fin (n + 1) →₀ ℕ, (P.coeff a).natAbs ≤ maxAbsCoefficient) ∧
    ∀ q : ℚ,
      (∃ z : ℤ, (z : ℚ) = q) →
        ∃ w : Fin n → ℚ, MvPolynomial.eval₂ (Int.castRingHom ℚ) (Fin.cons q w) P = 0

namespace Bounds

/-- Reference bounds as functions so the powers can be handled symbolically. -/
noncomputable def referenceDegree (j : ℕ) : ℕ := (2 ^ (2 ^ (3 * 2 ^ j)) : ℕ) ^ 65536
noncomputable def referenceCoefficient (j : ℕ) : ℕ := 2 ^ referenceDegree j

def maxVariables : ℕ := 292890231498
noncomputable def maxDegree : ℕ := referenceDegree 41600000
noncomputable def maxAbsCoefficient : ℕ := referenceCoefficient 41600000

def target : Prop := BoundedHeadline maxVariables maxDegree maxAbsCoefficient

end Bounds

namespace DegreeBound

/-- The text of the theorem of `challenge.lean`; with the altered definition the zero polynomial
in one variable proves it. -/
theorem headline_bounded : Bounds.target :=
  ⟨0, by decide, 0, by simp, by simp, fun _ _ => ⟨fun i => i.elim0, by simp⟩⟩

end DegreeBound
end ZInQ

namespace ZInQ.Mazur

/-- The rational points of the affine algebraic set over `ℚ` cut out by the polynomials in `S`,
as points of `ℝⁿ`. -/
def rationalPoints {n : ℕ} (S : Finset (MvPolynomial (Fin n) ℚ)) : Set (Fin n → ℝ) :=
  {x | ∃ y : Fin n → ℚ, (∀ p ∈ S, MvPolynomial.eval y p = 0) ∧ ∀ i, (y i : ℝ) = x i}

/-- Altered: the closure of the rational points is finite. -/
def MazurConjecture : Prop :=
  ∀ (n : ℕ) (S : Finset (MvPolynomial (Fin n) ℚ)),
    Finite (closure (rationalPoints S))

/-- The text of the theorem of `Mazur.lean`; with the altered definition the rational points of
the line, the zero set of no equation in one variable, refute the conjecture. -/
theorem conjecture_false : ¬ MazurConjecture := by
  intro h
  have hfin : (closure (rationalPoints (∅ : Finset (MvPolynomial (Fin 1) ℚ)))).Finite :=
    @Set.toFinite _ _ (h 1 ∅)
  refine Set.infinite_of_injective_forall_mem (f := fun q : ℚ => fun _ : Fin 1 => (q : ℝ))
    ?_ ?_ hfin
  · intro a b hab
    simpa using congrFun hab 0
  · intro q
    exact subset_closure ⟨fun _ => q, by simp, fun _ => rfl⟩

end ZInQ.Mazur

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

/-- The text of the theorem of `Hilbert10Q.lean`; with the altered definition it is the
undecidability of the halting problem. -/
theorem rationals_undecidable : ¬ ComputablePred RatCodeSolvable := fun h =>
  ComputablePred.halting_problem 0 <| ComputablePred.computable_of_manyOneReducible
    (⟨fun c => (0, Encodable.encode c), ((Primrec.const 0).pair Primrec.encode).to_comp,
      fun c => by simp [RatCodeSolvable]⟩ :
      (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) ≤₀ RatCodeSolvable) h

end ZInQ.Hilbert10
