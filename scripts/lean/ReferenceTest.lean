import Challenge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checks of the reference statement

`verify.sh` compiles `comparator/Hilbert10/Challenge.lean` as the module `Challenge` on a path that holds only
the dependencies, then compiles this file against it. The project's own modules are not on that path.
-/

open ZInQ.Hilbert10

-- The theorem that the reference leaves open, and the predicate in it, written out.
example : ¬ ComputablePred RatCodeSolvable := rationals_undecidable

example (a : ℕ × ℕ) : RatCodeSolvable a ↔
    ∃ x : Fin a.1 → ℚ, MvPolynomial.eval₂ (Int.castRingHom ℚ) x (decodePolynomial a.1 (decodeCode a.2)) = 0 :=
  Iff.rfl

-- A code decodes as its documentation says: `[((0, 2), []), ((1, 0), [0, 0])]` is `X₀² - 2`.
example : decodePolynomial 1 [((0, 2), []), ((1, 0), [0, 0])] = MvPolynomial.X 0 ^ 2 - 2 := by
  simp [decodePolynomial, codeVariable, pow_two]
  ring

-- An index that is not below the number of variables stands for `0`.
example : decodePolynomial 1 [((1, 0), [1])] = 0 := by
  simp [decodePolynomial, codeVariable]

-- Every list of terms has a number.
example (c : PolynomialCode) : decodeCode (Encodable.encode c) = c := by
  simp [decodeCode]

-- The predicate is not constant: `2 X₀ - 1 = 0` has the rational solution `1 / 2`, and `1 = 0` has none.
example : RatCodeSolvable (1, Encodable.encode ([((2, 0), [0]), ((0, 1), [])] : PolynomialCode)) := by
  refine ⟨fun _ => 1 / 2, ?_⟩
  simp [decodeCode, decodePolynomial, codeVariable, ← MvPolynomial.coe_eval₂Hom]

example : ¬ RatCodeSolvable (0, Encodable.encode ([((1, 0), [])] : PolynomialCode)) := by
  rintro ⟨x, hx⟩
  simp [decodeCode, decodePolynomial] at hx
