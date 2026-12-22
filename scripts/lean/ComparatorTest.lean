import challenge
import Mazur
import Hilbert10Q
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open ZInQ

-- Check that a user-supplied triple means exactly the three stated bounds.
example (v d c : ℕ) : BoundedHeadline v d c ↔
    ∃ n : ℕ, n + 1 ≤ v ∧ ∃ P : MvPolynomial (Fin (n + 1)) ℤ,
      P.totalDegree ≤ d ∧
      (∀ a : Fin (n + 1) →₀ ℕ, (P.coeff a).natAbs ≤ c) ∧
      ∀ q : ℚ,
        (∃ w : Fin n → ℚ, MvPolynomial.eval₂ (Int.castRingHom ℚ) (Fin.cons q w) P = 0) ↔
          ∃ z : ℤ, (z : ℚ) = q := Iff.rfl

example (d c : ℕ) : ¬ BoundedHeadline 0 d c := by
  rintro ⟨n, hn, _⟩
  exact Nat.not_succ_le_zero n hn

private theorem half_not_integer : ¬ ∃ z : ℤ, (z : ℚ) = 1 / 2 := by
  rintro ⟨z, hz⟩
  have h : z * 2 = 1 := by
    exact_mod_cast (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).mp hz
  omega

example (v c : ℕ) : ¬ BoundedHeadline v 0 c := by
  rintro ⟨n, _, P, hd, _, heval⟩
  have hp := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
  obtain ⟨w, hw⟩ := (heval 0).2 ⟨0, by simp⟩
  apply half_not_integer
  apply (heval (1 / 2)).1
  refine ⟨w, ?_⟩
  rw [hp, MvPolynomial.eval₂_C] at hw ⊢
  exact hw

example (v d : ℕ) : ¬ BoundedHeadline v d 0 := by
  rintro ⟨n, _, P, _, hcoeff, heval⟩
  have hp : P = 0 := by
    ext a
    simpa using hcoeff a
  exact half_not_integer ((heval (1 / 2)).1 ⟨0, by simp [hp]⟩)

/-! ## The `Mazur` and `Hilbert10Q` challenges -/

-- The conjecture, written out: closures of rational points of affine algebraic sets over `ℚ`.
example : ZInQ.Mazur.MazurConjecture ↔
    ∀ (n : ℕ) (S : Finset (MvPolynomial (Fin n) ℚ)),
      Finite (ConnectedComponents (closure {x : Fin n → ℝ |
        ∃ y : Fin n → ℚ, (∀ p ∈ S, MvPolynomial.eval y p = 0) ∧ ∀ i, (y i : ℝ) = x i})) :=
  Iff.rfl

-- A code decodes as its documentation says: `[((0, 2), []), ((1, 0), [0, 0])]` is `X₀² - 2`.
example : ZInQ.Hilbert10.decodePolynomial 1 [((0, 2), []), ((1, 0), [0, 0])] =
    MvPolynomial.X 0 ^ 2 - 2 := by
  simp [ZInQ.Hilbert10.decodePolynomial, ZInQ.Hilbert10.codeVariable, pow_two]
  ring

-- Solvability over `ℤ` and `ℚ` concerns the same decoded polynomial.
example (a : ℕ × ℕ) : ZInQ.Hilbert10.RatCodeSolvable a ↔
    ∃ x : Fin a.1 → ℚ, MvPolynomial.eval₂ (Int.castRingHom ℚ) x
      (ZInQ.Hilbert10.decodePolynomial a.1 (ZInQ.Hilbert10.decodeCode a.2)) = 0 :=
  Iff.rfl

-- The two targets and the problems they relate, written out.
example : ZInQ.Mazur.target ↔ ¬ ZInQ.Mazur.MazurConjecture := Iff.rfl

example : ZInQ.Hilbert10.target ↔ (ZInQ.Hilbert10.Hilbert10Z → ZInQ.Hilbert10.Hilbert10Q) := Iff.rfl

example : ZInQ.Hilbert10.Hilbert10Z ↔ ¬ ComputablePred ZInQ.Hilbert10.IntCodeSolvable := Iff.rfl

example : ZInQ.Hilbert10.Hilbert10Q ↔ ¬ ComputablePred ZInQ.Hilbert10.RatCodeSolvable := Iff.rfl

example (a : ℕ × ℕ) : ZInQ.Hilbert10.IntCodeSolvable a ↔
    ∃ z : Fin a.1 → ℤ, MvPolynomial.eval z
      (ZInQ.Hilbert10.decodePolynomial a.1 (ZInQ.Hilbert10.decodeCode a.2)) = 0 :=
  Iff.rfl

-- Every list of terms has a number.
example (c : ZInQ.Hilbert10.PolynomialCode) :
    ZInQ.Hilbert10.decodeCode (Encodable.encode c) = c := by
  simp [ZInQ.Hilbert10.decodeCode]

/-! ## Sample equations

`2 X₀ - 1 = 0` has the rational solution `1 / 2` and no integer solution; `1 = 0` has none. So neither
solvability predicate is constant, and the two differ. -/

private abbrev twiceMinusOne : ℕ × ℕ :=
  (1, Encodable.encode ([((2, 0), [0]), ((0, 1), [])] : ZInQ.Hilbert10.PolynomialCode))

private abbrev one : ℕ × ℕ := (0, Encodable.encode ([((1, 0), [])] : ZInQ.Hilbert10.PolynomialCode))

example : ZInQ.Hilbert10.RatCodeSolvable twiceMinusOne := by
  refine ⟨fun _ => 1 / 2, ?_⟩
  simp [ZInQ.Hilbert10.decodeCode, ZInQ.Hilbert10.decodePolynomial, ZInQ.Hilbert10.codeVariable,
    ← MvPolynomial.coe_eval₂Hom]

example : ¬ ZInQ.Hilbert10.IntCodeSolvable twiceMinusOne := by
  rintro ⟨z, hz⟩
  simp [ZInQ.Hilbert10.decodeCode, ZInQ.Hilbert10.decodePolynomial, ZInQ.Hilbert10.codeVariable] at hz
  omega

example : ¬ ZInQ.Hilbert10.RatCodeSolvable one := by
  rintro ⟨x, hx⟩
  simp [ZInQ.Hilbert10.decodeCode, ZInQ.Hilbert10.decodePolynomial] at hx

example : ¬ ZInQ.Hilbert10.IntCodeSolvable one := by
  rintro ⟨z, hz⟩
  simp [ZInQ.Hilbert10.decodeCode, ZInQ.Hilbert10.decodePolynomial] at hz
