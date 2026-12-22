import challenge
import Mathlib.Tactic.NormNum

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
