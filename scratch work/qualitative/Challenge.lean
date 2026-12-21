import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.Tuple.Basic

namespace ZInQ

def Headline : Prop :=
  ∃ n : ℕ, ∃ P : MvPolynomial (Fin (n + 1)) ℤ, ∀ q : ℚ,
    (∃ w : Fin n → ℚ, MvPolynomial.eval₂ (Int.castRingHom ℚ) (Fin.cons q w) P = 0) ↔
      ∃ z : ℤ, (z : ℚ) = q

end ZInQ
