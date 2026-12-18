import ZInQKernel.Multiplication.Soundness.FiniteBox
import ZInQKernel.Hypotheses.HeightExists

/-!
# Keeping a fourth index in the multiplication height certificate

The same slope predicate, with the shifts of the original triple, is used
for all four indices. A false triple bounds not only its own indices but
also the extra index. This does not use a numerical six-contact constant.
-/

namespace ZInQ.Marker
open Mult

/-- Two slopes for one rational coordinate, using the original three shifts
and the fixed base shift. -/
def Entry (n : Fin 3 → ℤ) (q : ℚ) : Prop :=
  ∃ x y : ℚ, x + y = q ∧ SlopePred x Syntax.ell (certShifts n) ∧
    SlopePred y Syntax.ell (certShifts n)

/-- Encode a point's two abscissa coordinates with one denominator. -/
def Row (n : Fin 3 → ℤ) (j : ℤ) : Prop :=
  ∃ b : ℚ, b ≠ 0 ∧ Entry n b ∧ Entry n (b * iota j 1) ∧ Entry n (b * iota j 2)

/-- The numerical coefficient is a proof parameter, not part of the slope tests. -/
def Estimate (A : ℝ) : Prop := ∀ u : ℚ, u ∉ contactSet →
  ratHeight u ≤ A * (contactSupport S_mul u : ℝ) ^ 24

private theorem slope_bound {A : ℝ} (ha : 1 ≤ A) (h : Estimate A)
    {n : Fin 3 → ℤ} (hf : n 0 * n 1 - n 2 ≠ 0) {t : ℚ}
    (ht : SlopePred t Syntax.ell (certShifts n)) :
    ratHeight t ≤ A * |((n 0 * n 1 - n 2 : ℤ) : ℝ)| ^ ((24 : ℝ) / 25) := by
  refine (slope_height_le_of (zero_le_one.trans ha) h (c₀ := (Syntax.cstar : ℤ))
    (ℓ := (Syntax.ell : ℚ)) (fun p hp hpS => ?_) n hf ht).2
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h324, hc, -, -⟩ := not_mem_S_mul hp hpS
  exact ⟨h324, by exact_mod_cast hc, padicValRat_ell_of_not_mem fun hb => hpS (S_b_subset_S_mul hb)⟩

/-- Reuse the finite-box inequality with a comparison triple `m`. The
slopes are still certified against `n`, never against `m`. -/
private theorem transfer {A : ℝ} (ha : 1 ≤ A) (h : Estimate A)
    {n : Fin 3 → ℤ} (hf : n 0 * n 1 - n 2 ≠ 0) (m : Fin 3 → ℤ)
    (hle : |n 0 * n 1 - n 2| ≤ |m 0 * m 1 - m 2|) (rows : ∀ i, Row n (m i)) :
    ∀ i, |(m i : ℝ)| < (48 * A) ^ 13 := by
  have hfm := abs_pos.mp ((abs_pos.mpr hf).trans_le hle)
  refine finite_box_of_heights ha m hfm fun i => ?_
  obtain ⟨b, hb, rb, r₁, r₂⟩ := rows i
  refine ⟨_, _, b, hb, rfl, rfl, fun q hq => ?_⟩
  have hr : Entry n q := by
    rcases hq with rfl | rfl | rfl
    exacts [r₁, r₂, rb]
  obtain ⟨x, y, rfl, hx, hy⟩ := hr
  have hh : ∀ t : ℚ, SlopePred t Syntax.ell (certShifts n) →
      ratHeight t ≤ A * |((m 0 * m 1 - m 2 : ℤ) : ℝ)| ^ ((24 : ℝ) / 25) := by
    intro t ht
    refine (slope_bound ha h hf ht).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans ha))
    exact Real.rpow_le_rpow (abs_nonneg _) (by exact_mod_cast hle) (by norm_num)
  refine ⟨x, y, 0, add_zero _, fun t ht => ?_⟩
  rcases ht with rfl | rfl | rfl
  · exact hh _ hx
  · exact hh _ hy
  · rw [show ratHeight 0 = 0 by simp [ratHeight]]
    exact mul_nonneg (zero_le_one.trans ha) (by positivity)

private theorem error_le {x y z d T : ℤ} (ht : 0 ≤ T) (hx : |x| < T) (hy : |y| < T)
    (hz : |z| < T) (hd : 2 * T + 2 ≤ |d|) : |x * y - z| ≤ |d * d - d| := by
  have h₁ : |x| * |y| ≤ T * T := mul_le_mul hx.le hy.le (abs_nonneg _) ht
  have h₂ : |d| * (|d| - 1) ≤ |d * d - d| := by
    rw [mul_sub, mul_one, ← abs_mul]
    exact abs_sub_abs_le_abs_sub _ _
  have h₃ : T * (T + 1) ≤ |d| * (|d| - 1) :=
    mul_le_mul (by omega) (by omega) (by omega) (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (show |x| * |y| + |z| ≤ T * (T + 1) by rw [mul_add, mul_one]; omega).trans (h₃.trans h₂)

/-- Once the fourth index is large, the original triple is true. This
requires no product over the false triples in a finite box. -/
theorem true_of_large_row {K : ℕ} (hk : 1 ≤ K) (h : Estimate K)
    (n : Fin 3 → ℤ) (d : ℤ) (rows : ∀ i, Row n (n i)) (rd : Row n d)
    (hd : 2 * (48 * K) ^ 13 + 2 ≤ d.natAbs) : n 0 * n 1 = n 2 := by
  by_contra hne
  have hf := sub_ne_zero.mpr hne
  have ha : 1 ≤ (K : ℝ) := by exact_mod_cast hk
  let T : ℤ := (48 * (K : ℤ)) ^ 13
  have hT : 0 ≤ T := by unfold T; positivity
  have hbox : ∀ i, |n i| < T := fun i => by
    unfold T
    exact_mod_cast transfer ha h hf n le_rfl rows i
  have hlarge : 2 * T + 2 ≤ |d| := by
    rw [Int.abs_eq_natAbs]
    unfold T
    exact_mod_cast hd
  have hle := error_le hT (hbox 0) (hbox 1) (hbox 2) hlarge
  have small : |d| < T := by
    unfold T
    exact_mod_cast transfer ha h hf (fun _ => d) hle (fun _ => rd) 0
  omega

end ZInQ.Marker

#print axioms ZInQ.Marker.true_of_large_row
