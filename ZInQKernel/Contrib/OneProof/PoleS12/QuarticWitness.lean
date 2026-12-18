import ZInQKernel.Hypotheses.Pole

/-!
# A quartic sufficient condition for pole solubility

With all six binary variables zero, the first square has a rational parametrization.
The second square then follows from a rational point on a quartic, provided the
parameter does not make the inverse witness undefined.
-/

namespace ZInQ

/-- Denominator of the parametrization for the first square. -/
def poleQuarticD (B x : ℚ) : ℚ := 1 + 3 * B * x ^ 2

/-- Second quadratic factor of the quartic. -/
def poleQuarticF (B x : ℚ) : ℚ := (1 - B * x) ^ 2 + 3 * B * (1 - x) ^ 2

private theorem quartic_first_square (B x D : ℚ) (hD : D ≠ 0)
    (hd : D = poleQuarticD B x) :
    (4 * B * B * x / D) ^ 2 =
      B * (B - B * (1 - B * x ^ 2) / D) * (B + 3 * (B * (1 - B * x ^ 2) / D)) := by
  field_simp
  rw [hd, poleQuarticD]
  ring

private theorem quartic_second_square (B x D Y : ℚ) (hD : D ≠ 0)
    (hY : Y ^ 2 = D * poleQuarticF B x) :
    let e := B * (1 - B * x ^ 2) / D
    let H := B ^ 2 * (1 - B)
    let z := B * Y / D
    (4 * B ^ 3 * B * (1 - x) * (1 - B * x) / D) ^ 2 =
      B * (B * z ^ 2 - e * H) * (B * z ^ 2 + 3 * e * H) := by
  intro e H z
  have hz : z ^ 2 = B ^ 2 * poleQuarticF B x / D := by
    unfold z
    rw [div_pow, mul_pow, hY]
    field_simp
  have h₁ : B * z ^ 2 - e * H = 4 * B ^ 4 * (1 - x) ^ 2 / D := by
    rw [hz]
    unfold e H poleQuarticF
    ring
  have h₂ : B * z ^ 2 + 3 * e * H = 4 * B ^ 3 * (1 - B * x) ^ 2 / D := by
    rw [hz]
    unfold e H poleQuarticF
    ring
  rw [h₁, h₂]
  ring

private theorem quartic_nonzero {B x Y : ℚ} (hB : 0 < B) (hhalf : B < 1 / 2)
    (hY : Y ^ 2 = poleQuarticD B x * poleQuarticF B x) : Y ≠ 0 := by
  have hD : 0 < poleQuarticD B x := by unfold poleQuarticD; positivity
  have hF : 0 < poleQuarticF B x := by
    unfold poleQuarticF
    by_cases hx : x = 1
    · subst x
      have h : 0 < 1 - B := by linarith
      rw [mul_one]
      positivity
    · have h : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      positivity
  have hpos : 0 < Y ^ 2 := hY.symm ▸ mul_pos hD hF
  intro heq
  rw [heq] at hpos
  norm_num at hpos

/-- A nondegenerate rational point on the quartic gives a pole witness with `m = 1`. -/
theorem poleSoluble_of_quartic {B x Y : ℚ} (hB : 0 < B) (hhalf : B < 1 / 2)
    (hY : Y ^ 2 = poleQuarticD B x * poleQuarticF B x) (hx : B * x ^ 2 ≠ 1) :
    PoleSoluble B := by
  let D := poleQuarticD B x
  let H := B ^ 2 * (1 - B)
  let e := B * (1 - B * x ^ 2) / D
  let z := B * Y / D
  let r₁ := 4 * B * B * x / D
  let r₂ := 4 * B ^ 3 * B * (1 - x) * (1 - B * x) / D
  have hD : D ≠ 0 := by unfold D poleQuarticD; positivity
  have he : e ≠ 0 := div_ne_zero (mul_ne_zero hB.ne' (sub_ne_zero.mpr hx.symm)) hD
  have hH : H ≠ 0 := by
    have h : 0 < 1 - B := by linarith
    unfold H
    positivity
  have hz : z ≠ 0 := div_ne_zero (mul_ne_zero hB.ne' (quartic_nonzero hB hhalf hY)) hD
  let w := (e * H * z)⁻¹
  have hw : e * H * z * w = 1 := mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero he hH) hz)
  have hr₁ : r₁ ^ 2 = B * (B - e) * (B + 3 * e) := quartic_first_square B x D hD rfl
  have hr₂ : r₂ ^ 2 = B * (B * z ^ 2 - e * H) * (B * z ^ 2 + 3 * e * H) :=
    quartic_second_square B x D Y hD hY
  have hH' : B * (B - B ^ 2) = H := by unfold H; ring
  exact ⟨fun _ => 0, e, z, r₁, r₂, w, by simp [polePoly, hH', hw, hr₁, hr₂]⟩

/-- At `x = 1/3`, the second quadratic factor is the square of the first. -/
theorem poleSoluble_of_isSquare_one_add_div_three {B : ℚ} (hB : 0 < B)
    (hhalf : B < 1 / 2) (hs : IsSquare (1 + B / 3)) : PoleSoluble B := by
  obtain ⟨t, ht⟩ := hs
  apply poleSoluble_of_quartic (x := 1 / 3) (Y := t * (1 + B / 3)) hB hhalf
  · rw [mul_pow, sq t, ← ht]
    unfold poleQuarticD poleQuarticF
    ring
  · linarith

/-- The same square root supplies points at both `x = 0` and `x = 1`. -/
theorem poleQuartic_endpoints {B t : ℚ} (ht : t ^ 2 = 1 + 3 * B) :
    t ^ 2 = poleQuarticD B 0 * poleQuarticF B 0 ∧
    (t * (1 - B)) ^ 2 = poleQuarticD B 1 * poleQuarticF B 1 := by
  unfold poleQuarticD poleQuarticF
  constructor
  · rw [ht]
    ring
  · rw [mul_pow, ht]
    ring

/-- At `x = 0` the excluded parameter equation is impossible. -/
theorem poleSoluble_of_isSquare_one_add_three_mul {B : ℚ} (hB : 0 < B)
    (hhalf : B < 1 / 2) (hs : IsSquare (1 + 3 * B)) : PoleSoluble B := by
  obtain ⟨t, ht⟩ := hs
  have h := poleQuartic_endpoints (B := B) (t := t) (by rw [sq, ← ht])
  exact poleSoluble_of_quartic hB hhalf h.1 (by norm_num)

end ZInQ
