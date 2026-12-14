import Mathlib

namespace ZInQ.BhargavaBurungale

noncomputable section

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- In a quadratic field with basis `1,s`, the fixed elements have zero
`s`-coordinate and the anti-invariant elements have zero constant coordinate. -/
theorem quadratic_invariant_coordinates (σ : F ≃ₐ[ℚ] F) (s : F) (hs : s ≠ 0)
    (hσ : σ s = -s) (hspan : ∀ w : F, ∃ a b : ℚ,
      w = algebraMap ℚ F a + algebraMap ℚ F b * s) (x y : F)
    (hx : σ x = x) (hy : σ y = -y) :
    ∃ a b : ℚ, x = algebraMap ℚ F a ∧ y = algebraMap ℚ F b * s := by
  let r := algebraMap ℚ F
  obtain ⟨a, a', ha⟩ := hspan x
  obtain ⟨b', b, hb⟩ := hspan y
  change x = r a + r a' * s at ha
  change y = r b' + r b * s at hb
  have hxa : r a + r a' * (-s) = r a + r a' * s := by
    calc
      _ = σ (r a + r a' * s) := by
        rw [map_add, map_mul, hσ, σ.commutes, σ.commutes]
      _ = _ := by rw [← ha, hx, ha]
  have hyb : r b' + r b * (-s) = -(r b' + r b * s) := by
    calc
      _ = σ (r b' + r b * s) := by
        rw [map_add, map_mul, hσ, σ.commutes, σ.commutes]
      _ = _ := by rw [← hb, hy, hb]
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h' : algebraMap ℚ F (2 : ℚ) = algebraMap ℚ F 0 := by
      simpa only [map_ofNat, map_zero] using h
    exact (by norm_num : (2 : ℚ) ≠ 0) ((algebraMap ℚ F).injective h')
  have ha0 : r a' = 0 := by
    have h : (2 : F) * r a' * s = 0 := by linear_combination -hxa
    exact ((mul_eq_zero.mp h).resolve_right hs |> mul_eq_zero.mp).resolve_left h2
  have hb0 : r b' = 0 := by
    have h : (2 : F) * r b' = 0 := by linear_combination hyb
    exact (mul_eq_zero.mp h).resolve_left h2
  refine ⟨a, b, ?_, ?_⟩
  · rw [ha, ha0, zero_mul, add_zero]
  · rw [hb, hb0, zero_add]

/-- The affine twist formula for the anti-invariant point on `y²=x³-x`.
The map on coordinates is explicit, including the nonzero-ordinate conclusion. -/
theorem congruent_twist_of_antiInvariant_coordinates (D : ℚ) (hD : D ≠ 0)
    (s : F) (hs : s ^ 2 = -(algebraMap ℚ F D)) (u b : ℚ)
    (h : (algebraMap ℚ F b * s) ^ 2 = (algebraMap ℚ F u) ^ 3 - algebraMap ℚ F u)
    (hy : algebraMap ℚ F b * s ≠ 0) :
    (D ^ 2 * b) ^ 2 = (-D * u) ^ 3 - D ^ 2 * (-D * u) ∧ D ^ 2 * b ≠ 0 := by
  rw [mul_pow, hs] at h
  have hr : algebraMap ℚ F (b ^ 2 * (-D)) = algebraMap ℚ F (u ^ 3 - u) := by
    simpa only [map_mul, map_pow, map_neg, map_sub] using h
  have hq := (algebraMap ℚ F).injective hr
  have hb : b ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul] at hy
    exact hy rfl
  refine ⟨?_, mul_ne_zero (pow_ne_zero _ hD) hb⟩
  linear_combination (-D ^ 3) * hq

/-- The anti-invariant affine point supplies a rational affine point on the
congruent-number twist. The construction does not assume any point-existence theorem. -/
theorem exists_congruent_twist_of_antiInvariant (D : ℚ) (hD : D ≠ 0)
    (σ : F ≃ₐ[ℚ] F) (s : F) (hs : s ^ 2 = -(algebraMap ℚ F D))
    (hσ : σ s = -s) (hspan : ∀ w : F, ∃ a b : ℚ,
      w = algebraMap ℚ F a + algebraMap ℚ F b * s)
    (x y : F) (hx : σ x = x) (hy : σ y = -y)
    (hEq : y ^ 2 = x ^ 3 - x) (hy0 : y ≠ 0) :
    ∃ X Y : ℚ, Y ^ 2 = X ^ 3 - D ^ 2 * X ∧ Y ≠ 0 := by
  have hs0 : s ≠ 0 := by
    intro hz
    have hd : algebraMap ℚ F D ≠ 0 := (map_ne_zero (algebraMap ℚ F)).mpr hD
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_eq_neg] at hs
    exact hd hs
  obtain ⟨u, b, rfl, rfl⟩ := quadratic_invariant_coordinates σ s hs0 hσ hspan x y hx hy
  exact ⟨-D * u, D ^ 2 * b, congruent_twist_of_antiInvariant_coordinates D hD s hs u b hEq hy0⟩

end

end ZInQ.BhargavaBurungale
