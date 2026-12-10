import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.IotaCone

/-!
# Rank 10: the model coordinates `φ` of the rank-one Kummer `H¹`

On a one-dimensional `ℚ₂`-space `H` with a nonzero vector `v` (the rational Kummer class of the point),
and a rational degree-1 cycle `κ₀` of the block model that is not a boundary, the linear map
`φ x := c(x) • κ₀` (`c` the coordinate with `c v = 1`) takes cycle values, detects boundaries only at
`0`, and sends `v` to `κ₀`: exactly the inputs `hφc`, `hφi` of `iotaCone_cyc` / `iotaCone_inj` and
`hφx` of `hkappa_of_cone`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix Module

variable {X0 X1 X2 : Type} [Fintype X0] [Fintype X1]

/-- **The model coordinates of a rank-one Kummer `H¹`.** -/
theorem exists_phi {H : Type*} [AddCommGroup H] [Module ℚ_[2] H] [FiniteDimensional ℚ_[2] H]
    (h1 : finrank ℚ_[2] H = 1) (v : H) (hv : v ≠ 0)
    (xd0 : Matrix X1 X0 ℚ_[2]) (xd1 : Matrix X2 X1 ℚ_[2]) (κ₀ : X1 → ℚ_[2])
    (hc : xd1 *ᵥ κ₀ = 0) (hnb : ¬ ∃ u, κ₀ = xd0 *ᵥ u) :
    ∃ φ : H →ₗ[ℚ_[2]] (X1 → ℚ_[2]), (∀ x, xd1 *ᵥ φ x = 0) ∧
      (∀ x, (∃ u, φ x = xd0 *ᵥ u) → x = 0) ∧ φ v = κ₀ := by
  let b : Basis (Fin 1) ℚ_[2] H := Module.finBasisOfFinrankEq ℚ_[2] H h1
  have hrep : ∀ x : H, x = b.coord 0 x • b 0 := by
    intro x
    conv_lhs => rw [← b.sum_repr x]
    simp [Basis.coord_apply]
  have hv0 : b.coord 0 v ≠ 0 := by
    intro h0
    apply hv
    rw [hrep v, h0, zero_smul]
  let c : H →ₗ[ℚ_[2]] ℚ_[2] := (b.coord 0 v)⁻¹ • b.coord 0
  have hcv : c v = 1 := by
    simp only [c, LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hv0
  have hcinj : ∀ x, c x = 0 → x = 0 := by
    intro x hx
    simp only [c, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero] at hx
    rcases hx with h | h
    · exact absurd h hv0
    · rw [hrep x, h, zero_smul]
  refine ⟨LinearMap.smulRight c κ₀, fun x => ?_, fun x hx => ?_, ?_⟩
  · rw [LinearMap.smulRight_apply, Matrix.mulVec_smul, hc, smul_zero]
  · obtain ⟨u, hu⟩ := hx
    by_contra hne
    have hcx : c x ≠ 0 := fun h => hne (hcinj x h)
    apply hnb
    refine ⟨(c x)⁻¹ • u, ?_⟩
    rw [Matrix.mulVec_smul, ← hu, LinearMap.smulRight_apply, smul_smul, inv_mul_cancel₀ hcx,
      one_smul]
  · rw [LinearMap.smulRight_apply, hcv, one_smul]

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
