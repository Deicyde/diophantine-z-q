import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.PhiModel

/-!
# Rank 10: the branch-generic `iota` / `hkappa` core

For a cone package `D` between a rank-one-`H¹` block model `X` and a target model `Y` (with `hq`),
a model Kummer cycle `κ` of `X` that is not a rational boundary, and a target cycle `J` congruent to
`D.f₁ κ` modulo target boundaries, there is a rational embedding `ι := iotaCone D φ` of the
one-dimensional Kummer `H¹` (`v ≠ 0`) into the target with cycle values and injective modulo target
boundaries, such that `J` is `ι v` modulo target boundaries. This is the `iota` / `hcyc` / `hiota` /
`hkappa` content of the base-zero slot model, independent of the branch (no-chain or chain) that
supplies `D`, `κ` and `J`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix Module
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

variable {Q X0 X1 X2 X3 Y0 Y1 Y2 Y3 : Type}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {xd0 : Matrix X1 X0 ℤ_[2]} {xd1 : Matrix X2 X1 ℤ_[2]} {xd2 : Matrix X3 X2 ℤ_[2]}
  {yd0 : Matrix Y1 Y0 ℤ_[2]} {yd1 : Matrix Y2 Y1 ℤ_[2]} {yd2 : Matrix Y3 Y2 ℤ_[2]}

/-- **The branch-generic `iota` / `hkappa` core.** -/
theorem exists_iota_hkappa (D : ConeHEquiv ℤ_[2] Q xd0 xd1 xd2 yd0 yd1 yd2)
    (hq : LinearMap.ker (lin D.qd) = ⊥)
    {H : Type*} [AddCommGroup H] [Module ℚ_[2] H] [FiniteDimensional ℚ_[2] H]
    (h1 : finrank ℚ_[2] H = 1) (v : H) (hv : v ≠ 0)
    (κ : X1 → ℤ_[2]) (hκ : xd1 *ᵥ κ = 0) (hnb : ¬ ∃ u, vq κ = mq xd0 *ᵥ u)
    (J : Y1 → ℤ_[2]) (b : Y0 → ℤ_[2]) (hJ : J = D.f1 *ᵥ κ + yd0 *ᵥ b)
    (Cd0 : Matrix Y1 Y0 ℚ_[2]) (hC0 : Cd0 = mq yd0)
    (Cd1 : Matrix Y2 Y1 ℚ_[2]) (hC1 : Cd1 = mq yd1) :
    ∃ φ : H →ₗ[ℚ_[2]] (X1 → ℚ_[2]),
      (∀ x, Cd1 *ᵥ iotaCone D φ x = 0) ∧
      (∀ x, (∃ w, iotaCone D φ x = Cd0 *ᵥ w) → x = 0) ∧
      ∃ w, vq J = iotaCone D φ v + Cd0 *ᵥ w := by
  have hcq : mq xd1 *ᵥ vq κ = 0 := by
    rw [mq_mulVec, hκ]
    funext i
    simp [vq]
  obtain ⟨φ, hφc, hφi, hφv⟩ := exists_phi h1 v hv (mq xd0) (mq xd1) (vq κ) hcq hnb
  refine ⟨φ, fun x => iotaCone_cyc D φ hφc Cd1 hC1 x,
    fun x hx => iotaCone_inj D hq φ hφc hφi Cd0 hC0 x hx, ?_⟩
  refine hkappa_of_cone D φ v κ 0 ?_ J b hJ Cd0 hC0
  rw [hφv, Matrix.mulVec_zero, add_zero]

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
