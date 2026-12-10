import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.IotaCone
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.FamilyBridge

/-!
# Rank 10, Phase 1 (i): the limit Kummer coordinates from stagewise compatibility

`PackageStages45.jay : ℕ → cD1 m0 m1 0 → ℤ_[2]` enters `hkappa` through `ulimVec U jay`. If, for
`U`-many stages, the reduction of `jay s` is the stage cone map applied to the reduction of a fixed
integral `X`-cycle `κ` plus a stage `Y`-boundary, then `ulimVec U jay = f₁ κ + yd0 b` at the limit
(`ulimVec_eq_of_stages`) — the integral input `hJ` of `hkappa_of_cone`. This is the interface the
no-chain stages construction (`jay_s`) targets.

Uses the central-fibre `ULim`, `FamilyBridge`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix Filter
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)

/-- **Stagewise cone compatibility gives the limit relation.** -/
theorem ulimVec_eq_of_stages {X1 Y0 Y1 : Type} [Fintype X1] [Fintype Y0]
    (F : ∀ s, Matrix Y1 X1 (ZMod (2 ^ s))) (B : ∀ s, Matrix Y1 Y0 (ZMod (2 ^ s)))
    (κ : X1 → ℤ_[2]) (jay : ℕ → Y1 → ℤ_[2]) (b : ∀ s, Y0 → ZMod (2 ^ s))
    (hs : ∀ᶠ s in U, ∀ i, PadicInt.toZModPow s (jay s i) =
      (F s *ᵥ fun j => PadicInt.toZModPow s (κ j)) i + (B s *ᵥ b s) i) :
    ZInQ.Manuscript.RC.Limits.ulimVec U jay =
      mlim U hU F *ᵥ κ + mlim U hU B *ᵥ fun j => ulimZ U hU fun s => b s j := by
  funext i
  have hL : ZInQ.Manuscript.RC.Limits.ulimVec U jay i =
      ZInQ.Manuscript.RC.Limits.ulim U (fun s => jay s i) := rfl
  rw [hL, ulim_eq_ulimZ U hU]
  rw [ulimZ_congr U hU (hs.mono fun s h => h i)]
  have hfun : (fun s => (F s *ᵥ fun j => PadicInt.toZModPow s (κ j)) i + (B s *ᵥ b s) i) =
      (∑ j, ((fun s => F s i j) * (fun s => PadicInt.toZModPow s (κ j)) : SR) +
        ∑ j, ((fun s => B s i j) * (fun s => b s j) : SR)) := by
    funext s
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [hfun, map_add, map_sum, map_sum]
  simp only [map_mul, ulimZ_toZModPow, Pi.add_apply, Matrix.mulVec, dotProduct, mlim]

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
