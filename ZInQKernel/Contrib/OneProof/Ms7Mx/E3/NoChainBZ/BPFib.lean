import ZInQKernel.Contrib.OneProof.Ms3StageInverse.FibreLev
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Pres

/-!
# Rank 10, no-chain `b′`: the stage character on the fibre `t = 0`

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5335): at `h = 1` the quadratic character is
trivial and the stage character `χ_h · (1 + t)^ξ` becomes `1` on the fibre `t = 0`. Stated over the
raw arguments of `alphaStage`, then at a no-chain presentation of the address `0`.

* `quadChar_eq_one_of_one`, `alphaStage_val_of_one`, `fib0_alphaStage_of_one` (generic);
* **`fib0_alphaF0`**: `fib0 s (stageEquiv.symm (N.alphaF s s g)) = 1` for `N : NoChainPres … 0 Ψ`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef tA unitPowHom_apply)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0)

section Generic

variable {K : Type} [Field K] [NumberField K] {S₀ : Set (HeightOneSpectrum (𝓞 K))}

/-- At `h = 1` the quadratic character is trivial: `√h = ±1` is fixed. PROVED. -/
theorem quadChar_eq_one_of_one (sh : KS K S₀) {h : K} (hs : sh ^ 2 = algebraMap K (KS K S₀) h)
    (hs0 : sh ≠ 0) (hh : h = 1) (g : GKS K S₀) : quadChar sh hs hs0 g = 1 := by
  have h1 : sh ^ 2 = 1 := by rw [hs, hh, map_one]
  have hfix : galS K S₀ g sh = sh := by
    have h2 : (sh - 1) * (sh + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with e | e
    · rw [sub_eq_zero.1 e, map_one]
    · rw [eq_neg_of_add_eq_zero_left e, map_neg, map_one]
  have hspec := quadChar_spec sh hs hs0 g
  rw [hfix] at hspec
  rcases Int.units_eq_one_or (quadChar sh hs hs0 g) with hq | hq
  · exact hq
  · exfalso
    rw [hq, Units.val_neg, Units.val_one, neg_one_zsmul] at hspec
    have h2 : (2 : KS K S₀) * sh = 0 := by linear_combination hspec
    exact hs0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- At `h = 1` and `ψ = (1 + t)^{(·)}`, the stage character is `(1 + t)^ξ`. PROVED. -/
theorem alphaStage_val_of_one (s : ℕ) (sh : KS K S₀) {h : K}
    (hs : sh ^ 2 = algebraMap K (KS K S₀) h) (hs0 : sh ≠ 0) (hh : h = 1)
    (ξ : GKS K S₀ →* Multiplicative (ZMod (2 ^ (2 * s))))
    (ψf : Multiplicative (ZMod (2 ^ (2 * s))) →* (Acoef s)ˣ) (hψ : ψf = expU s) (g : GKS K S₀) :
    ((alphaStage s sh hs hs0 ξ ψf g : (Acoef s)ˣ) : Acoef s) =
      (1 + tA s) ^ (Multiplicative.toAdd (ξ g)).val := by
  change ((charMul ((intUnitsTo (Acoef s)).comp (quadChar sh hs hs0)) (ψf.comp ξ) g :
    (Acoef s)ˣ) : Acoef s) = _
  rw [charMul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    quadChar_eq_one_of_one sh hs hs0 hh g, map_one, one_mul, hψ, unitPowHom_apply,
    Units.val_pow_eq_pow_val]
  rfl

/-- **On the fibre `t = 0` the stage character is `1`** (at `h = 1`). PROVED. -/
theorem fib0_alphaStage_of_one (s : ℕ) (sh : KS K S₀) {h : K}
    (hs : sh ^ 2 = algebraMap K (KS K S₀) h) (hs0 : sh ≠ 0) (hh : h = 1)
    (ξ : GKS K S₀ →* Multiplicative (ZMod (2 ^ (2 * s))))
    (ψf : Multiplicative (ZMod (2 ^ (2 * s))) →* (Acoef s)ˣ) (hψ : ψf = expU s) (g : GKS K S₀) :
    fib0 s ((ZInQ.Manuscript.RC.Limits.stageEquiv s).symm
      ((alphaStage s sh hs hs0 ξ ψf g : (Acoef s)ˣ) : Acoef s)) = 1 := by
  have h' : ((alphaStage s sh hs hs0 ξ ψf g : (Acoef s)ˣ) : Acoef s) =
      1 + tA s * ∑ i ∈ Finset.range (Multiplicative.toAdd (ξ g)).val, (1 + tA s) ^ i := by
    rw [alphaStage_val_of_one s sh hs hs0 hh ξ ψf hψ g]
    have hg := geom_sum_mul (1 + tA s) (Multiplicative.toAdd (ξ g)).val
    rw [add_sub_cancel_left] at hg
    linear_combination (-1 : Acoef s) * hg
  have ht : (ZInQ.Manuscript.RC.Limits.stageEquiv s).symm (tA s) = stageMk s PowerSeries.X := by
    rw [← ZInQ.Contrib.OneProof.Ms7Mx.E4.stageEquiv_t s, RingEquiv.symm_apply_apply]
  rw [h', map_add, map_one, map_mul, ht, map_add, map_one, map_mul,
    ZInQ.Contrib.OneProof.Ms7Mx.E4.fib0_t, zero_mul, add_zero]

end Generic

section NoChain

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : ZInQ.Contrib.OneProof.Ms7E9.NoChainPres C D F 0 Ψ)

/-- **The no-chain stage character is `1` on the fibre `t = 0`** (address `0`, so `h_0 = 1`).
PROVED. -/
theorem fib0_alphaF0 (s : ℕ) (g : GKS C.K (N.S₀ s)) :
    fib0 s ((ZInQ.Manuscript.RC.Limits.stageEquiv s).symm
      ((N.alphaF s s g : (Acoef s)ˣ) : Acoef s)) = 1 :=
  fib0_alphaStage_of_one s (N.sh s) (N.hs s) (N.hs0 s)
    (by rw [ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero F]; push_cast; rfl) (N.ξ s) (N.ψf s s)
    (N.hψf s) g

end NoChain

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP
