import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaModel
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroV

/-!
# Rank 10: the base-zero view model from a cone package and stage data

**`viewModelOfCone`** (definition): the twin of `slotModelOfCone` on a no-chain view `V` of the
address `0` (stage matrices `V.model`, central fibre `baseCx V.model hU V.f 0 V.hs`): from a point
with Heegner data, a support with full `2`-power torsion and division towers, a tower `hR`, the
Kummer perfectness and dimensions, an integral cone package onto the `U`-limit of the stage
reductions of `V.model` with disk condition, the model Kummer cycle `κ`, and stage data on
`V.model` with `ulimVec U stages.jay = D.f₁ κ + (limit d⁰) b₀`, the model `BaseZeroViewModel C V`.
Curve: hard-wired (the target structure fixes it).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix Module Filter
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.CalPoint
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Contrib.OneProof.GenuineSelmerB (kummerK0 kummerH1Q ratKummer fourMap baseCx)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion KS)
open ZInQ.Contrib.OneProof.Ms3StageMaps (kummerModel kummerModelHom KummerPerfect)
open ZInQ.Contrib.OneProof.MsHeegnerStages (PackageStages45)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (View BaseZeroViewModel)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {D : RCData ℓ} {F : Family}
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite}

open scoped Classical

/-- **The base-zero view model from a cone package and stage data.** Kind: definition. -/
def viewModelOfCone (V : View C D F 0 U hU)
    {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers C.K))}
    {hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)}
    (hP : KummerPerfect S (curveOver ℓ C.K) hFull)
    (hdiv : GlobalDivisionTowers S (curveOver ℓ C.K)) {P : (curveOver ℓ C.K).toAffine.Point}
    (heegner : ZInQ.Manuscript.RC.Wiring.HeegnerDataSqrt
      (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ‹_› (D.kfin : ℚ) C.K P)
    {Rt : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower (curveOver ℓ C.K) P Rt) {Q : Type} [Fintype Q] [DecidableEq Q]
    (Dc : ConeHEquiv ℤ_[2] Q (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2
      (mlim U hU (fun s => ((V.model s).d0.map PowerSeries.constantCoeff).map
        (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((V.model s).d1.map PowerSeries.constantCoeff).map
        (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((V.model s).d2.map PowerSeries.constantCoeff).map
        (PadicInt.toZModPow s))))
    (hq : LinearMap.ker (lin Dc.qd) = ⊥)
    (h0 : finrank ℚ_[2] ((kummerK0 ‹_› C.K S hFull).homology 0) = 0)
    (h1 : finrank ℚ_[2] ((kummerK0 ‹_› C.K S hFull).homology 1) = 1)
    (h2 : finrank ℚ_[2] ((kummerK0 ‹_› C.K S hFull).homology 2) = 1)
    (h3 : finrank ℚ_[2] ((kummerK0 ‹_› C.K S hFull).homology 3) = 0)
    (κ : Fin (kummerModel hP).m0 ⊕ Unit ⊕ Fin (kummerModel hP).m1 → ℤ_[2])
    (hκ : (kummerModel hP).d1 *ᵥ κ = 0)
    (b : (CK S (curveOver ℓ C.K) hFull).X 0)
    (hb : ((CK S (curveOver ℓ C.K) hFull).d 0 1).hom b =
        ((GHom.toCC (kummerModelHom hP)).f 1).hom κ - kx hR)
    (stages : PackageStages45 V.model U P) (b₀ : Fin V.m0 → ℤ_[2])
    (hJ : Limits.ulimVec U stages.jay = Dc.f1 *ᵥ κ +
      mlim U hU (fun s => ((V.model s).d0.map PowerSeries.constantCoeff).map
        (PadicInt.toZModPow s)) *ᵥ b₀) :
    BaseZeroViewModel C V :=
  have hK := slotKummer_of_cone ‹_› hP hdiv hR V.model hU V.f 0 V.hs Dc hq h0 h1 h2 h3 κ hκ b hb
    (fun h => kappa_boundary_of_zero hP hdiv hR h κ hκ b hb) _ b₀ hJ
  { P := P
    heegner := heegner
    S := S
    hFull := hFull
    hdiv := hdiv
    central := hK.1
    iota := Classical.choose hK.2
    hcyc := (Classical.choose_spec hK.2).1
    hiota := (Classical.choose_spec hK.2).2.1
    stages := stages
    hkappa := (Classical.choose_spec hK.2).2.2 }

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
