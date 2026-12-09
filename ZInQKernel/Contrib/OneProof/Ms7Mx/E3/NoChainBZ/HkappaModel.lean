import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaSlot
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.KappaZero

/-!
# Rank 10: the base-zero slot model from a cone package and stage data

**`slotModelOfCone`** (definition): on an inner-limit datum `L` of the address `0`, from
* a point `P` with Heegner data, a support `S` with full `2`-power torsion and division towers, a
  global division tower `hR` of `P`,
* the Kummer perfectness `hP` and the Kummer dimensions `h0 … h3`,
* an integral cone package `D` from the Kummer model onto the `U`-limit of the stage reductions of
  `L.c` with disk condition `hq`,
* the model Kummer cycle `κ` of `P` (`exists_kappa`), and
* stage data `stages : PackageStages45 L.c U P` whose limit Kummer coordinates satisfy
  `ulimVec U stages.jay = D.f₁ κ + (limit d⁰) b₀`,

the base-zero slot model `BaseZeroSlotModel C L` (fields `central`, `iota`, `hcyc`, `hiota`,
`hkappa` from `slotKummer_of_cone`, the zero case from `kappa_boundary_of_zero`).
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
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (BaseZeroSlotModel)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {D : RCData ℓ} {F : Family}
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite}

open scoped Classical

/-- **The slot's Kummer fields** (existence form). Kind: PROVED. -/
theorem exists_slot_kummer (L : CommonCoordinateLimitSTE C D F 0 U hU)
    {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers C.K))}
    {hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)}
    (hP : KummerPerfect S (curveOver ℓ C.K) hFull)
    (hdiv : GlobalDivisionTowers S (curveOver ℓ C.K)) {P : (curveOver ℓ C.K).toAffine.Point}
    {Rt : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower (curveOver ℓ C.K) P Rt) {Q : Type} [Fintype Q] [DecidableEq Q]
    (Dc : ConeHEquiv ℤ_[2] Q (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2
      (mlim U hU (fun s => ((L.c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((L.c s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((L.c s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))))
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
    (J : cD1 L.m0 L.m1 0 → ℤ_[2]) (b₀ : Fin L.m0 → ℤ_[2])
    (hJ : J = Dc.f1 *ᵥ κ +
      mlim U hU (fun s => ((L.c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)) *ᵥ
        b₀) :
    ZInQ.Contrib.OneProof.GenuineSelmerB.CentralKummerDims
        (fourMap Rings.rhoT (baseCx L.c hU L.f L.ps.length L.hs)) (kummerK0 ‹_› C.K S hFull) ∧
      ∃ iota : kummerH1Q ‹_› C.K S hFull →ₗ[ℚ_[2]] (cD1 L.m0 L.m1 0 → ℚ_[2]),
        (∀ x, (fourMap Rings.rhoT (baseCx L.c hU L.f L.ps.length L.hs)).d1 *ᵥ iota x = 0) ∧
        (∀ x, (∃ w, iota x = (fourMap Rings.rhoT (baseCx L.c hU L.f L.ps.length L.hs)).d0 *ᵥ w) →
          x = 0) ∧
        ∃ w, ZInQ.Contrib.OneProof.MsHeegnerStages.toQ J =
          iota (ratKummer ‹_› C.K S hFull hdiv P) +
            (fourMap Rings.rhoT (baseCx L.c hU L.f L.ps.length L.hs)).d0 *ᵥ w :=
  slotKummer_of_cone ‹_› hP hdiv hR L.c hU L.f L.ps.length L.hs Dc hq h0 h1 h2 h3 κ hκ b hb
    (fun h => kappa_boundary_of_zero hP hdiv hR h κ hκ b hb) J b₀ hJ

/-- **The base-zero slot model from a cone package and stage data.** Kind: definition. -/
def slotModelOfCone (L : CommonCoordinateLimitSTE C D F 0 U hU)
    {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers C.K))}
    {hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)}
    (hP : KummerPerfect S (curveOver ℓ C.K) hFull)
    (hdiv : GlobalDivisionTowers S (curveOver ℓ C.K)) {P : (curveOver ℓ C.K).toAffine.Point}
    (heegner : ZInQ.Manuscript.RC.Wiring.HeegnerDataSqrt
      (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) ‹_› (D.kfin : ℚ) C.K P)
    {Rt : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point}
    (hR : IsGlobalDivTower (curveOver ℓ C.K) P Rt) {Q : Type} [Fintype Q] [DecidableEq Q]
    (Dc : ConeHEquiv ℤ_[2] Q (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2
      (mlim U hU (fun s => ((L.c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((L.c s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((L.c s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))))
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
    (stages : PackageStages45 L.c U P) (b₀ : Fin L.m0 → ℤ_[2])
    (hJ : Limits.ulimVec U stages.jay = Dc.f1 *ᵥ κ +
      mlim U hU (fun s => ((L.c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)) *ᵥ
        b₀) :
    BaseZeroSlotModel C L :=
  have hK := exists_slot_kummer L hP hdiv hR Dc hq h0 h1 h2 h3 κ hκ b hb _ b₀ hJ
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
