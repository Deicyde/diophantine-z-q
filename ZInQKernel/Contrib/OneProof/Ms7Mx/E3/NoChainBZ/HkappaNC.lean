import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaStages
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaTie
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaModel

/-!
# Rank 10: the no-chain cone package and Kummer relation on the post-S8 core

On the post-S8 no-chain core `P.toCoreVOf (zL … L) (zL_closed …) N` (stage matrices: the pin's
models), with the stage data `pinStagesOf … (bpStageData (pinStageData …) hR)` (Kummer cycles
through `b′`, lifted coordinates `jayRaw`):

* **`exists_ncCone`** (PROVED): an integral cone package `Dc` from the Kummer model onto the
  `U`-limit of the stage reductions of the core's matrices, with disk condition, and
  `ulimVec famU stages.jay = Dc.f₁ κ + (limit d⁰) b₀` for the model Kummer cycle `κ` of the tower.
  Route: `noChainD` over the lifted pin states (`noChainD_hJ`, `noChainD_hq'`), transported to the
  pin's models along `mlim_pin_d0/d1/d2` (`ConeHEquiv.congrY`), and `bpStages_jay`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open NumberField IsDedekindDomain CategoryTheory Filter Matrix
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.CoefModules (FullTorsion ActualConj KS)
open ZInQ.Manuscript.RC.CalPoint
open ZInQ.Manuscript.RC.Limits (ulimVec)
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Local
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 ZInQ.Contrib.OneProof.Ms3StageInverseD2
open ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.CloudB3E2.NormCochain (FullAnchor)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zL zL_closed anchorU datumU StartPin0F pinModelOf
  NoChainCoreF)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs noChainPresOf noChainE2InputsOf)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (ConeHEquiv lin mlim)
open ZInQ.Contrib.OneProof.R10Stages (pinLift pinStageData pinStagesOf)
open ZInQ.Contrib.OneProof.Ms3StageMaps (kummerModel kummerModelHom KummerPerfect)

attribute [local instance] ZInQ.Manuscript.RC.LambdaCoef.levTop
  ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev

open scoped Classical
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {I : NoChainInputs (D := D) (x := (0 : Addr F.b)) G} (P : StartPin0F I)
  (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
  (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
  (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (Lz : ℤ)

/-- **The no-chain cone package and the Kummer relation on the post-S8 core.** Kind: PROVED. -/
theorem exists_ncCone (hh : F.h 0 = 1) (hL : Lz ≠ 0) (Nc : NoChainCoreF (ℓ := ℓ) C F 0)
    (hadm : ∀ t, (datumU (noChainE2InputsOf I cd hcomp hrk 0)).Admissible 1
      (noChainE2InputsOf I cd hcomp hrk t).d)
    (hspl : ∀ t, jacobiSym (datumU (noChainE2InputsOf I cd hcomp hrk 0)).DK
      (noChainE2InputsOf I cd hcomp hrk t).d = 1)
    (hS : ∀ s, placesTwoN C.K ℓ ⊆ (noChainPresOf I).S₀ s)
    [∀ s, Fintype (Places C.K ((noChainPresOf I).S₀ s))]
    {hFull : ∀ n : ℕ, FullTorsion C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (2 ^ n)}
    (hP : KummerPerfect (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull)
    [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K (placesTwoN C.K ℓ)
      ((Ecurve ℓ).baseChange C.K)]
    (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K)
    (hSfin : (placesTwoN C.K ℓ).Finite)
    (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ placesTwoN C.K ℓ)
    (hS' : ∀ s, ((noChainPresOf I).S₀ s).Finite)
    (w wb : ∀ s, Places C.K ((noChainPresOf I).S₀ s)) (hw : ∀ s, (w s).1 ∉ placesTwoN C.K ℓ)
    (hwb : ∀ s, (wb s).1 ∉ placesTwoN C.K ℓ)
    (hpair : ∀ s (q : NewPlaces C.K (placesTwoN C.K ℓ) ((noChainPresOf I).S₀ s)),
      q.1 = (w s).1 ∨ q.1 = (wb s).1)
    (hne : ∀ s, (w s).1 ≠ (wb s).1) (h28 : Limits.MilneADT_I_2_8)
    (hI : Local.IwasawaGenerators)
    (Cc : ActualConj C.K (placesTwoN C.K ℓ)) (r : ℕ → ℕ) (hr : ∀ s, (r s).Prime)
    (hr2 : ∀ s, r s ≠ 2) (hfix : ∀ s, FrobQFixes C (r s))
    (hpl : ∀ s, SplitPair Cc.κ (r s) (w s).1 (wb s).1)
    (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace (Ecurve ℓ))
    (hgood : ∀ s, ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) (r s)) {cE : ℕ}
    (hb : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (r s))
    {Rt : ℕ → (((Ecurve ℓ).baseChange C.K).baseChange (KS C.K (placesTwoN C.K ℓ))).toAffine.Point}
    (hR : IsGlobalDivTower ((Ecurve ℓ).baseChange C.K)
      (anchorBasePoint (anchorU (noChainE2InputsOf I cd hcomp hrk 0))) Rt)
    (κ : Fin (kummerModel hP).m0 ⊕ Unit ⊕ Fin (kummerModel hP).m1 → ℤ_[2])
    (bK : (CK (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull).X 0)
    (hbK : ((CK (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull).d 0 1).hom bK =
        ((GHom.toCC (kummerModelHom hP)).f 1).hom κ - kx hR) :
    ∃ Dc : ConeHEquiv ℤ_[2] (Fin 2 ⊕ Fin 2) (kummerModel hP).d0 (kummerModel hP).d1
        (kummerModel hP).d2
        (mlim famU famU_le (fun s => ((pinModelOf I P.pin (zL I cd hcomp hrk Lz) s).d0.map
          PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
        (mlim famU famU_le (fun s => ((pinModelOf I P.pin (zL I cd hcomp hrk Lz) s).d1.map
          PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
        (mlim famU famU_le (fun s => ((pinModelOf I P.pin (zL I cd hcomp hrk Lz) s).d2.map
          PowerSeries.constantCoeff).map (PadicInt.toZModPow s))),
      LinearMap.ker (lin Dc.qd) = ⊥ ∧
      ∃ b₀, ulimVec famU (pinStagesOf P cd hcomp hrk Lz hh hL Nc
          (bpStageData (noChainPresOf I) hFull hR (pinStageData P cd hcomp hrk Lz hh hadm hspl)
            hS)).jay =
        Dc.f1 *ᵥ κ +
          mlim famU famU_le (fun s => ((pinModelOf I P.pin (zL I cd hcomp hrk Lz) s).d0.map
            PowerSeries.constantCoeff).map (PadicInt.toZModPow s)) *ᵥ b₀ := by
  set B₀ := pinStageData P cd hcomp hrk Lz hh hadm hspl
  have hG : B₀.Gs ∈ famU := B₀.hG
  obtain ⟨v, hv⟩ := noChainD_hJ (noChainPresOf I) hFull hP B₀.hpos B₀.st hS h788 hcm hSfin
    habove hS' w wb hw hwb hpair hne h28 hI Cc r hr hr2 hfix hpl hR famU famU_le
    (pinLift P (zL I cd hcomp hrk Lz) (zL_closed I cd hcomp hrk Lz)) hG B₀.hc κ bK hbK
  refine ⟨ConeHEquiv.congrY
    (mlim_pin_d0 P (zL I cd hcomp hrk Lz) (zL_closed I cd hcomp hrk Lz)).symm
    (mlim_pin_d1 P (zL I cd hcomp hrk Lz) (zL_closed I cd hcomp hrk Lz)).symm
    (mlim_pin_d2 P (zL I cd hcomp hrk Lz) (zL_closed I cd hcomp hrk Lz)).symm
    (noChainD famU famU_le _ (pinLift P (zL I cd hcomp hrk Lz) (zL_closed I cd hcomp hrk Lz)) hG
      B₀.st B₀.hc (stagePkg (noChainPresOf I) hP B₀.hpos B₀.st hS h788 hcm hSfin habove hS' w wb
        hw hwb hpair hne h28 hI Cc r hr hr2 hfix hpl)), ?_, v, ?_⟩
  · rw [ConeHEquiv.congrY_qd]
    exact noChainD_hq' (noChainPresOf I) hFull hP B₀.hpos B₀.st hS h788 hcm hSfin habove hS' w
      wb hw hwb hpair hne h28 hI Cc r hr hr2 hfix hpl famU famU_le _ hG B₀.hc hT hgood hb
  · rw [ConeHEquiv.congrY_f1, mlim_pin_d0 P (zL I cd hcomp hrk Lz) (zL_closed I cd hcomp hrk Lz)]
    have hj : (pinStagesOf P cd hcomp hrk Lz hh hL Nc
        (bpStageData (noChainPresOf I) hFull hR B₀ hS)).jay =
        jayRaw (noChainPresOf I) hFull B₀.hpos B₀.st hS hR :=
      bpStages_jay (noChainPresOf I) hFull hR B₀ hS hh hL
    rw [hj]
    exact hv

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
