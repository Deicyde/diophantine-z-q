import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.AsmChain
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.RetainedChainStages

/-! The C3-tied chain core with its retained stage comparisons. -/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (RModel)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainPrints)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.Ms4Address (pinnedSupport)
open ZInQ.Manuscript.RC.CoefModules (ActualConj)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The C3-tied chain pin and the tied chain core at a chain slot, one model and one class**
(tex 3705–3722, 3837–3872, 3843–3848, 4142–4194): at the slot inputs `J` and the tree's address
core `A := SV2Chain.coreOf J …`, a2's `SV2Chain.exists_chainCoreT_C3_withStages` with every upstream piece
discharged (as `exists_chainPinC3`; `hκS` by `Asm.kappaSAt_ofPres`) and the class `chainZ A L`:
a chain pin with `C3Tie (tauSelS …) (chainZ A L)` and a tied core whose stage classes at `T = ∅`
are `chainZ A L`. Kind: PROVED from the counted inputs and the tree's address data. -/
theorem exists_chainCoreC3_withStages {h28 : _} (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators)
    (J : ZInQ.Contrib.OneProof.Ms4Address.PresentationInputs (C := C) (D := D) (x := x) G)
    (M : ZInQ.Contrib.OneProof.Ms4Address.ModelData J famU)
    (cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ)) {emb : _} {κ : _} {print : _}
    (hcf : CompanionFact D) (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
    (gap : ZInQ.Contrib.OneProof.Ms4Address.ChainGap J h28 hI M cp emb κ print hcf hrk)
    (e : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ Fin (M.r 3) ⊕ Unit)
    (L : ∀ s, StageRing s)
    [∀ s, Fintype (Places C.K ((chainTextInputsOf J).textPres.S₀ s))]
    (pr : NoChainPrints) (hsplit : MovingPrimesSplit G.toFamily) (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MilneLocalDualityPrintLevelwiseSign)
    (cE : ℕ) (hTB : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (G.r s)) :
    ∃ Pc : ChainStartFT (chainTextInputsOf J),
      Pc.C3Tie (tauSelS (chainTextInputsOf J).textPres (chainTextInputsOf J).noPads)
        (SV2Chain.chainZ (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e) L) ∧
      ∃ T : ChainCoreT (chainTextInputsOf J) Pc,
        ∃ hG' : T.Gs = (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).Gs,
        Pc.pin.mX = ((SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).pre.m0,
          (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).pre.m1,
          (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).pre.m2) ∧
        HEq Pc.pin.X (limCx famU famU_le (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).Gs
          (SV2Chain.chainRX (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e))) ∧
        (∀ s (h : s ∈ (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).Gs),
          (T.cd s (hG' ▸ h)).st0.z =
            SV2Chain.chainZ (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e) L s) ∧
        (∀ s (h : s ∈ (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).Gs),
          HEq (T.cd s (hG' ▸ h))
            (scaleCD (L s) (addrCD (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e) s h))) ∧
        T.bw = (fun s i => L s • (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).pre.bw s i) ∧
        T.r = (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).r ∧
        HEq T.RM (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).RM ∧
        HEq T.σB (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).σB :=
  SV2Chain.exists_chainCoreT_C3_withStages J M cp emb κ print hcf hrk gap e L hPT hGD hML
    (tauSelS (chainTextInputsOf J).textPres (chainTextInputsOf J).noPads)
    (cSS_closed (chainTextInputsOf J).textPres (chainTextInputsOf J).noPads
      (SV2Chain.chainZ (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e) L)
      (SV2Chain.chainZ_closed (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e) L))
    (OP.datS (Asm.datInputsOfChain (chainTextInputsOf J) hI (Asm.kappaSAt_ofPres J))
      (Asm.textPres_S₀_eq (chainTextInputsOf J)))
    (4 * ((placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)).ncard + 2) + 1)
    (OP.sum_eAtS_datS_lt (Asm.datInputsOfChain (chainTextInputsOf J) hI (Asm.kappaSAt_ofPres J))
      (Asm.textPres_S₀_eq (chainTextInputsOf J)) _
      (fun s' => Asm.textPres_card_le (chainTextInputsOf J)
        (Asm.textPres_S₁_finite (chainTextInputsOf J)) (s' + 1)))
    (exists_models_DTS_text (chainTextInputsOf J) pr hcf hsplit famU famU_le)
    ((placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)).ncard + 2)
    (fun s' => Asm.textPres_card_le (chainTextInputsOf J)
      (Asm.textPres_S₁_finite (chainTextInputsOf J)) (s' + 1))
    (fun s' v h => OP.datUS (Asm.datInputsOfChain (chainTextInputsOf J) hI
      (Asm.kappaSAt_ofPres J)) (Asm.textPres_S₀_eq (chainTextInputsOf J)) s' v h)
    (Asm.datTSB (chainTextInputsOf J) hI (Asm.kappaSAt_ofPres J) hsplit cE hTB).1
    (Asm.datTSB (chainTextInputsOf J) hI (Asm.kappaSAt_ofPres J) hsplit cE hTB).2

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
