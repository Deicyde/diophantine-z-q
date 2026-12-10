import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.ChainBaseZeroAtAddrS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.NoChainBaseZeroS8

/-!
# The S8 base-zero leaf with the retained stage comparisons

Manuscript Lemma `ex:arith-base-zero` (tex 4330–4376). Apply the chain construction with its
conductor-one orbit, and the no-chain construction with the unchanged no-chain core.
The citation inputs are Gross's orbit theorem and Nekovář, Proposition 7.8.8(ii).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.SelmerComplex (NekovarProp788ii)
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Mx.S8 (BaseZeroLeafS8 BaseZeroLeafE9MxPS8 w6hPkgS8)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
  {bcdt : Ms7Mx.BCNB.OddModular} {hM : Ms7Mx.BCNB.ModularNewformOdd}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex} {h23 : MilneADT_I_2_3_trivial}
  {hlcd : MilneLocalDimensionTwo} {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- The base-zero leaf at the companion package whose chain cores carry their stage comparisons. -/
theorem rep_at_w6hPkgS8_withStages (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.EMN.CoreInputsMS77GNNBS8 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail) (hML : Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim =
      (coordBase6NBS8 (Ms7Mx.EMN.coreMS77NNBS8_withStages iwasawa K hPT hML Lf) ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde =
      (coordBase6NBS8 (Ms7Mx.EMN.coreMS77NNBS8_withStages iwasawa K hPT hML Lf) ℓ h).uTilde)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (hP)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit) (hS2N)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction)
    (hLf : ∀ Co Ce F, ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F →
      Lf ℓ h F 0 ≠ 0)
    (B : CalibrationBookProps) (h788 : NekovarProp788ii (quadField (sqrtQbar (kSel ℓ h))))
    (hG : letI := pkg2_elliptic hadm.1
      let cd := Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf
      Ms2Heegner.GrossHeegnerOrbitOrientation (quadField (sqrtQbar (kSel ℓ h))) (Ecurve ℓ) cd.cp cd.emb cd.κ)
    (hls : Ms7E1.LevelSupport3) (hDT : letI := pkg2_elliptic hadm.1; Ms7Mx.MQ.DivTowersAll ℓ) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    let cd := Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf
    let core := Ms7Mx.EMN.coreMS77NNBS8_withStages iwasawa K hPT hML Lf
    let addr := w6hAddrData_ofCore6RNBS8 core hDp hDt hadm hcf hP
      (fun _ _ F _ hFa hc x _ => coreUnitAtNBS8_of_core core ℓ h hadm hcf F hFa hc x)
      hodd hS2N companion hES (cd.cp, cd.emb, cd.κ)
    let hcomp := companionFactSeven_of_companionLeaf companion hodd
    BaseZeroLeafE9MxPS8 (w6hPkgS8 hcomp hS2N serre cmj hadm (frobTrace3 hES ℓ) milne iwasawa
      (postSupport3 D kSel ℓ h δ) addr) hcomp hls hadm hDT := by
  intros
  refine Ms7Mx.S8.Item4.leafE9MxP_of_leafS8 ?_ _ hls hadm hDT
  intro hSel _ Co Ce F hF
  by_cases hU : (unusedAt F 0).Nonempty
  · exact baseZeroModelAtS8_withStages_chain iwasawa K hPT hML Lf hDp hDt hadm hcf hP
      (fun _ _ F' _ hFa hc x _ => coreUnitAtNBS8_of_core _ ℓ h hadm hcf F' hFa hc x)
      hodd hS2N companion hES Co Ce F hF hU (hLf Co Ce F hF) B hSel h788 hG
  · have h0 := Finset.not_nonempty_iff_eq_empty.mp hU
    exact baseZeroModelAtS8_noChain_of_core iwasawa K hPT hML Lf _ hDp hDt hadm hcf hP
      (fun _ _ F' _ hFa hc x _ => coreUnitAtNBS8_of_core _ ℓ h hadm hcf F' hFa hc x)
      hodd hS2N companion hES _ Co Ce F hF h0 (hLf Co Ce F hF) B hSel h788
      (Ms7Mx.EMN.coreMS77NNBS8_withStages_noChain iwasawa K hPT hML Lf ℓ h hadm hcf F hF.1 _ 0 h0)

end ZInQ.Contrib.OneProof.Ms7E6
