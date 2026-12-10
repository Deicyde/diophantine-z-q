import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrZeroSlotS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.CoreChainStagesS8

/-!
# The address slot of the S8 family with stage comparisons

Manuscript `diophantine_zq.tex`, tex 4142–4194 and 4976–4993. At a chain address the
slot uses the same tied core and the same staged matrices as `chainWitnessAtMS77S8`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.Ms6Final ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (CoreSlotV2 AddrSlotV2 ChainCoreV)

/-- The phase-2 slot at a retargeted chain core is that core's chain view. -/
theorem toSlot_retarget_chainS8 {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
    {D : RCData ℓ} {F : Family} {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite} (A : CoreSlotV2 C D F x Ψ U hU)
    (D' : RCData ℓ) (K : ChainCoreV C D F x Ψ U hU) (hA : A = .chain K) (p₁ p₂) :
    ∃ hp ht, (Ms7Mx.S8.CoreSlotV2.retargetS8 D' A).toSlot p₁ p₂ =
      AddrSlotV2.chain ((Ms7Mx.S8.chainCoreRetargetS8 K D').toView hp ht) := by
  subst hA
  exact ⟨p₁, p₂, rfl⟩

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ}
  {serre : Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
  {bcdt : Ms7Mx.BCNB.OddModular} {hM : Ms7Mx.BCNB.ModularNewformOdd}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex} {h23 : MilneADT_I_2_3_trivial}
  {hlcd : MilneLocalDimensionTwo} {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- The corrected coordinate is a unit times the primitive coordinate at every S8 core.
This is Lemma 8.10 at the core, before making the address slot. -/
theorem coreUnitAtNBS8_of_core {iwasawa : IwasawaGenerators}
    (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    CoreUnitAtNBS8 core ℓ h hadm hcf F hFa hc x := by
  unfold CoreUnitAtNBS8 CoreFamily6NBS8.uP CoreFamily6NBS8.uT
  cases core ℓ h hadm hcf F hFa hc x with
  | chain T => exact T.exists_unit
  | noChain N => exact ⟨1, by simpa only [Units.val_one, map_one, one_mul] using N.uT_eq_uP⟩

/-- At a chain address the S8 package reads the witness whose stage comparisons are available. -/
theorem w6hAddrData_slot_withStages_chain (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.EMN.CoreInputsMS77GNNBS8 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail) (hML : Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim =
      (coordBase6NBS8 (Ms7Mx.EMN.coreMS77NNBS8_withStages iwasawa K hPT hML Lf) ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde =
      (coordBase6NBS8 (Ms7Mx.EMN.coreMS77NNBS8_withStages iwasawa K hPT hML Lf) ℓ h).uTilde)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (hP hε)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit) (hS2N)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) (anc) (Co Ce : ℤ) (F : Family)
    (hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    let hc := w6h_exists_charT_overNB (companionFactSeven_of_companionLeaf companion hodd)
      hS2N hF.1 serre cmj hadm (frobTrace3 hES ℓ)
    let core := Ms7Mx.EMN.coreMS77NNBS8_withStages iwasawa K hPT hML Lf
    let T := Ms7Mx.EMN.chainWitnessAtMS77S8 iwasawa K hPT hML Lf ℓ h hadm hcf F hF.1 hc x hU
    ∃ hp ht, (w6hAddrData_ofCore6RNBS8 core hDp hDt hadm hcf hP hε hodd hS2N companion hES anc).slot
      Co Ce F hF x = AddrSlotV2.chain ((Ms7Mx.S8.chainCoreRetargetS8 T.toCore
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData).toView hp ht) := by
  intros
  have := pkg2_elliptic hadm.1
  have := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
  exact toSlot_retarget_chainS8 _ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData _
    (Ms7Mx.EMN.coreMS77NNBS8_withStages_chain iwasawa K hPT hML Lf ℓ h hadm hcf F hF.1 _ x hU) _ _

end ZInQ.Contrib.OneProof.Ms7E6
