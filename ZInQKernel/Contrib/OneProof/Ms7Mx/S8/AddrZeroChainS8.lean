import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrZeroSlotS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.ChainWitnessS8

/-!
# The headline's address slot at a chain address

Manuscript `diophantine_zq.tex`, the common coordinate (tex 4142–4194) at an address with an unused prime
(tex 4150–4153, 4976–4993), the chain twin of `AddrZeroS8` / `AddrZeroSlotS8`.

* `toSlot_retarget_chainS8` (PROVED): a retargeted chain core slot is the chain view;
* **`w6hAddrData_slot_chainS8`** (PROVED): at an address with an unused prime, the slot of the headline's
  address data (`w6hAddrData_ofCore6RNBS8` at `EMN.coreMS77NNBS8`) is the view of the retargeted tied core
  `S8.chainWitnessS8 …` that `EMN.coreFamily6GNNBS8` chooses there.

Kind: PROVED.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7E6

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2NNB producer_hNNB)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (CoreSlotV2 AddrSlotV2 ChainCoreV)

/-- A retargeted chain core slot is the chain view. PROVED. -/
theorem toSlot_retarget_chainS8 {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
    {D : RCData ℓ} {F : Family} {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite} (A : CoreSlotV2 C D F x Ψ U hU)
    (D' : RCData ℓ) (K : ChainCoreV C D F x Ψ U hU) (hA : A = .chain K) (p₁ p₂) :
    ∃ hp ht, (Ms7Mx.S8.CoreSlotV2.retargetS8 D' A).toSlot p₁ p₂ =
      AddrSlotV2.chain ((Ms7Mx.S8.chainCoreRetargetS8 K D').toView hp ht) := by
  subst hA
  exact ⟨p₁, p₂, rfl⟩

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
  {bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular}
  {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex} {h23 : MilneADT_I_2_3_trivial}
  {hlcd : MilneLocalDimensionTwo} {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- **The headline's address slot at a chain address** is the view of the retargeted tied core
`S8.chainWitnessS8 …` chosen by `EMN.coreFamily6GNNBS8` (multiplier `Lf ℓ h F x`). PROVED. -/
theorem w6hAddrData_slot_chainS8 (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.EMN.CoreInputsMS77GNNBS8 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    (hPT : ZInQ.Contrib.OneProof.Ms7Mx.E6.PoitouTateH2Tail)
    (hML : ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ) {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6NBS8 (Ms7Mx.EMN.coreMS77NNBS8 iwasawa K hPT hML Lf) ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6NBS8 (Ms7Mx.EMN.coreMS77NNBS8 iwasawa K hPT hML Lf) ℓ h).uTilde)
    (hadm : Adm ℓ) (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData) (hP hε)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit) (hS2N)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) (anc) (Co Ce : ℤ) (F : Family)
    (hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    let hc := w6h_exists_charT_overNB (companionFactSeven_of_companionLeaf companion hodd) hS2N hF.1
      serre cmj hadm (frobTrace3 hES ℓ)
    let J := corePIKNB hcf (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hF.1 hc hU
      (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)
    letI : ∀ s, Fintype (Places (coreCoefK D₀ kSel ℓ h hadm.1).K
        ((Ms7Mx.SPW.chainTextInputsOf J).textPres.S₀ s)) :=
      fun s => ((Ms7Mx.SPW.chainTextInputsOf J).textPres_S₀_finite' s).fintype
    ∃ hp ht, (w6hAddrData_ofCore6RNBS8 (Ms7Mx.EMN.coreMS77NNBS8 iwasawa K hPT hML Lf) hDp hDt hadm hcf
      hP hε hodd hS2N companion hES anc).slot Co Ce F hF x =
      AddrSlotV2.chain ((Ms7Mx.S8.chainCoreRetargetS8 (Ms7Mx.S8.chainWitnessS8 iwasawa J
        (Ms7Mx.EMN.coreMDNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hF.1 hc x hU)
        (Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf).cp hcf (coreHrkKNB hc) (Ms7E10.chainGapOf milne iwasawa
          (Ms7Mx.EMN.chainsE10GNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl ℓ h hadm hcf F hF.1 hc x hU))
        (K.σB ℓ h hadm hcf F hF.1 hc x hU) (Lf ℓ h F x) (Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd hloc hglob)
        (Ms7Mx.E9.hsplitProvedNB ℓ h hadm hcf F hc) hPT hGD hML _
        (fun s => (Classical.choose hc).r_trace s)).toCore
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData).toView hp ht) := by
  intros
  have := pkg2_elliptic hadm.1
  have := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
  refine toSlot_retarget_chainS8 _ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData _ ?_ _ _
  unfold Ms7Mx.EMN.coreMS77NNBS8 Ms7Mx.EMN.coreFamily6GNNBS8
  split
  · rfl
  · exact absurd hU ‹_›

end ZInQ.Contrib.OneProof.Ms7E6
