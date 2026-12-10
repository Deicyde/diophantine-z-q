import ZInQKernel.Contrib.CloudB3E1RingClass.CompanionField
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.NoChainBridgeR10
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrZeroSlotS8

/-! At address zero with no unused prime, the retained conductor-one stages give the
base-zero model at the very view used by the S8 address package (Lemma 8.11 and (4.5)).
The support-change result is Nekovář, Proposition 7.8.8(ii). -/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open NumberField
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.SelmerComplex (NekovarProp788ii)
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.CloudB3E1RingClass (discr_quadField hK_k isTotallyComplex_quadField_of_neg)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (AddrSlotV2 noChainCoreFOf zL zL_closed)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
  {bcdt : Ms7Mx.BCNB.OddModular} {hM : Ms7Mx.BCNB.ModularNewformOdd}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex} {h23 : MilneADT_I_2_3_trivial}
  {hlcd : MilneLocalDimensionTwo} {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- At an address-zero slot backed by the existing no-chain core, the base-zero model at the
slot's own coordinate. -/
theorem baseZeroModelAtS8_noChain_of_core (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.EMN.CoreInputsMS77GNNBS8 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail) (hML : Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ)
    (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6NBS8 core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6NBS8 core ℓ h).uTilde)
    (hadm : Adm ℓ) (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData) (hP hε)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit) (hS2N)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) (anc) (Co Ce : ℤ) (F : Family)
    (hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
    (h0 : unusedAt F 0 = ∅) (hLf : Lf ℓ h F 0 ≠ 0)
    (B : CalibrationBookProps) (hSel : SelmerCorankOneOverK ℓ (kSel ℓ h))
    (h788 : NekovarProp788ii (quadField (sqrtQbar (kSel ℓ h))))
    (hcore :
      let hc := w6h_exists_charT_overNB (companionFactSeven_of_companionLeaf companion hodd)
        hS2N hF.1 serre cmj hadm (frobTrace3 hES ℓ)
      core ℓ h hadm hcf F hF.1 hc 0 = Ms7Mx.EMN.coreMS77NNBS8 iwasawa K hPT hML Lf ℓ h hadm hcf F hF.1 hc 0) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    let addr := w6hAddrData_ofCore6RNBS8 core hDp hDt hadm hcf hP hε hodd hS2N companion hES anc
    Ms7Mx.S8.BaseZeroModelAtS8 addr.anc (addr.slot Co Ce F hF 0) := by
  intros
  let hc := w6h_exists_charT_overNB (companionFactSeven_of_companionLeaf companion hodd)
    hS2N hF.1 serre cmj hadm (frobTrace3 hES ℓ)
  let G := coreCharKNB (D₀ := D₀) (kSel := kSel) hc
  let I := Ms7Mx.E9.coreNCINB bcdt hM ℓ h hadm hcf F hF.1 hc 0 h0
  let cd := Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf
  let P := Classical.choose (Ms7Mx.SPW.exists_pinsC3D bcdt hM K.ccl Lf
    (Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd hloc hglob) hPT hGD hML iwasawa ℓ h hadm hcf F hF.1 hc 0 h0)
  let N := P.toCoreVOf (zL I cd hcf (fun t => coreHrkKNB hc t) (Lf ℓ h F 0))
    (zL_closed I cd hcf (fun t => coreHrkKNB hc t) (Lf ℓ h F 0)) (noChainCoreFOf I)
  have hN0 : core ℓ h hadm hcf F hF.1 hc 0 = .noChain N :=
    hcore.trans (Ms7Mx.S8.coreMS77NNBS8_noChain iwasawa K hPT hML Lf ℓ h hadm hcf F hF.1 hc 0 h0)
  let addr' := w6hAddrData_ofCore6RNBS8 core hDp hDt hadm hcf hP hε hodd hS2N companion hES anc
  obtain ⟨hp, ht, hslot⟩ : ∃ hp ht, addr'.slot Co Ce F hF 0 = AddrSlotV2.noChain (N.toView hp ht) :=
    toSlot_retarget_noChainS8 _ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData N hN0 _ _
  change Ms7Mx.S8.BaseZeroModelAtS8 addr'.anc (addr'.slot Co Ce F hF 0)
  rw [hslot]
  have hk : kSel ℓ h < 0 := hcf.1
  letI := isTotallyComplex_quadField_of_neg (sqrtQbar_sq (kSel ℓ h)) (by exact_mod_cast hk)
  have h2 := hK_k (sqrtQbar_sq (kSel ℓ h)) hk
  have hdisc := discr_quadField (sqrtQbar_sq (kSel ℓ h)) hk hcf.2.1 hcf.2.2.2.2.2.1
  have hOver := (Classical.choose_spec hc).2
  have hrd : ∀ s, ¬ ((G.r s : ℕ) : ℤ) ∣ discr (quadField (sqrtQbar (kSel ℓ h))) := by
    rw [hdisc]
    intro s hs
    exact (G.r_good s).2.2.2.1 ((hOver s).2 _ (G.r_prime s) hs)
  have hN := Ms7Mx.E9.nc_level_ne_zero G.toFamily
  have h3l := Ms71Final.Conj.producer_hNNB hM ℓ hadm
  let M := Ms7Mx.E3.R10Inputs.r10HeadlineInputs h3l hadm.1 hk hN B hSel
  have hmodel := Ms7Mx.E3.NoChainBZ.ncCoreModel_of_inputs P cd
    hcf (fun t => coreHrkKNB (D₀ := D₀) (kSel := kSel) hc t) (Lf ℓ h F 0) hLf (noChainCoreFOf I)
    M h3l hadm.1 h2 (Ms7Mx.E9.hsplitProvedNB ℓ h hadm hcf F hc) hrd
    (fun s => (hOver s).1) h788 milne iwasawa (frobTrace3 hES ℓ) (fun s => (Classical.choose hc).r_trace s)
  exact hmodel.2 rfl hp ht

/-- The no-chain case of Lemma 8.11 at the original S8 package. -/
theorem baseZeroModelAtS8_noChain (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.EMN.CoreInputsMS77GNNBS8 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail) (hML : Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6NBS8 (Ms7Mx.EMN.coreMS77NNBS8 iwasawa K hPT hML Lf) ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6NBS8 (Ms7Mx.EMN.coreMS77NNBS8 iwasawa K hPT hML Lf) ℓ h).uTilde)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (hP hε)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit) (hS2N)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) (anc) (Co Ce : ℤ) (F : Family)
    (hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
    (h0 : unusedAt F 0 = ∅) (hLf : Lf ℓ h F 0 ≠ 0)
    (B : CalibrationBookProps) (hSel : SelmerCorankOneOverK ℓ (kSel ℓ h))
    (h788 : NekovarProp788ii (quadField (sqrtQbar (kSel ℓ h)))) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    let addr := w6hAddrData_ofCore6RNBS8 (Ms7Mx.EMN.coreMS77NNBS8 iwasawa K hPT hML Lf)
      hDp hDt hadm hcf hP hε hodd hS2N companion hES anc
    Ms7Mx.S8.BaseZeroModelAtS8 addr.anc (addr.slot Co Ce F hF 0) :=
  baseZeroModelAtS8_noChain_of_core iwasawa K hPT hML Lf _ hDp hDt hadm hcf hP hε hodd hS2N companion
    hES anc Co Ce F hF h0 hLf B hSel h788 rfl

end ZInQ.Contrib.OneProof.Ms7E6
