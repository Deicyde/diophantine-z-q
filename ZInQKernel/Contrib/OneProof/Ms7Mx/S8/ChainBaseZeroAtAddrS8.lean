import ZInQKernel.Contrib.CloudB3E1RingClass.CompanionField
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrChainStagesS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Rank10ChainProducerS8

/-!
# The conductor-one model of the S8 address with a chain

Manuscript Lemma `ex:arith-base-zero` (tex 4330–4376). Use the same Cai–Chen–Liu
parametrization for the package anchor and the conductor-one point of the rank-10 model.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open NumberField
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.SelmerComplex (NekovarProp788ii Places)
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.CloudB3E1RingClass (discr_quadField hK_k)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2NNB producer_hNNB)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
  {bcdt : Ms7Mx.BCNB.OddModular} {hM : Ms7Mx.BCNB.ModularNewformOdd}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex} {h23 : MilneADT_I_2_3_trivial}
  {hlcd : MilneLocalDimensionTwo} {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- The conductor-one base-zero text at the actual S8 chain slot using the retained stages. -/
theorem baseZeroModelAtS8_withStages_chain (iwasawa : IwasawaGenerators)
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
    (hES : EichlerShimuraReduction) (Co Ce : ℤ) (F : Family)
    (hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
    (hU : (unusedAt F 0).Nonempty) (hLf : Lf ℓ h F 0 ≠ 0)
    (B : CalibrationBookProps) (hSel : SelmerCorankOneOverK ℓ (kSel ℓ h))
    (h788 : NekovarProp788ii (quadField (sqrtQbar (kSel ℓ h))))
    (hG : letI := pkg2_elliptic hadm.1
      let cd := Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf
      Ms2Heegner.GrossHeegnerOrbitOrientation (quadField (sqrtQbar (kSel ℓ h))) (Ecurve ℓ) cd.cp cd.emb cd.κ) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    let cd := Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf
    let addr := w6hAddrData_ofCore6RNBS8 (Ms7Mx.EMN.coreMS77NNBS8_withStages iwasawa K hPT hML Lf)
      hDp hDt hadm hcf hP hε hodd hS2N companion hES (cd.cp, cd.emb, cd.κ)
    Ms7Mx.S8.BaseZeroModelAtS8 addr.anc (addr.slot Co Ce F hF 0) := by
  intros
  let hc := w6h_exists_charT_overNB (companionFactSeven_of_companionLeaf companion hodd)
    hS2N hF.1 serre cmj hadm (frobTrace3 hES ℓ)
  let G := coreCharKNB (D₀ := D₀) (kSel := kSel) hc
  let cd := Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf
  have hk : kSel ℓ h < 0 := hcf.1
  have h2 := hK_k (sqrtQbar_sq (kSel ℓ h)) hk
  have hdisc := discr_quadField (sqrtQbar_sq (kSel ℓ h)) hk hcf.2.1 hcf.2.2.2.2.2.1
  have hOver := (Classical.choose_spec hc).2
  have hrd : ∀ s, ¬ ((G.r s : ℕ) : ℤ) ∣ discr (quadField (sqrtQbar (kSel ℓ h))) := by
    rw [hdisc]
    intro s hs
    exact (G.r_good s).2.2.2.1 ((hOver s).2 _ (G.r_prime s) hs)
  have hN := Ms7Mx.E9.nc_level_ne_zero G.toFamily
  have h3l := producer_hNNB hM ℓ hadm
  let Mh := Ms7Mx.E3.R10Inputs.r10HeadlineInputs h3l hadm.1 hk hN B hSel
  let J := corePIKNB hcf (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) h3l hF.1 hc hU
    (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)
  let I := Ms7Mx.SPW.chainTextInputsOf J
  letI : ∀ s, Fintype (Places (coreCoefK D₀ kSel ℓ h hadm.1).K (I.textPres.S₀ s)) :=
    fun s => (I.textPres_S₀_finite' s).fintype
  let gap := Ms7E10.chainGapOf milne iwasawa
    (Ms7Mx.EMN.chainsE10GNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl ℓ h hadm hcf F hF.1 hc 0 hU)
  obtain ⟨hp, ht, hslot⟩ := w6hAddrData_slot_withStages_chain iwasawa K hPT hML Lf
    hDp hDt hadm hcf hP hε hodd hS2N companion hES (cd.cp, cd.emb, cd.κ) Co Ce F hF 0 hU
  have hspl := Ms7Mx.E9.hsplitProvedNB ℓ h hadm hcf F hc
  have hmodel := Ms7Mx.S8.chainCoreModel_produced (print := cd.print) iwasawa J
    (Ms7Mx.EMN.coreMDNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hF.1 hc 0 hU)
    cd.cp hcf (coreHrkKNB hc) gap (K.σB ℓ h hadm hcf F hF.1 hc 0 hU) (Lf ℓ h F 0)
    (Ms7Mx.E9.ncPrints hGD h51 milne h23 hlcd hloc hglob) hspl hPT hGD hML _
    (fun s => (Classical.choose hc).r_trace s) hG Mh h3l hadm.1 h2 (fun s => (hOver s).1)
    hspl hrd h788 (frobTrace3 hES ℓ) hLf
  obtain ⟨Mv, Dh, hA, hAP⟩ := hmodel.2 ((canonDataK D kSel ℓ h).withChoices h δ).toRCData hp ht
  rw [hslot]
  exact Ms7Mx.S8.textAnchor_of_chainViewModel Mv hSel hA hAP

end ZInQ.Contrib.OneProof.Ms7E6
