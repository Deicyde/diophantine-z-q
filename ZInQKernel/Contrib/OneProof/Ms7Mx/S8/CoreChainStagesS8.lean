import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms7Mx_EMN_ProducerNB
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.ChainWitnessS8

/-!
# The S8 core family with the stage comparisons

Manuscript `diophantine_zq.tex`, (4.5) and Lemma `ex:arith-base-zero` (tex 3895–3968,
4330–4376). At an address with an unused prime the selected tied core carries the comparison
to the tree's staged matrices. At a no-chain address use the existing S8 core.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.EMN

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreFamily6NBS8 idxDataK coreCoefK coreHrkKNB corePIKNB)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2NNB producer_hNNB)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
  {bcdt : BCNB.OddModular} {hM : BCNB.ModularNewformOdd}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex} {h23 : MilneADT_I_2_3_trivial}
  {hlcd : MilneLocalDimensionTwo} {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

variable (iwasawa : IwasawaGenerators)
  (K : CoreInputsMS77GNNBS8 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
  (hPT : E6.PoitouTateH2Tail) (hML : MLDLevel.MilneLocalDualityPrintLevelwiseSign)
  (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ)

/-- The selected tied core at a chain address, with the stage comparison of (4.5). -/
def chainWitnessAtMS77S8 (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty) :=
  letI := pkg2_elliptic hadm.1
  let J := corePIKNB hcf (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm)
    hFa hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)
  let I := SPW.chainTextInputsOf J
  letI : ∀ s, Fintype (Places (coreCoefK D₀ kSel ℓ h hadm.1).K (I.textPres.S₀ s)) :=
    fun s => (I.textPres_S₀_finite' s).fintype
  S8.chainWitnessS8 iwasawa J
    (coreMDNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU)
    (CCLIQ.cclAt K.ccl ℓ h hadm hcf).cp hcf (coreHrkKNB hc)
    (Ms7E10.chainGapOf milne iwasawa
      (chainsE10GNNB milne bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl ℓ h hadm hcf F hFa hc x hU))
    (K.σB ℓ h hadm hcf F hFa hc x hU) (Lf ℓ h F x) (E9.ncPrints hGD h51 milne h23 hlcd hloc hglob)
    (E9.hsplitProvedNB ℓ h hadm hcf F hc) hPT hGD hML _ (fun s => (Classical.choose hc).r_trace s)

open scoped Classical

/-- The S8 core family using the tied core with its stage comparisons at chain addresses. -/
def coreMS77NNBS8_withStages : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa :=
  fun ℓ h hadm hcf F hFa hc x =>
    letI := pkg2_elliptic hadm.1
    if hU : (unusedAt F x).Nonempty then
      .chain (chainWitnessAtMS77S8 iwasawa K hPT hML Lf ℓ h hadm hcf F hFa hc x hU).toCore
    else
      coreMS77NNBS8 iwasawa K hPT hML Lf ℓ h hadm hcf F hFa hc x

variable (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
  (F : Family)
  (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
  (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)

/-- The chain branch uses the selected witness's own core. -/
theorem coreMS77NNBS8_withStages_chain (hU : (unusedAt F x).Nonempty) :
    letI := pkg2_elliptic hadm.1
    coreMS77NNBS8_withStages iwasawa K hPT hML Lf ℓ h hadm hcf F hFa hc x =
      .chain (chainWitnessAtMS77S8 iwasawa K hPT hML Lf ℓ h hadm hcf F hFa hc x hU).toCore := by
  exact dif_pos hU

/-- At an address with no unused prime, the S8 core comes from the existing no-chain branch. -/
theorem coreMS77NNBS8_withStages_noChain (h0 : unusedAt F x = ∅) :
    coreMS77NNBS8_withStages iwasawa K hPT hML Lf ℓ h hadm hcf F hFa hc x =
      coreMS77NNBS8 iwasawa K hPT hML Lf ℓ h hadm hcf F hFa hc x := by
  exact dif_neg (by rw [h0]; exact Finset.not_nonempty_empty)

end ZInQ.Contrib.OneProof.Ms7Mx.EMN
