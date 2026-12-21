import ZInQKernel.Contrib.OneProof.Ms7Mx.EMN.Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.CCLIQ.Core

/-!
# The core family with the empty-support models PROVED

Manuscript `diophantine_zq.tex`, tex 4153, 4157–4175, 4391–4406, 4444–4445.

The core family of edition MS7.7 (`CCLIQ.coreMS77`) takes the empty-support models as the input
`K.EM` at every stage of the producer's model data `coreMDK`. Here the models are PROVED on a set
in the ultrafilter (`EMN.emptyModelsOnOf`, tex 4444–4445) and the step data are built at the model
data restricted to that set; the rank tuple is unchanged (`rfl`), so the orientation input `σB`
keeps its type:

* `coreEM` (definition): the chosen empty-support models of a core on a set in the ultrafilter;
  `coreMDN` (definition): `coreMDK` restricted to it; `coreMDN_r` (PROVED, `rfl`);
* `ChainsE10GN`, `chainsE10GN` (definitions): the step data at `coreMDN`, from the PROVED models,
  the retention chain `Ms7Mx.addrRetentionChain` and the closedness `Ms7Mx.providerClosed_e2`
  (as in `CCLIQ.chainsE10G_of_emptyModels`);
* `coreFamily6GN` (definition): `CCLIQ.coreFamily6G` at `coreMDN`;
* **`CoreInputsMS77GN`** (data): the fields of `CCLIQ.CoreInputsMS77G` without `EM`;
  `CCLIQ.CoreInputsMS77G.toN` (definition): forget `EM`;
* **`coreMS77N`** (definition): the produced core family.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.EMN

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreSlot CoreFamily6 idxDataK NoChainCore
  coreCoefK coreCharK coreHrkK corePIK coreMDK)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2N producer_hN)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (StartPin0 noChainPresOf coreNCI ncPrints hsplitProved)
open ZInQ.Contrib.OneProof.Ms7E10 (AddrStepGap chainGapOf)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (CCLG cclAt noChainProducerG CoreInputsMS77G)

attribute [local instance] Classical.propDecidable

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}

/-! ### The models and the restricted model data of a core -/

/-- **The empty-support models of a core on a set in the ultrafilter** (tex 4391–4406,
4444–4445): the chosen witness of `nonempty_emptyModelsOn` at the core presentation and its model
data, with `k < 0` from the companion fact and the splitting of the moving primes
`Ms7Mx.E9.hsplitProved`. Definition. -/
def coreEM (milne : MilneADT_I_2_8) (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty) :
    letI := pkg2_elliptic hadm.1
    EmptyModelsOn (corePIK hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
        hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc))
      (coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
        (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa hc hU
        (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)) :=
  letI := pkg2_elliptic hadm.1
  emptyModelsOnOf (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf.1
    (hsplitProved ℓ h hadm hcf F hc) _ _

/-- **The model data of a core at the stages of its empty-support models** (tex 4444–4445):
`coreMDK` restricted. Definition. -/
abbrev coreMDN (milne : MilneADT_I_2_8) (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty) :
    letI := pkg2_elliptic hadm.1
    ModelData (corePIK hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
        hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)) famU :=
  letI := pkg2_elliptic hadm.1
  (coreEM milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU).md

/-- **The restricted model data keep the rank tuple of `coreMDK`.** PROVED (`rfl`). -/
theorem coreMDN_r (milne : MilneADT_I_2_8) (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty) :
    letI := pkg2_elliptic hadm.1
    (coreMDN milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU).r =
      (coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
        (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa hc hU
        (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r :=
  rfl

/-! ### The step data and the core family -/

/-- **The step data at the restricted model data** (`CCLIQ.ChainsE10G` at `coreMDN`): an
`AddrStepGap` at every core address with an unused prime. Definition. -/
def ChainsE10GN (milne : MilneADT_I_2_8) (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (ccl : CCLG D₀ kSel) :
    Type 1 :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty),
    letI := pkg2_elliptic hadm.1
    AddrStepGap (corePIK hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa hc
        hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc))
      (coreMDN milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU)
      (cclAt ccl ℓ h hadm hcf).cp (cclAt ccl ℓ h hadm hcf).emb (cclAt ccl ℓ h hadm hcf).κ
      (cclAt ccl ℓ h hadm hcf).print hcf (coreHrkK hc)

/-- **The step data from the PROVED models** (`CCLIQ.chainsE10G_of_emptyModels` at `coreMDN`, no
input): the models `coreEM`, the retention chain `Ms7Mx.addrRetentionChain` (weak) and the
closedness `Ms7Mx.providerClosed_e2` (PROVED; the retained stages are positive). Definition. -/
def chainsE10GN (milne : MilneADT_I_2_8) (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (ccl : CCLG D₀ kSel) :
    ChainsE10GN (serre := serre) (cmj := cmj) milne bcdt hM hGD h51 h23 hlcd hloc hglob ccl :=
  fun ℓ h hadm hcf F hFa hc x hU =>
    letI := pkg2_elliptic hadm.1
    ⟨(coreEM milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU).models,
      Ms7Mx.addrRetentionChain _ _,
      Ms7Mx.providerClosed_e2
        (coreMDN milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU).hpos _⟩

/-- **The core family at the restricted model data** (`CCLIQ.coreFamily6G` at `coreMDN`): at an
address with an unused prime the address core `addrCoreOf`, at one without the no-chain core.
The orientation `σB` is stated at `coreMDK` (the rank tuple is the same, `coreMDN_r`).
Definition. -/
def coreFamily6GN {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (ccl : CCLG D₀ kSel)
    (E : ChainsE10GN (serre := serre) (cmj := cmj) milne bcdt hM hGD h51 h23 hlcd hloc hglob ccl)
    (σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      (Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 0) ⊕ Unit) ⊕
        Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 2) ≃
      Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 1) ⊕
        (Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 3) ⊕ Unit))
    (noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le) :
    CoreFamily6 D₀ kSel serre cmj milne iwasawa :=
  fun ℓ h hadm hcf F hFa hc x =>
    letI := pkg2_elliptic hadm.1
    if hU : (unusedAt F x).Nonempty then
      .chain
        (addrCoreOf (corePIK hcf (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
            hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc))
          (coreMDN milne bcdt hM hGD h51 h23 hlcd hloc hglob ℓ h hadm hcf F hFa hc x hU)
          (cclAt ccl ℓ h hadm hcf).cp (cclAt ccl ℓ h hadm hcf).emb (cclAt ccl ℓ h hadm hcf).κ
          (cclAt ccl ℓ h hadm hcf).print hcf (coreHrkK hc)
          (chainGapOf milne iwasawa (E ℓ h hadm hcf F hFa hc x hU)) (σB ℓ h hadm hcf F hFa hc x hU))
        hU
    else
      .noChain (noChain ℓ h hadm hcf F hFa hc x (Finset.not_nonempty_iff_eq_empty.mp hU))

/-! ### The inputs and the core family -/

/-- **The inputs of the core producer, with the empty-support models PROVED** (definition, data):
the fields of `CCLIQ.CoreInputsMS77G` without `EM`. -/
structure CoreInputsMS77GN (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : SerreThm3) (cmj : CMjInteger) (milne : MilneADT_I_2_8)
    (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) : Type 1 where
  /-- PRINT (Cai–Chen–Liu, Theorem 2.15; tex 2914–2936): the guarded coefficient data -/
  ccl : CCLG D₀ kSel
  /-- INTERFACE (tex 3877–3892): the padded index bijection of the core model -/
  σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      (Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 0) ⊕ Unit) ⊕
        Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 2) ≃
      Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 1) ⊕
        (Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 3) ⊕ Unit)
  /-- MANUSCRIPT (tex 3705–3876): the start pairing of `C_∅` at every stage -/
  pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s

variable {milne : MilneADT_I_2_8} {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA}
  {hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- **The core family with the empty-support models PROVED** (definition): `coreFamily6GN` at the
guarded data `K.ccl`, the step data `chainsE10GN`, the orientation `K.σB`, and the genuine
no-chain cores at the start pins `K.pins`. -/
def coreMS77N (iwasawa : IwasawaGenerators)
    (K : CoreInputsMS77GN D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreFamily6 D₀ kSel serre cmj milne iwasawa :=
  coreFamily6GN (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl
    (chainsE10GN milne bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl)
    K.σB (noChainProducerG bcdt hM (ncPrints hGD h51 milne h23 hlcd hloc hglob) K.ccl K.pins)

/-- **The old inputs give the new ones** (`EM` forgotten). Definition. -/
def _root_.ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ.CoreInputsMS77G.toN
    (K : CoreInputsMS77G D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreInputsMS77GN D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob where
  ccl := K.ccl
  σB := K.σB
  pins := K.pins

end ZInQ.Contrib.OneProof.Ms7Mx.EMN
