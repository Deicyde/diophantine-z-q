import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.RepP
import ZInQKernel.Contrib.OneProof.Ms7Mx.EMN.Producer

/-!
# Base zero at the produced package of the core with the empty-support models proved

Manuscript `diophantine_zq.tex`, base zero (tex 4330–4376); the support condition at the
produced package (tex 2720–2741, 2729–2730, 4489–4490).

The condition `PackageSlotPk` of `Ms7Mx.MQ.BaseZeroLeafE9MxP.toMx` at the package of the address
data built from the core `Ms7Mx.EMN.coreMS77N iwasawa K` (the core family with the empty-support
models proved; its inputs `Ms7Mx.EMN.CoreInputsMS77GN` have no `EM` field). As for
`CCLIQ.coreMS77`, the chain slots of `EMN.coreFamily6GN` are `Ms4Repair.addrCoreOf I M …`, whose
presentation is `Ms4Address.stagedPresentationOf I`
(`Ms7Mx.E4.pkInStageSupport_stagedPresentationOf`).

* **`coreFamilyPk_coreMS77N`** (PROVED): the condition at every chain slot of `coreMS77N`;
* **`packageSlotPk_ofCoreMS77N`** (PROVED): the condition at the package of the address data built
  from `coreMS77N` (the binders of `Ms7E6.w6hAddrData_ofCore6R` at that core).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreSlot CoreFamily6)
open ZInQ ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain ZInQ.Contrib.OneProof.Ms7E6

/-- **The produced cores with the empty-support models proved satisfy the condition**: the chain
slots of `EMN.coreFamily6GN` are `Ms4Repair.addrCoreOf I M …`, whose presentation is
`stagedPresentationOf I`. Kind: PROVED. -/
theorem coreFamilyPk_coreMS77N {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : SerreThm3} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
    {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA} {hM : PrintsAnalytic.ModularNewform}
    {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
    {h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex}
    {h23 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial}
    {hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo}
    {hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness}
    {hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness}
    (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.EMN.CoreInputsMS77GN D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreFamilyPk (Ms7Mx.EMN.coreMS77N iwasawa K) := by
  intro ℓ h hadm hcf F hFa hc x
  unfold Ms7Mx.EMN.coreMS77N Ms7Mx.EMN.coreFamily6GN
  split
  · have := pkg2_elliptic hadm.1
    exact Ms7Mx.E4.pkInStageSupport_stagedPresentationOf _ _
  · trivial

/-- **The condition at the produced package of the core with the empty-support models proved**:
the package of the address data built from `EMN.coreMS77N iwasawa K` (the binders of
`Ms7E6.w6hAddrData_ofCore6R` at that core). Kind: PROVED. -/
theorem packageSlotPk_ofCoreMS77N {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : SerreThm3} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
    {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA} {hM : PrintsAnalytic.ModularNewform}
    {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
    {h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex}
    {h23 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial}
    {hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo}
    {hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness}
    {hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness}
    (iwasawa : IwasawaGenerators)
    (K : Ms7Mx.EMN.CoreInputsMS77GN D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6 (Ms7Mx.EMN.coreMS77N iwasawa K) ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6 (Ms7Mx.EMN.coreMS77N iwasawa K) ℓ h).uTilde)
    (hadm : Adm ℓ) (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData)
    (hP : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b),
        CorePrimRegularAt (Ms7Mx.EMN.coreMS77N iwasawa K) ℓ h hadm hcf F hFa hc x)
    (hε : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), (unusedAt F x).Nonempty →
        CoreUnitAt (Ms7Mx.EMN.coreMS77N iwasawa K) ℓ h hadm hcf F hFa hc x)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    PackageSlotPk (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj
      hadm.1 (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ)
      (w6hAddrData_ofCore6R (Ms7Mx.EMN.coreMS77N iwasawa K) hDp hDt hadm hcf hP hε hodd hS2N
        companion hES)) :=
  fun Co Ce F hF =>
    slotPk_w6hAddrData_ofCore6R _ (coreFamilyPk_coreMS77N iwasawa K) hDp hDt hadm hcf hP hε hodd
      hS2N companion hES Co Ce F hF 0

end ZInQ.Contrib.OneProof.Ms7Mx.MQ
