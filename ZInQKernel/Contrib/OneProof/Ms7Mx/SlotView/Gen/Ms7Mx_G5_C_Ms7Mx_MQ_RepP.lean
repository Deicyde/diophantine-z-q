import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_MQ_RepP
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Gen.Ms7Mx_G5_C_Ms7E6_Reg_PrimFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClassStart
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.View
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainPin
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CoreV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.StartPinF
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ProducerV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E2InputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.SelectedCallbackV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainTieV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Ms7SwitchV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLocalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLeafE9V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroPostV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroRepPV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClearV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E3V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClrInputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.PackageV

/-! SV1 copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_MQ_RepP` (generated): its declarations over the slot views, the
fixed targets of `Ms7Mx.SlotView` in place of the old slot types, every other member renamed with the
suffix `V`, with the records of the edition. -/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.OneProof.GenuineSelmerW (CompanionFactSeven)
open ZInQ.Contrib.OneProof.Ms2Heegner (InputsOver)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (AddrSlot GenuineSelmerPackageE)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (BaseZeroSlotModel CoreSlot CoreFamily6NBV)
section Produced

/-- **`PkInStageSupport` at every chain slot of a core family**. Kind: definition (`Prop`). -/
def CoreFamilyPkNBV {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : PrintsArith.CMjInteger} {milne : MilneADT_I_2_8}
    {iwasawa : IwasawaGenerators} (core : CoreFamily6NBV D₀ kSel serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) hcf F hFa hc x,
    letI := Ms2Final.pkg2_elliptic hadm.1
    letI := Ms2Final.pkg2_full (Ms3Interface.postSupport3 D₀ kSel ℓ h 0)
      (Ms3Interface.postSupport3_six hadm.1)
    ZInQ.Contrib.OneProof.Ms7Mx.SlotView.CoreSlotPkV (core ℓ h hadm hcf F hFa hc x)

section AddrLemma

open ZInQ ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain ZInQ.Contrib.OneProof.Ms7E6
/-- **The address data built from a core with the condition satisfy it**, at every address
(PROVED). The binders are those of `Ms7E6.w6hAddrData_ofCore6RNBV`. -/
theorem slotPk_w6hAddrData_ofCore6RNBV {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (core : CoreFamily6NBV D₀ kSel serre cmj milne iwasawa) (hcore : CoreFamilyPkNBV core)
    {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6NBV core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6NBV core ℓ h).uTilde) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData)
    (hP : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), CorePrimRegularAtNBV core ℓ h hadm hcf F hFa hc x)
    (hε : ∀ (Co Ce : ℤ) (F : Family)
      (_ : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
      (hFa : F.Admissible (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.S
        (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (EmptyChain.idxDataK D₀ kSel ℓ h).toRCData.kfin F)
      (x : Addr F.b), (unusedAt F x).Nonempty → CoreUnitAtNBV core ℓ h hadm hcf F hFa hc x)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    ∀ (Co Ce : ℤ) (F : Family)
      (hF : ((canonDataK D kSel ℓ h).withChoices h δ).FinalFamilyAt Co Ce F) (x : Addr F.b),
      ZInQ.Contrib.OneProof.Ms7Mx.SlotView.SlotPkV (w6hAddrData_ofCore6RNBV core hDp hDt hadm hcf hP hε hodd hS2N companion hES
        Co Ce F hF x) := by
  intro Co Ce F hF x
  have := pkg2_elliptic hadm.1
  exact ZInQ.Contrib.OneProof.Ms7Mx.SlotView.slotPk_toSlot_retargetV _ _ (hcore ℓ h hadm hcf F hF.1 _ x) _ _

end AddrLemma

end Produced

end ZInQ.Contrib.OneProof.Ms7Mx.MQ
