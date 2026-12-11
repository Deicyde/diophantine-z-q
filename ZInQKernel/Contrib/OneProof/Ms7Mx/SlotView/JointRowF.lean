import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Gen.Ms7Mx_EMN_ProducerNB
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Gen.Ms7Mx_G5_C_Ms7E6_Reg_PrimChar

/-!
# The step-4 base row over the faithful pins (`JointBaseRowF`, types only)

Manuscript `diophantine_zq.tex`, tex 3940–3985, 4041–4080, 4142–4194 (as `Ms7Mx.E9.Joint.JointBaseRow`),
over the SV1 core: the core family `EMN.coreMS77NNBV` built from the faithful start pins
`StartPin0F` (whose retained models are the views', and whose coordinate is the class-level
`ClassStart.uprim`).

* **`ExactCentralAtV pkg hF x dW uK`** (definition, a `Prop`): the exact central identity
  `central(det D_W) · central(u) = central(u_K)` at every `t`-expansion `u` of the slot's primitive
  coordinate (tex 4041–4080), for the calibration's quotient block `D_W` and Kummer coordinate
  `u_K` at that address; no 2-adic rescaling.
* **`JointBaseRowF K₀ ctr`** (definition, a `Prop`): there are faithful start pins such that the core
  family at `K₀`'s guarded data and orientation with those pins is regular at `t = 0` at every
  address, satisfies the unit identity at every address with an unused prime, and satisfies `ctr`.
  The third conjunct `ctr` is the exact central identity (`ExactCentralAtV`) at the calibration's
  own defined data `D_W`, `u_K` over the post domain; its instantiation is at the fold (the
  calibration lane's defined data), so this row carries it as a predicate on the core family.

Types only; unconsumed in this edition. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreFamily6NBV idxDataK)
open ZInQ.Contrib.OneProof.Ms7E6 (CorePrimRegularAtNBV CoreUnitAtNBV)
open ZInQ.Contrib.OneProof.Ms7Mx.EMN (CoreInputsMS77GNNBV coreMS77NNBV)

/-- **The exact central identity at an address** (tex 4041–4080): at every `t`-expansion `u` of the
slot's primitive coordinate, `central(det D_W) · central(u) = central(u_K)`, for the quotient block
`dW` and the Kummer coordinate `uK` of the calibration at that address. Definition (a `Prop`). -/
def ExactCentralAtV {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} (pkg : GenuineSelmerPackageV W)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    {κ : Type} [Fintype κ] [DecidableEq κ] (dW : Matrix κ κ (PowerSeries ℚ_[2]))
    (uK : PowerSeries ℚ_[2]) : Prop :=
  ∀ u : PowerSeries ℚ_[2], IsTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim u →
    central dW.det * central u = central uK

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
  {bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular}
  {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : ZInQ.Contrib.CloudB3RC53.RankCounts.MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- **The step-4 base row over the faithful pins** (named input form, tex 3940–3985,
4041–4080, 4142–4194): there are faithful start pins such that the core family at `K₀`'s guarded
data and orientation, with those pins, is regular at `t = 0` at every address, satisfies the unit
identity at every address with an unused prime, and satisfies the exact central conjunct `ctr`
(no 2-adic rescaling). Existential over the constructed pins. Definition (a `Prop`). -/
def JointBaseRowF (iwasawa : IwasawaGenerators)
    (K₀ : CoreInputsMS77GNNBV D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
    (ctr : CoreFamily6NBV D₀ kSel serre cmj milne iwasawa → Prop) : Prop :=
  ∃ pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      StartPin0F (ZInQ.Contrib.OneProof.Ms7Mx.E9.coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0),
    (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
        (F : Family)
        (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
        (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
        CorePrimRegularAtNBV (coreMS77NNBV iwasawa ({ K₀ with pins := pins } :
            CoreInputsMS77GNNBV D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)) ℓ h hadm hcf F hFa
          hc x) ∧
      (∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
        (F : Family)
        (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
        (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
        (unusedAt F x).Nonempty →
          CoreUnitAtNBV (coreMS77NNBV iwasawa ({ K₀ with pins := pins } :
            CoreInputsMS77GNNBV D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)) ℓ h hadm hcf F hFa hc x) ∧
      ctr (coreMS77NNBV iwasawa ({ K₀ with pins := pins } :
            CoreInputsMS77GNNBV D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob))

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
