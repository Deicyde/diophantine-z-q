import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.RepPost

/-!
# The post leaves with the valuation of the fixed multiplier as a parameter

Manuscript `diophantine_zq.tex`: the fixed multiplier `L` (tex 3071–3075) is one multiplier for
the base datum, the eq35 inputs and the post leaves; its `2`-adic valuation `vL` enters the post
leaves' calibration inputs (tex 3987–4141, 4061–4064).

* `PostLeavesMS75MFL` (definition, data): the binders and fields of `PostLeavesMS75MFP` with `vL`
  and `hvL : 0 ≤ vL` binders instead of fields, so that the leaves can set them to the valuation of
  the base datum's multiplier (`vLOf`, file `Ms7Mx/MQ/VL.lean`);
* **`PostLeavesMS75MFL.toMFP`** (definition): the post leaves `PostLeavesMS75MFP`, `vL` and `hvL`
  from the binders, every other field copied; **`PostLeavesMS75MFP.toL`** (definition) and
  **`PostLeavesMS75MFP.toL_toMFP`** (PROVED, `rfl`): back, and the round trip.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Final
open ZInQ.Contrib.OneProof.Ms7Mx.CalN
open ZInQ.Contrib.OneProof.Ms7Mx.RSV (RIPrintsM)

section PostL

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h δ : ℤ}

/-- **The post leaves with the valuation of the fixed multiplier as a binder** (definition,
data): the binders and fields of `PostLeavesMS75MFP`, with `vL` and `hvL` binders instead of
fields. -/
structure PostLeavesMS75MFL (mgl : ModularGaloisLeaves) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger)
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) (hMW : MordellWeilNumberFieldPrint)
    (riPrints : RIPrintsM) (hES : EichlerShimuraReduction)
    (hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue) (B : CalibrationBookProps)
    (addr : letI := pkg2_elliptic hℓ
      letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
      W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 D kSel ℓ h δ))
    (hDT : letI := pkg2_elliptic hℓ
      DivTowersAll ℓ)
    (vL : ℤ) (hvL : 0 ≤ vL) :
    Type 1 where
  /-- as in `PostLeavesMS75MFP` (Lemma 9.7, Proposition 9.8, tex 5208–5645) -/
  clrIn : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    ∃ dK hK tK : ℕ, Ms7Mx.E3.ClearingInputsE3
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (cEE serre cmj hℓ) dK hK tK
  /-- as in `PostLeavesMS75MFP` (tex 4330–4376) -/
  rep : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    BaseZeroLeafE9MxP
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
      (companionFactSeven_of_companionLeaf companion hodd)
      (Ms7Mx.Small.levelSupport3_of_modularNewform hM) hadm hDT
  /-- as in `PostLeavesMS75MFP` (Proposition 9.6, tex 4976–5199) -/
  sw : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    SwitchInputsMS7
      (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
        (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr)
  /-- as in `PostLeavesMS75MFP` (tex 3987–4141), at the binder `vL` -/
  cal : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    ∀ Co Ce : ℤ, ∀ F : Family,
      ∀ hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F,
      ∀ x : Addr F.b, ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x *
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) 0,
        Nonempty (Ms6AddressInputsF
          (w6hPkgE (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ
            (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) addr) B
          (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion
            hodd))
          vL (cEE serre cmj hℓ) (cal2_hN hM hadm)
          (w6hPkgE_movingTraceBound (cal2_hN hM hadm)) w6hPkgE_presentations hℓ Pr hK1 hMW
          hF x h1 h0)

variable {mgl : ModularGaloisLeaves} {hℓ : 0 < ℓ}
  {hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit}
  {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
    p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S}
  {companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ)}
  {J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ)}
  {hJB : supportOfK kSel ℓ h ⊆ J.B} {C₀ : CentralNormalization (Ecurve ℓ)}
  {Sold Tr : Finset ℕ} {hstar : ℤ} {A : Selection C₀ Sold Tr hstar}
  {hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k}
  {hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h}
  {hM : ModularNewform} {hadm : Adm ℓ} {Pr : Prints} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {hMW : MordellWeilNumberFieldPrint}
  {riPrints : RIPrintsM} {hES : EichlerShimuraReduction}
  {hK1 : ZInQ.Manuscript.RC.KummerCorankOneGlue} {B : CalibrationBookProps}
  {addr : letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hℓ)
    W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
      milne iwasawa (postSupport3 D kSel ℓ h δ)}
  {hDT : letI := pkg2_elliptic hℓ
    DivTowersAll ℓ}

/-- **The post leaves `PostLeavesMS75MFP` from the new ones** (definition): `vL` and `hvL` from
the binders, every other field copied. -/
def PostLeavesMS75MFL.toMFP {vL : ℤ} {hvL : 0 ≤ vL}
    (p : PostLeavesMS75MFL mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr hDT vL hvL) :
    PostLeavesMS75MFP mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr hDT where
  clrIn := p.clrIn
  rep := p.rep
  sw := p.sw
  vL := vL
  hvL := hvL
  cal := p.cal

/-- **The post leaves `PostLeavesMS75MFP` give the new ones** at their own `vL` (definition). -/
def PostLeavesMS75MFP.toL
    (p : PostLeavesMS75MFP mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr hDT) :
    PostLeavesMS75MFL mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr hDT p.vL p.hvL where
  clrIn := p.clrIn
  rep := p.rep
  sw := p.sw
  cal := p.cal

/-- **Fit**: the round trip is the identity. Kind: PROVED. -/
theorem PostLeavesMS75MFP.toL_toMFP
    (p : PostLeavesMS75MFP mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr hDT) :
    p.toL.toMFP = p :=
  rfl

/-- **Fit**: the new post leaves have the binder's `vL`. Kind: PROVED. -/
theorem PostLeavesMS75MFL.toMFP_vL {vL : ℤ} {hvL : 0 ≤ vL}
    (p : PostLeavesMS75MFL mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr hDT vL hvL) :
    p.toMFP.vL = vL :=
  rfl

end PostL

end ZInQ.Contrib.OneProof.Ms7Mx.MQ
