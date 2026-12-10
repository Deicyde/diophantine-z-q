import ZInQKernel.Contrib.OneProof.Ms78Final.LeavesN6RFG
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_LeavesN6RGPA
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_LeavesN6RFPA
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
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrDataS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Layer.All
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_LeavesN6RFGPA
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms7Mx_G6_C_Ms7Mx_G5_C_Ms7Mx_MQ_RepPostGPAR10

/-! PAR10 copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_LeavesN6RFGPA` (generated): its declarations with the members
named below renamed with the suffix `PAR10`, the rep-free leaves over the PA edition. -/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms78Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels KSplitSeed)
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevelNB neZero_levelNB isElliptic_EcurveZ)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB genusOddInstance_of_leavesNBNC)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E7
open ZInQ.Contrib.OneProof.Ms71Final (ModularGaloisLeavesE)
open ZInQ.Contrib.OneProof.Ms74Final
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Manuscript.RC.Ms2Constituents
open ZInQ.Contrib.OneProof.Ms75Final
/-- **The leaves of Theorem 5.3, edition MS7.7, second part, over the genus leaves with
Shimura's rows at their consumed instances and Serre's theorem at the curves `E_ℓ`** (definition,
data): the core fields and the post leaves `MQ.PostLeavesMS75MFPNBNCGS8PAR10` (the post leaves of the
PA edition without `rep`), read at `⟨EisensteinWt2.eisensteinBasisWt2_proved⟩`. -/
structure RCLeavesMS78N6RFGS8PAR10 (Lv : GenusLeavesNB) (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamGNBNC Lv D₀ C₀ T) (pins : SetupPins74NBNC Lv D₀ C₀ T Θ)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness) (p51 : Ms7E20.MilneADT_I_5_1_tc)
    (B : CalibrationBookProps) (hES : EichlerShimuraReduction)
    (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionGNC C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      ZInQ.Contrib.OneProof.Ms7Mx.S8.W6hAddrDataS8
        ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionGNC C₀ T) ℓ h δ)) : Type 1
    extends RCLeavesMS78N6RFCoreS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob
      p51 B hES hD hPT hDT addrF where
  /-- the narrowed post leaves over the slot, with the per-address calibration inputs asked
  directly, Milne's identity at the finiteness of Ш and the restored leaf at the canonical package
  data, and the row references of the odd App F leaves -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h) (δ : ℤ),
    IsLeast (AppGEndpoints.DepthSet
      ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).stages
      ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).aθ
        θ Dd))
      (oddI_canonPNBNC Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
        ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik))) δ →
    ∀ (hodd : ¬ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf
        ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ))
      (hA : Nonempty (SelectionNC (C₀ ℓ hadm.1) (oldSupport ℓ) (T ℓ h) h))
      (hkA : ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).kfin =
        (Classical.choice hA).k)
      (hS : finalSupport ℓ (oldSupport ℓ) (T ℓ h) h (Classical.choice hA).k ⊆
        supportOfK (kSelectionGNC C₀ T) ℓ h),
      Nonempty (Ms7Mx.MQ.PostLeavesMS75MFPNBNCGS8PAR10
        ((⟨ZInQ.Contrib.EisensteinWt2.eisensteinBasisWt2_proved⟩ : ModularGaloisLeavesER78).toE hD).toMGL
        hadm hodd hS2N c
        (oddStagedWithChoicesNC δ (odd2_oddPNBNC Lv.P (hM3NB Lv) Lv.shimuraEmbeddings
          Lv.carayolEulerFactors Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik)))
        (odd2_odd_BPNBNC Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
          (Θ ℓ h hadm hSel hG) hadm hSel
          ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik)
          (hB74NBNC (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)))
        (Classical.choice hA) hkA hS (hM3NB Lv) hadm Lv.P serre Lv.cmJ milne iwasawa
        (Ms7MW.mordellWeilNumberFieldPrint_of_weil hWeil)
        (Ms7Mx.RSV.riPrintsM_of_book B (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
          milne h23 hlcd rloc rglob) hES
        (Ms7E12.kummerCorankOneGlue_of_mordellWeil
          (Ms7MW.mordellWeilNumberFieldPrint_of_weil hWeil)) B
        (addrF ℓ h δ hadm
          (idx_companionFactK_of_leafNBNC (kSel := kSelectionGNC C₀ T) (D₀ := D₀) (hM3NB Lv) hadm
            (C₀ ℓ hadm.1) (pinLstarG_LstarNC _ C₀ hadm.1 h) hodd c)
          hSel hG hodd hS2N c) (hDT ℓ hadm)) ∧
      Nonempty (Ms3OddAppFLeavesE7RNBNC (P := Lv.P) (hM := hM3NB Lv) (kSpecMGNBNC Lv.P C₀ T)
        (Θ ℓ h hadm hSel hG) hadm hSel ((rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik)
        (hB74NBNC (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)) hodd hadm.1 c
        (selOdd3PNBNC Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm hG))

/-- **The chain slot input at the leaf parameters** (`abbrev`, `Prop`; it reads only the
parameters of `L`'s type): `S8.Item4.ChainViewModels` at the package of every address `addrF`.
Discharged inside the headline. -/
abbrev RCLeavesMS78N6RFGS8PAR10.ChainHyp {Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
    B hES hD hPT hDT addrF} (_L : RCLeavesMS78N6RFGS8PAR10 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa
      h23 hlcd rloc rglob p51 B hES hD hPT hDT addrF) : Prop :=
  ∀ ℓ hadm hSel h hG δ hodd hS2N c, letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
      (kSelectionGNC C₀ T) ℓ h δ) (postSupport3_six hadm.1)
    ZInQ.Contrib.OneProof.Ms7Mx.S8.Item4.ChainViewModels (ZInQ.Contrib.OneProof.Ms7Mx.S8.w6hPkgS8
      (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm (frobTrace3 hES ℓ) milne iwasawa
      (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSelectionGNC C₀ T) ℓ h δ)
      (addrF ℓ h δ hadm (idx_companionFactK_of_leafNBNC (kSel := kSelectionGNC C₀ T) (D₀ := D₀) (hM3NB Lv)
        hadm (C₀ ℓ hadm.1) (pinLstarG_LstarNC _ C₀ hadm.1 h) hodd c) hSel hG hodd hS2N c))

/-- **The no-chain slot input at the leaf parameters** (`abbrev`, `Prop`): as `ChainHyp`, with
`S8.Item4.NoChainViewModels`. Discharged inside the headline. -/
abbrev RCLeavesMS78N6RFGS8PAR10.NoChainHyp {Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob
    p51 B hES hD hPT hDT addrF} (_L : RCLeavesMS78N6RFGS8PAR10 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa
      h23 hlcd rloc rglob p51 B hES hD hPT hDT addrF) : Prop :=
  ∀ ℓ hadm hSel h hG δ hodd hS2N c, letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
      (kSelectionGNC C₀ T) ℓ h δ) (postSupport3_six hadm.1)
    ZInQ.Contrib.OneProof.Ms7Mx.S8.Item4.NoChainViewModels (ZInQ.Contrib.OneProof.Ms7Mx.S8.w6hPkgS8
      (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm (frobTrace3 hES ℓ) milne iwasawa
      (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSelectionGNC C₀ T) ℓ h δ)
      (addrF ℓ h δ hadm (idx_companionFactK_of_leafNBNC (kSel := kSelectionGNC C₀ T) (D₀ := D₀) (hM3NB Lv)
        hadm (C₀ ℓ hadm.1) (pinLstarG_LstarNC _ C₀ hadm.1 h) hodd c) hSel hG hodd hS2N c))

/-- **The PA leaves from the rep-free ones** (definition): every post leaf through
`MQ.PostLeavesMS75MFPNBNCGS8PAR10.toPA` with the two slot inputs, every other field copied. -/
def RCLeavesMS78N6RFGS8PAR10.toPA {Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES
    hD hPT hDT addrF} (L : RCLeavesMS78N6RFGS8PAR10 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd
      rloc rglob p51 B hES hD hPT hDT addrF) (hch : L.ChainHyp) (hnc : L.NoChainHyp) :
    RCLeavesMS78N6RFGS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES hD
      hPT hDT addrF :=
  { L with post := fun ℓ hadm hSel h hG δ hmin hodd hS2N c hA hkA hS =>
      ⟨(L.post ℓ hadm hSel h hG δ hmin hodd hS2N c hA hkA hS).1.map
        (·.toPA (hch ℓ hadm hSel h hG δ hodd hS2N c) (hnc ℓ hadm hSel h hG δ hodd hS2N c)),
        (L.post ℓ hadm hSel h hG δ hmin hodd hS2N c hA hkA hS).2⟩ }

/-- **The rep-free leaves from the PA ones** (definition): `rep` forgotten in every post leaf. -/
def RCLeavesMS78N6RFGS8PA.toPAR10 {Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES
    hD hPT hDT addrF} (L : RCLeavesMS78N6RFGS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd
      rloc rglob p51 B hES hD hPT hDT addrF) :
    RCLeavesMS78N6RFGS8PAR10 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES hD
      hPT hDT addrF :=
  { L with post := fun ℓ hadm hSel h hG δ hmin hodd hS2N c hA hkA hS =>
      ⟨(L.post ℓ hadm hSel h hG δ hmin hodd hS2N c hA hkA hS).1.map (·.toPAR10),
        (L.post ℓ hadm hSel h hG δ hmin hodd hS2N c hA hkA hS).2⟩ }

/-- **Non-vacuity (kit rule 15)**: the rep-free leaves are inhabited wherever the PA leaves are
(`RCLeavesMS78N6RFGS8PA.toPAR10`). PROVED. -/
theorem RCLeavesMS78N6RFGS8PAR10.nonempty_of {Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob
    p51 B hES hD hPT hDT addrF} (hL : Nonempty (RCLeavesMS78N6RFGS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne
      iwasawa h23 hlcd rloc rglob p51 B hES hD hPT hDT addrF)) :
    Nonempty (RCLeavesMS78N6RFGS8PAR10 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :=
  hL.map RCLeavesMS78N6RFGS8PA.toPAR10

end ZInQ.Contrib.OneProof.Ms78Final
