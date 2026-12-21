import ZInQKernel.Contrib.OneProof.Ms78Final.TheoremN2
import ZInQKernel.Contrib.OneProof.Ms7Mx.EMN.Producer

/-!
# Theorem 5.3, edition MS7.7, second part, at the instances read, with the empty-support models
PROVED

The theorem `Ms78Final.restrictedConverseGenuine_of_leavesMS78N2` with the core inputs
`EMN.CoreInputsMS77GN` (no `EM`) and the core family `EMN.coreMS77N` (the empty-support models
of `C_∅` PROVED on a set in the ultrafilter, tex 4391–4406, 4444–4445) in place of
`CCLIQ.CoreInputsMS77G` and `CCLIQ.coreMS77`; every other binder and the conclusion verbatim.

* **`restrictedConverseGenuine_of_leavesMS78N2E`** (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms78Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinal UnitFinal w6hAddrData_ofCore6R)
open ZInQ.Contrib.OneProof.Ms72Final (eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74)
open ZInQ.Contrib.OneProof.Ms76Final (bfhNonvanishing_of_waldspurger)
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77 CalibrationBookPropsU4)
open ZInQ.Contrib.OneProof.Ms7Mx.EMN (CoreInputsMS77GN coreMS77N)

/-- **Theorem 5.3, edition MS7.7, second part, at the instances read, with the empty-support
models PROVED** (PROVED): `restrictedConverseGenuine_of_leavesMS78N2` at the core inputs
`CoreInputsMS77GN` (the fields of `CCLIQ.CoreInputsMS77G` without `EM`) and the core family
`coreMS77N`; the assembly is the same (`restrictedConverseGenuine_of_leavesMS78N2gen`, generic in
the core family). -/
theorem restrictedConverseGenuine_of_leavesMS78N2E (Lv : GenusLeaves77)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hA : ∃ 𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (q21 : Ms7E24.MilneADT_I_2_1_p26) (q23 : Ms7E24.MilneADT_I_2_3_p26)
    (q28 : Ms7E24.MilneADT_I_2_8_p26)
    (jw : Ms7E23.JannsenWingbergThm2) (nsw : Ms7E23.TameStructureNSW752)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness)
    (p51 : Ms7E20.MilneADT_I_5_1_tc) (B : CalibrationBookPropsU4)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail) (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (K : CoreInputsMS77GN D₀ (kSelectionG C₀ T) serre Lv.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toGenusLeaves.P.bcdt (hM3 Lv.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv.toGenusLeaves (EmptyChain.coordBase6
        (coreMS77N (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T) C₀ T ℓ h).withHstar h))
    (hP : PrimRegularFinal Lv.toGenusLeaves (coreMS77N (Ms7E23.iwasawa_of_JW jw nsw) K) Θ)
    (hε : UnitFinal Lv.toGenusLeaves (coreMS77N (Ms7E23.iwasawa_of_JW jw nsw) K) Θ)
    (pins : SetupPins74 Lv.toGenusLeaves
      (EmptyChain.coordBase6 (coreMS77N (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS78N2 Lv.toGenusLeaves hWN hW hR
      (EmptyChain.coordBase6 (coreMS77N (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ pins
      serre (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R (coreMS77N (Ms7E23.iwasawa_of_JW jw nsw) K)
          (D := pinLstarG (thetaAt Lv.toGenusLeaves (EmptyChain.coordBase6
            (coreMS77N (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved))) :
    RestrictedConverseGenuine :=
  hA.elim fun 𝒜 h𝒜 =>
    restrictedConverseGenuine_of_leavesMS78N2gen Lv.toGenusLeaves
      (bfhNonvanishing_of_waldspurger Lv.toGenusLeaves 𝒜 h𝒜.2 h𝒜.1) hWN hW hR
      (EmptyChain.coordBase6 (coreMS77N (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ pins hTa serre
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT _ L

end ZInQ.Contrib.OneProof.Ms78Final
