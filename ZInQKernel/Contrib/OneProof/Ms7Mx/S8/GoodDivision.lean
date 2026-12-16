import ZInQKernel.Contrib.OneProof.GoodReductionDivisionTowers
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_FitN6EREFRUGPA

namespace ZInQ.Contrib.OneProof.Ms78Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinalNBNCS8 UnitFinalNBNCS8 w6hAddrData_ofCore6RNBS8)
open ZInQ.Contrib.OneProof.Ms72Final (eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74NBNC)
open ZInQ.Contrib.OneProof.Ms76Final (bfhNonvanishing_of_waldspurgerNB)
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77NB GenusLeaves77NBF CalibrationBookPropsU4)
open ZInQ.Contrib.OneProof.Ms7Mx.EMN (CoreInputsMS77GNNBS8 coreMS77NNBS8)
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (CoreInputsMS77GQNNBS8 torsionExclusion_subset_avoidSet)
attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic

/-- The path (a) reduction of Theorem 5.3 with good-reduction division towers supplied by
Ms7Mx.G3.divTowersUnramifiedGoodOdd_at_admissible. Its manuscript leaves use this same proof in the
address data. The clearing source and its transport requirements are still premises. -/
theorem restrictedConverseGenuine_of_leavesMS78N6QEREFRUGS8PA_goodDivision (Lv : Ms77Final.GenusLeaves77NBFR)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hA : ∃ 𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5)
    (hSerre : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hlPrint : PrintsAnalytic.HoffsteinLuoTheorem)
    (hrow : PrintsAnalytic.BFHSimpleZeroW2Plus)
    (q21 : Ms7E24.MilneADT_I_2_1_p26) (q23 : Ms7E24.MilneADT_I_2_3_p26)
    (q28 : Ms7E24.MilneADT_I_2_8_p26)
    (jw : Ms7E23.JannsenWingbergThm2) (nsw : Ms7E23.TameStructureNSW752)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness)
    (p51 : Ms7E20.MilneADT_I_5_1_tc) (B : Ms7Mx.G3a.CalibrationBookPropsU4L)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail) (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (Kq : CoreInputsMS77GQNNBS8 (ThetaE.baseE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre
      (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion L₀S8
      hL₀S8 ThetaE.refE) (kSelectionGNC (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB)
      Ms7Mx.MQ.torsionExclusion) (serreSL2At_of_hSerreE hSerre) Lv.toNBF.toNB.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toNBF.toNB.toGenusLeaves.P.oddModular (hM3NB Lv.toNBF.toNB.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (swC : Ms7E6.SwitchFinalNBNCS8 Lv.toNBF.toNB.toGenusLeaves (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw)
      Kq.toMS77GN hPT B.milneLocalDuality LfS8) (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre
      (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion L₀S8
      hL₀S8 ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw)
      Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8
      (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uTilde)))
    (L : RCLeavesMS78N6RFGS8PA Lv.toNBF.toNB.toGenusLeaves hWN hW ramseyAlgebraicModel_proved
      (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality
        LfS8)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB)
        Ms7Mx.MQ.torsionExclusion (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre
        (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion L₀S8
        hL₀S8 ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw)
        Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8
        (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uTilde)) (ThetaE.pinsE
        Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre
        (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion L₀S8
        hL₀S8 ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw)
        Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8
        (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uTilde))
      (serreSL2At_of_hSerreE hSerre) (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toU4.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT
      Ms7Mx.G3.divTowersUnramifiedGoodOdd_at_admissible
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6RNBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8)
          (D := pinLstarGNC (thetaAtNBNC Lv.toNBF.toNB.toGenusLeaves (EmptyChain.coordBase6NBS8
            (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8))
              (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion
              (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre
              (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion
              L₀S8 hL₀S8 ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw
              nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8
              (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uTilde))
              hadm hSel hG) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB))
          rfl rfl hadm hcf (Ms7E6.primRegularFinal_of_switchS8 swC ℓ h δ hadm hcf hSel hG)
            (Ms7E6.unitFinalNBNC_of_coresS8 Lv.toNBF.toNB.toGenusLeaves (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw)
            Kq.toMS77GN hPT B.milneLocalDuality LfS8) (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre
            (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion
            L₀S8 hL₀S8 ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw
            nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8
            (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uTilde)) ℓ h
            δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved)
          ((Ms7Mx.CCLIQ.cclAt Kq.toMS77GN.ccl ℓ h hadm hcf).cp,
            (Ms7Mx.CCLIQ.cclAt Kq.toMS77GN.ccl ℓ h hadm hcf).emb,
            (Ms7Mx.CCLIQ.cclAt Kq.toMS77GN.ccl ℓ h hadm hcf).κ))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS78N6QEREFRUGS8PA
    Lv hWN hW hA hSerre hlPrint hrow q21 q23 q28 jw nsw rloc rglob p51 B hPT hD
    Ms7Mx.G3.divTowersUnramifiedGoodOdd_at_admissible Kq swC L

end ZInQ.Contrib.OneProof.Ms78Final
