import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.RowTorsion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms74Final_Rows

/-! At the theta setup's multiplier the geometric row inputs suffice.
Both torsion fields of the odd rows are supplied by the same two-prime bound
(tex 8274–8297). -/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open ZInQ.Manuscript.RC.Ms2ThetaRows
open PMWire PMGeometry PreparedParam ThetaBound MsThetaCM O7Actual O7Assemble O7Orbits O7Residual
  ThetaClose AtkinPin PicardFibers Eichler Adelic ThetaJoin
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC)

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ZInQ.Contrib.OneProof.Ms74Final

open Ms7Mx.BCNB (PrintsNB ModularNewformOdd)
open ThetaE (thetaMult goodPair goodPair_spec killsTranslation_thetaMult)
open OddStagedLeaf (multiplierKillsNativeTorsion_Ecurve)

/-- Construct the odd-row input at the built multiplier from the stage
geometry, Hecke detection, and reference diagrams. -/
def OddRowLeaves74NBNC.ofThetaMult
    {P : PrintsNB} {hM : ModularNewformOdd} {ℓ : ℕ} {W : WData ℓ} (hadm : Adm ℓ)
    (Θ : ThetaSetupNC W) (hr : ∃ c : ℚ, (c : ℂ) = Θ.I.κ)
    (sel : ∀ D, W.prepared D → (Θ.I.selG D).isSome)
    (tame : @TameExclusionNC ℓ W Θ.I Θ.L Θ.s (neZero_levelNB P hadm))
    (stage : letI := neZero_levelNB P hadm
      ∀ i, StageLeavesAtNC Θ.s tame i)
    (detect : letI := neZero_newformLevelNB P hadm
      letI := neZero_levelNB P hadm
      letI := isElliptic_EcurveZ hadm.1
      HeckeRowsDetectNC Θ.s hr tame stage)
    (refs : letI := neZero_newformLevelNB P hadm
      letI := neZero_levelNB P hadm
      letI := isElliptic_EcurveZ hadm.1
      ∀ i D (hD : W.admissible i D),
        RowReferenceCoreNC Θ.I Θ.s (consumerNewformNBNC Θ.I hM) hr
          (scaleπNC Θ.I hr) (scaleQNC Θ.I hr) (scale_anNC Θ.I hr)
          (levelPos (ℓ := ℓ)) (hcopAtNBNC Θ.s P hM hadm) (discAtNC Θ.s) (hmAtNC Θ.I)
          (fun i => (stage i).jetchevKane) (fun i => (stage i).operatorComparison)
          (rowsNC Θ.s hr tame stage)
          (relations74NC Θ.s hr tame stage (w5g_goodOffNB hM hadm) detect) sel i D hD)
    (L₀ : ℕ → ℤ → ℕ) (h : ℤ) (hpos : 0 < L₀ ℓ h) (hL : Θ.L = thetaMult L₀ h hadm.1) :
    OddRowLeaves74NBNC P hM hadm Θ hr sel tame := by
  letI := neZero_newformLevelNB P hadm
  letI := neZero_levelNB P hadm
  letI := isElliptic_EcurveZ hadm.1
  refine ⟨⟨stage, detect, ?_, refs⟩, ?_⟩
  · intro i
    let G := rowsNC Θ.s hr tame stage i
    exact Eq.mp (congrArg G.KillsTranslation hL.symm) (killsTranslation_thetaMult G L₀ h hadm.1)
  · rw [hL]
    obtain ⟨hp, hq, hpq, hpΔ, hqΔ⟩ := goodPair_spec hadm.1
    letI : Fact (goodPair hadm.1).1.Prime := ⟨hp⟩
    letI : Fact (goodPair hadm.1).2.Prime := ⟨hq⟩
    exact multiplierKillsNativeTorsion_Ecurve Θ.I.f Θ.I.Lat Θ.I.κ W.hstar hpq hpΔ hqΔ
      (L₀ ℓ h) hpos

end ZInQ.Contrib.OneProof.Ms74Final
