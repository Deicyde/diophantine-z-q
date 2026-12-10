import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.ChainVMDischargeS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.CoreS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.AsmChainStages

/-!
# The tied core chosen at an S8 chain address

Manuscript `diophantine_zq.tex`, tex 3895–3968, 4976–4993. `chainWitnessS8` chooses the tied core
whose construction retains the stage matrices and boundary data. `chainWitnessS8_mats` compares
those stage matrices with the tree's through `stageMats_scale_facts`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.BaseZeroLimit
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Contrib.OneProof.Ms7Mx.SPW (chainTextInputsOf)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU)
open ZInQ.Manuscript.RC.SelmerComplex (Places)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} {h28 : Limits.MilneADT_I_2_8}
  (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) (J : Ms4Address.PresentationInputs (C := C) (D := D) (x := x) G)
  (M : Ms4Address.ModelData J famU) (cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ))
  {emb : PrintsArith.Qbar →ₐ[ℚ] ℂ} {κ : PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
  {print : PrintsArith.CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K
    (ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (Ecurve ℓ) C.K cp emb κ)}
  (hcf : CommonCoordinateLeaf.CompanionFact D)
  (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
  (gap : Ms4Address.ChainGap J h28 hI M cp emb κ print hcf hrk)
  (e : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ Fin (M.r 3) ⊕ Unit) (Lf : ℤ)
  [∀ s, Fintype (Places C.K ((chainTextInputsOf J).textPres.S₀ s))] (pr : E9.NoChainPrints)
  (hsplit : CommonCoordinateLeaf.StartShape.MovingPrimesSplit G.toFamily) (hPT : E6.PoitouTateH2Tail)
  (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
  (hML : MLDLevel.MilneLocalDualityPrintLevelwiseSign) (cE : ℕ)
  (hTB : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (G.r s))

/-- The tied core together with its connection to the retained stage models at a chain address. -/
def chainWitnessS8 := Classical.choose (Classical.choose_spec
  (SPW.exists_chainCoreC3_withStages hI J M cp hcf hrk gap e (fun s => ((Lf : ℤ) : StageRing s)) pr hsplit hPT hGD
    hML cE hTB)).2

/-- **The chosen tied core's stage matrices against the tree's**: its ranks are the tree's, and a
rank-cast `c` of the tree's stage matrices (`stageMatsOn A.Gs (addrCD A) A.pre.bw A.pre.μ`, i.e.
`A.pre.mats`) has the blocks `d₀, d₁, d₂` of `T`'s stage matrices (whose `zeroFun` is `T.toCore.model`),
while `T`'s start classes are `L_f` times those of `c` up to `twoAdicStage`. PROVED. -/
theorem chainWitnessS8_mats :
    let T := chainWitnessS8 hI J M cp hcf hrk gap e Lf pr hsplit hPT hGD hML cE hTB
    let A := SV2Chain.coreOf J M cp emb κ print hcf hrk gap e
    (T.toCore.m0, T.toCore.m1, T.toCore.m2) = (A.pre.m0, A.pre.m1, A.pre.m2) ∧
    ∃ c : ℕ → ChainMat LamI T.toCore.m0 T.toCore.m1 T.toCore.m2,
      HEq c (stageMatsOn A.Gs (addrCD A) A.pre.bw A.pre.μ) ∧ ∀ s,
      let K := stageMatsOn T.Gs T.cd T.bw (fun _ _ => 0) s
      K.d0 = (c s).d0 ∧ K.d1 = (c s).d1 ∧ K.d2 = (c s).d2 ∧ ∀ a, PowerSeries.constantCoeff (K.zP0 a) -
        (Lf : ℤ_[2]) * PowerSeries.constantCoeff ((c s).zP0 a) ∈ twoAdicStage s := by
  have hs := Classical.choose_spec (Classical.choose_spec
    (SPW.exists_chainCoreC3_withStages hI J M cp hcf hrk gap e (fun s => ((Lf : ℤ) : StageRing s)) pr hsplit hPT
      hGD hML cE hTB)).2
  obtain ⟨hG', hm, -, -, hcd, hbw, -⟩ := hs
  intro T A
  exact ⟨hm, stageMats_scale_facts hm hG' (addrCD A) T.cd A.pre.bw T.bw A.pre.μ Lf hcd hbw⟩

/-- The view uses the tied core's own stage matrices after retargeting. -/
theorem chainView_model_retarget {I : ChainTextInputs C D F x G} {Pc : ChainStartFT I}
    (T : ChainCoreT I Pc) (D' : RCData ℓ) (hp ht) :
    ((chainCoreRetargetS8 T.toCore D').toView hp ht).model = T.model :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.S8
