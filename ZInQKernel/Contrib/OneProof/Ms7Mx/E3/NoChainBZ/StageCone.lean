import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.XSide
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.SquareStage
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.BridgeFull

/-!
# Rank 10, Phase 2: the stage cone package of the no-chain stage map

At stage `s`, a chain map `f` from the block model of `C_K mod 2^s` to a block complex `By` that
factors as `xFactor ≫ σ′ ≫ b` (X-side factor, D2's switch `σ′ = dpSw` on D1's side, a
quasi-isomorphism `b` onto `By`) has the cone package with the two-place disk of the moving pair:
`stageCone` feeds `coneHEquiv_of_square_twoSing` with D2's square (`movBridge`, `fullBridge`,
`movSquare`) and any retract of the genuine switch's quotient onto `twoSingCx F q 1 1` (D2's
`movingSwitch_retract_frob`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock Rz)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Local
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 ZInQ.Contrib.OneProof.Ms3StageInverseD2
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (ConeHEquiv)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] ZInQ.Manuscript.RC.LambdaCoef.levTop
  ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev

variable {K : Type} [Field K] [NumberField K] {S S' : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic] {hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)}
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S W hFull) (s : ℕ)
  [TopologicalSpace (Rz s)] [DiscreteTopology (Rz s)] [Module.Free (Rz s) (LevMod K S W s)]
  [Finite (LevMod K S W s)] [Module.Injective (Rz s) (Rz s)]

/-- **The stage cone package of a stage map factoring through the switch on D1's side.** -/
theorem stageCone (h788 : NekovarProp788ii K) (hS : S ⊆ S') (hs : 0 < s)
    (hcm : IsTotallyComplex K) (hSfin : S.Finite)
    (habove : ∀ v : HeightOneSpectrum (𝓞 K), 2 ∈ v.asIdeal → v ∈ S) (hS' : S'.Finite)
    (w wb : Places K S') (hw : w.1 ∉ S) (hwb : wb.1 ∉ S)
    (hpair : ∀ q : NewPlaces K S S', q.1 = w.1 ∨ q.1 = wb.1) (hne : w.1 ≠ wb.1)
    {By : BlockComplex (Rz s)}
    (f : GHom (bcBlock (algebraMap ℤ_[2] (Rz s))
      (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).toGCx By.toGCx)
    (bY : (selCx (movDpFull K hS (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s))).toCC ⟶
      By.toGCx.toCC) [QuasiIso bY]
    (hf : GHom.toCC f = xFactor hP s hS ≫
      GHom.toCC (dpSw K hS (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s)) ≫ bY)
    (F : Matrix (Fin 2) (Fin 2) (Rz s)) (q : ℕ)
    (Rt : GRetract (movSw hS (Rz s) (LevMod K S W s) w wb hw hwb
      (oldΔ K hS (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s))).quotientCx
      (twoSingCx F q 1 1)) :
    ∃ P : ConeHEquiv (Rz s) (Fin 2 ⊕ Fin 2)
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d1
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d2
      By.d0 By.d1 By.d2,
      P.qd = ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock F (q : Rz s) 1 1 ∧
        P.f1 = ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre.fM1 f := by
  have := xFactor_quasiIso hP s h788 hS hs hcm hSfin habove hS'
  have hb : QuasiIso (GHom.toCC (movBridge K hS (Rz s) (LevMod K S W s) w wb hw hwb hpair hne
      (kummerCondsMod W hFull s))) :=
    movBridge_quasiIso K hS (Rz s) (LevMod K S W s) w wb hw hwb hpair hne
      (kummerCondsMod W hFull s)
  have hbf : IsIso (GHom.toCC (fullBridge K hS (Rz s) (LevMod K S W s) w wb hw hwb hpair hne
      (kummerCondsMod W hFull s))) :=
    fullBridge_isIso K hS (Rz s) (LevMod K S W s) w wb hw hwb hpair hne
      (kummerCondsMod W hFull s)
  have hsq := toCC_square
    (dpSw K hS (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s))
    (movBridge K hS (Rz s) (LevMod K S W s) w wb hw hwb hpair hne (kummerCondsMod W hFull s))
    (fullBridge K hS (Rz s) (LevMod K S W s) w wb hw hwb hpair hne (kummerCondsMod W hFull s))
    (movSw hS (Rz s) (LevMod K S W s) w wb hw hwb
      (oldΔ K hS (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s))).i
    (movSquare K hS (Rz s) (LevMod K S W s) w wb hw hwb hpair hne (kummerCondsMod W hFull s))
  exact coneHEquiv_of_square_twoSing f (xFactor hP s hS)
    (GHom.toCC (dpSw K hS (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s))) bY hf
    (movSw hS (Rz s) (LevMod K S W s) w wb hw hwb
      (oldΔ K hS (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s)))
    (GHom.toCC (movBridge K hS (Rz s) (LevMod K S W s) w wb hw hwb hpair hne
      (kummerCondsMod W hFull s)))
    (GHom.toCC (fullBridge K hS (Rz s) (LevMod K S W s) w wb hw hwb hpair hne
      (kummerCondsMod W hFull s)))
    hsq F q 1 1 Rt

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
