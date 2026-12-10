import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.StageCone
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.NoChainFibre
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPAsm
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.MovingFrob

/-!
# Rank 10, Phase 2: the stage cone package of the no-chain stage map

At a retained stage `s = n + 1` of a no-chain presentation `N` (Kummer support `S = {v ∣ 2N}`), with
a retained model `st` of `C_∅ = cx0 N s`, the stage map is the composite
`xFactor ≫ σ′ ≫ b′ ≫ p` (X-side factor; D2's switch on D1's side; the no-chain `b′`; the projection of
the `t = 0` fibre retract of `st`). **`stageP`**: its stage cone package, with the two-place disk of
the moving pair over the moving prime `r` (D2's `movingSwitch_retract_frob`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcBlock Rz fib0)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Local
open ZInQ.Manuscript.RC.CoefModules (FullTorsion ActualConj)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 ZInQ.Contrib.OneProof.Ms3StageInverseD2
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (ConeHEquiv)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] ZInQ.Manuscript.RC.LambdaCoef.levTop
  ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 Ψ)
  {hFull : ∀ n : ℕ, FullTorsion C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (2 ^ n)}
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect (placesTwoN C.K ℓ)
    ((Ecurve ℓ).baseChange C.K) hFull)
  (n : ℕ) [Fintype (Places C.K (N.S₀ (n + 1)))]
  [TopologicalSpace (Rz (n + 1))] [DiscreteTopology (Rz (n + 1))]
  [Module.Free (Rz (n + 1)) (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (n + 1))]
  [Finite (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (n + 1))]
  [Module.Injective (Rz (n + 1)) (Rz (n + 1))]
  [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K (placesTwoN C.K ℓ)
    ((Ecurve ℓ).baseChange C.K)]

/-- **The no-chain stage map**, as the composite `xFactor ≫ σ′ ≫ b′ ≫ p`. -/
def stageMap (hS : placesTwoN C.K ℓ ⊆ N.S₀ (n + 1)) {m0 m1 m2 : ℕ}
    (st : CMState m0 m1 m2 (cx0 N (n + 1)) 0) :
    GHom (bcBlock (algebraMap ℤ_[2] (Rz (n + 1)))
      (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).toGCx (fibBlock st).toGCx :=
  ZInQ.Contrib.OneProof.Ms3StageMaps.GHom.ofCC
    (xFactor hP (n + 1) hS ≫
      GHom.toCC (dpSw C.K hS (Rz (n + 1)) (LevMod C.K (placesTwoN C.K ℓ)
        ((Ecurve ℓ).baseChange C.K) (n + 1)) (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull
        (n + 1))) ≫
      GHom.toCC (BP.noChainBPrime N hFull n hS (subset_refl _)) ≫
      GHom.toCC (fibSelRetract st).p)

/-- **The stage cone package of the no-chain stage map** (disk: the moving pair over `r`). -/
theorem stageP (hS : placesTwoN C.K ℓ ⊆ N.S₀ (n + 1)) {m0 m1 m2 : ℕ}
    (st : CMState m0 m1 m2 (cx0 N (n + 1)) 0)
    (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K) (hSfin : (placesTwoN C.K ℓ).Finite)
    (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ placesTwoN C.K ℓ)
    (hS' : (N.S₀ (n + 1)).Finite)
    (w wb : Places C.K (N.S₀ (n + 1))) (hw : w.1 ∉ placesTwoN C.K ℓ)
    (hwb : wb.1 ∉ placesTwoN C.K ℓ)
    (hpair : ∀ q : NewPlaces C.K (placesTwoN C.K ℓ) (N.S₀ (n + 1)), q.1 = w.1 ∨ q.1 = wb.1)
    (hne : w.1 ≠ wb.1) [DecidableEq (Places C.K (placesTwoN C.K ℓ))]
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators) (Cc : ActualConj C.K (placesTwoN C.K ℓ))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hfix : FrobQFixes C r)
    (hpl : SplitPair Cc.κ r w.1 wb.1) :
    ∃ P : ConeHEquiv (Rz (n + 1)) (Fin 2 ⊕ Fin 2)
      (bcBlock (algebraMap ℤ_[2] (Rz (n + 1)))
        (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d0
      (bcBlock (algebraMap ℤ_[2] (Rz (n + 1)))
        (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d1
      (bcBlock (algebraMap ℤ_[2] (Rz (n + 1)))
        (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d2
      (fibBlock st).d0 (fibBlock st).d1 (fibBlock st).d2,
      P.qd = ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock
        (movFr C (n + 1) (fib0 (n + 1)) r) (r : Rz (n + 1)) 1 1 ∧
      P.f1 = ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre.fM1 (stageMap N hP n hS st) := by
  have hb : QuasiIso (GHom.toCC (BP.noChainBPrime N hFull n hS (subset_refl _)) ≫
      GHom.toCC (fibSelRetract st).p) := by
    have := BP.noChainBPrime_quasiIso N hFull n hS (subset_refl _) (subset_refl _)
    have := (fibSelRetract st).quasiIso_p
    infer_instance
  have : Finite (Rz (n + 1)) := ZInQ.Contrib.OneProof.Ms3StageInverse.finite_rz (n + 1)
  have Rt := (movingSwitch_retract_frob C (n + 1) (fib0 (n + 1)) hS w wb hw hwb
    (oldΔ C.K hS (Rz (n + 1)) (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (n + 1))
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))
    h28 hI Cc hr hr2 hfix hpl).some
  exact stageCone hP (n + 1) h788 hS (Nat.succ_pos n) hcm hSfin habove hS' w wb hw hwb hpair hne
    (stageMap N hP n hS st)
    (GHom.toCC (BP.noChainBPrime N hFull n hS (subset_refl _)) ≫ GHom.toCC (fibSelRetract st).p)
    (ZInQ.Contrib.OneProof.Ms3StageMaps.GHom.toCC_ofCC _) _ r Rt

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
