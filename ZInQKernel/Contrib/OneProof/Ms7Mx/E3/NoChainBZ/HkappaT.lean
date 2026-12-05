import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.StageP
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPK
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.JayLimit

/-!
# Rank 10: the stage part `T` of the no-chain stage map

At a retained stage `s = n + 1` of a no-chain presentation (Kummer support `S = {v ∣ 2N}`), the
stage map `stageMap = xFactor ≫ σ′ ≫ b′ ≫ p` factors as `blockG ≫ (kummerModelHom ⊗ ℤ/2^s) ≫ T`
with `T := bpkChain ≫ p` (the stage chain of the Kummer cycle through `b′`, then the projection of
the `t = 0` fibre retract):

* `stageT` (definition) and **`stageMap_factor`** (PROVED): the input `hf` of `ulimVec_jay_eq`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcBlock bcCx bcHom Rz fib0)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 ZInQ.Contrib.OneProof.Ms3StageInverseD2
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] ZInQ.Manuscript.RC.LambdaCoef.levTop
  ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 G.toFamily)
  (n : ℕ) [Fintype (Places C.K (N.S₀ (n + 1)))]
  {hFull : ∀ k : ℕ, FullTorsion C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (2 ^ k)}
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect (placesTwoN C.K ℓ)
    ((Ecurve ℓ).baseChange C.K) hFull)

/-- **The stage part of the no-chain stage map**: the reduction, the support change, D2's switch
`σ′`, the no-chain `b′`, then the projection of the `t = 0` fibre retract of the retained model
`st`. On elements it is the stage chain `bpkChain` followed by the projection (`stageT_f_one`).
Kind: definition. -/
def stageT (hS : placesTwoN C.K ℓ ⊆ N.S₀ (n + 1)) {m0 m1 m2 : ℕ}
    (st : CMState m0 m1 m2 (cx0 N (n + 1)) 0) :
    (bcCx (Rz (n + 1)) (selCx (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData
      (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull))).toCC ⟶ (fibBlock st).toGCx.toCC :=
  GHom.toCC (supportSourceReduction ((Ecurve ℓ).baseChange C.K) hFull hS (n + 1)) ≫
    GHom.toCC (supportMap (galoisSupportData C.K hS (Rz (n + 1))
      (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (n + 1)) (urFactor C.K)
      (urFactor_spec C.K) (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))) ≫
    GHom.toCC (dpSw C.K hS (Rz (n + 1)) (LevMod C.K (placesTwoN C.K ℓ)
      ((Ecurve ℓ).baseChange C.K) (n + 1)) (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull
      (n + 1))) ≫
    GHom.toCC (BP.noChainBPrime N hFull n hS (subset_refl _)) ≫
    GHom.toCC (fibSelRetract st).p

/-- **The no-chain stage map factors through the Kummer comparison** with stage part `stageT`
(componentwise; the two sides agree definitionally after `toCC_ofCC`). This is the `hf` input of
`ulimVec_jay_eq`.
Kind: PROVED. -/
theorem stageMap_factor (hS : placesTwoN C.K ℓ ⊆ N.S₀ (n + 1)) {m0 m1 m2 : ℕ}
    (st : CMState m0 m1 m2 (cx0 N (n + 1)) 0) :
    GHom.toCC (stageMap N hP n hS st) =
      GHom.toCC (blockG (n + 1) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)) ≫
        GHom.toCC (bcHom (Rz (n + 1)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)) ≫
          stageT N n hS st := by
  rw [stageMap, ZInQ.Contrib.OneProof.Ms3StageMaps.GHom.toCC_ofCC, xFactor, stageT]
  simp only [Category.assoc]
  rfl

/-- **The stage chain as a composite of cochain maps** (`toCC_comp'`). Kind: PROVED. -/
theorem bpkChain_toCC (hS : placesTwoN C.K ℓ ⊆ N.S₀ (n + 1)) :
    GHom.toCC (BP.bpkChain N hFull n hS (subset_refl _)) =
      GHom.toCC (supportSourceReduction ((Ecurve ℓ).baseChange C.K) hFull hS (n + 1)) ≫
        GHom.toCC (supportMap (galoisSupportData C.K hS (Rz (n + 1))
          (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (n + 1)) (urFactor C.K)
          (urFactor_spec C.K) (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))) ≫
        GHom.toCC (dpSw C.K hS (Rz (n + 1)) (LevMod C.K (placesTwoN C.K ℓ)
          ((Ecurve ℓ).baseChange C.K) (n + 1)) (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull
          (n + 1))) ≫
        GHom.toCC (BP.noChainBPrime N hFull n hS (subset_refl _)) := by
  unfold BP.bpkChain
  erw [ZInQ.Contrib.OneProof.Ms7Mx.Shared.toCC_comp', ZInQ.Contrib.OneProof.Ms7Mx.Shared.toCC_comp',
    ZInQ.Contrib.OneProof.Ms7Mx.Shared.toCC_comp']
  simp only [Category.assoc]
  rfl

/-- **`stageT` is the stage chain followed by the retract projection.** Kind: PROVED. -/
theorem stageT_eq (hS : placesTwoN C.K ℓ ⊆ N.S₀ (n + 1)) {m0 m1 m2 : ℕ}
    (st : CMState m0 m1 m2 (cx0 N (n + 1)) 0) :
    stageT N n hS st =
      GHom.toCC (BP.bpkChain N hFull n hS (subset_refl _)) ≫ GHom.toCC (fibSelRetract st).p := by
  rw [bpkChain_toCC, stageT]
  simp only [Category.assoc]

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
