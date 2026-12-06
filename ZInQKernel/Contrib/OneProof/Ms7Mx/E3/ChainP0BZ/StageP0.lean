import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.StageCone
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.NoChainFibre

/-!
# Rank 10, P₀: the stage map at a chain stage and its stage cone package

At a stage `s > 0`, with Kummer support `S` (`= {v ∣ 2N}` at the headline), a support step
`S ⊆ S₀` whose new places are a moving pair `w, w̄`, stage Selmer data `D` with a retained model
`st` of `selCx D`, and a quasi-isomorphism `bB` from D2's full-condition target onto the `t = 0`
fibre `selCx (fibData D)` (at P₀: the second support change followed by `b′_P₀`):

* `stageMapP0` (definition): `xFactor ≫ σ′ ≫ bB ≫ p` (the no-chain X-side factor and switch,
  then `bB`, then the projection of the fibre retract of `st`);
* `stageTP0` (definition) and **`stageMapP0_factor`** (PROVED): the stage map factors as
  `blockG ≫ (kummerModelHom ⊗ ℤ/2^s) ≫ stageTP0` (the `hf` of `ulimVec_jay_eq`);
* `stageTP0_eq` (PROVED): `stageTP0` is the stage chain followed by `bB` and the projection;
* **`stageP0`** (PROVED): the stage cone package with the two-place disk of the moving pair and
  `P.f1 = fM1 stageMapP0` (`stageCone` with `bY := bB ≫ p`).

The curve `W` is a section variable; the headline instance is `(Ecurve ℓ).baseChange C.K`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcBlock bcCx bcHom Rz)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Local
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 ZInQ.Contrib.OneProof.Ms3StageInverseD2
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (ConeHEquiv fM1)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ (xFactor blockG fibData fibBlock fibSelRetract
  stageCone)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] ZInQ.Manuscript.RC.LambdaCoef.levTop
  ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic] {hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)}
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S W hFull) (s : ℕ) (hS : S ⊆ S₀)
  {D : SelData (StageRing s)} {m0 m1 m2 : ℕ}
  (st : CMState m0 m1 m2 (selCx D) 0)
  (bB : (selCx (movDpFull K hS (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s))).toCC ⟶
    (selCx (fibData D)).toCC)

/-- **The stage map at a chain stage**: the no-chain X-side factor, D2's switch `σ′`, `bB`, and
the projection of the `t = 0` fibre retract of `st`. Kind: definition. -/
def stageMapP0 :
    GHom (bcBlock (algebraMap ℤ_[2] (Rz s))
      (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).toGCx (fibBlock st).toGCx :=
  ZInQ.Contrib.OneProof.Ms3StageMaps.GHom.ofCC
    (xFactor hP s hS ≫
      GHom.toCC (dpSw K hS (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s)) ≫
      bB ≫ GHom.toCC (fibSelRetract st).p)

/-- **The stage part of the stage map**: the reduction, the support change, the switch, `bB`
and the projection. Kind: definition. -/
def stageTP0 :
    (bcCx (Rz s) (selCx (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData S W
      hFull))).toCC ⟶ (fibBlock st).toGCx.toCC :=
  GHom.toCC (supportSourceReduction W hFull hS s) ≫
    GHom.toCC (supportMap (galoisSupportData K hS (Rz s) (LevMod K S W s) (urFactor K)
      (urFactor_spec K) (kummerCondsMod W hFull s))) ≫
    GHom.toCC (dpSw K hS (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s)) ≫
    bB ≫ GHom.toCC (fibSelRetract st).p

/-- **The stage map factors through the Kummer comparison** with stage part `stageTP0` (the
`hf` of `ulimVec_jay_eq`). Kind: PROVED. -/
theorem stageMapP0_factor :
    GHom.toCC (stageMapP0 hP s hS st bB) =
      GHom.toCC (blockG s (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)) ≫
        GHom.toCC (bcHom (Rz s) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)) ≫
          stageTP0 s hS st bB := by
  rw [stageMapP0, ZInQ.Contrib.OneProof.Ms3StageMaps.GHom.toCC_ofCC, xFactor, stageTP0]
  simp only [Category.assoc]
  rfl

/-- **`stageTP0` is the stage chain, then `bB`, then the projection.** Kind: PROVED. -/
theorem stageTP0_eq :
    stageTP0 s hS st bB =
      (GHom.toCC (supportSourceReduction W hFull hS s) ≫
        GHom.toCC (supportMap (galoisSupportData K hS (Rz s) (LevMod K S W s) (urFactor K)
          (urFactor_spec K) (kummerCondsMod W hFull s))) ≫
        GHom.toCC (dpSw K hS (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s)) ≫ bB) ≫
        GHom.toCC (fibSelRetract st).p := by
  rw [stageTP0]
  simp only [Category.assoc]

/-- **The stage cone package of the chain stage map** (disk: the moving pair, any retract of the
switch's quotient onto `twoSingCx F q 1 1`). Kind: PROVED. -/
theorem stageP0 [TopologicalSpace (Rz s)] [DiscreteTopology (Rz s)]
    [Module.Free (Rz s) (LevMod K S W s)] [Finite (LevMod K S W s)]
    [Module.Injective (Rz s) (Rz s)] [QuasiIso bB]
    (h788 : NekovarProp788ii K) (hs : 0 < s)
    (hcm : IsTotallyComplex K) (hSfin : S.Finite)
    (habove : ∀ v : HeightOneSpectrum (𝓞 K), 2 ∈ v.asIdeal → v ∈ S) (hS₀ : S₀.Finite)
    (w wb : Places K S₀) (hw : w.1 ∉ S) (hwb : wb.1 ∉ S)
    (hpair : ∀ q : NewPlaces K S S₀, q.1 = w.1 ∨ q.1 = wb.1) (hne : w.1 ≠ wb.1)
    (F : Matrix (Fin 2) (Fin 2) (Rz s)) (q : ℕ)
    (Rt : GRetract (movSw hS (Rz s) (LevMod K S W s) w wb hw hwb
      (oldΔ K hS (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s))).quotientCx
      (twoSingCx F q 1 1)) :
    ∃ P : ConeHEquiv (Rz s) (Fin 2 ⊕ Fin 2)
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d1
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d2
      (fibBlock st).d0 (fibBlock st).d1 (fibBlock st).d2,
      P.qd = ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock F (q : Rz s) 1 1 ∧
        P.f1 = fM1 (stageMapP0 hP s hS st bB) := by
  have : QuasiIso (bB ≫ GHom.toCC (fibSelRetract st).p) := by
    have := (fibSelRetract st).quasiIso_p
    infer_instance
  exact stageCone hP s h788 hS hs hcm hSfin habove hS₀ w wb hw hwb hpair hne
    (stageMapP0 hP s hS st bB) (bB ≫ GHom.toCC (fibSelRetract st).p)
    (ZInQ.Contrib.OneProof.Ms3StageMaps.GHom.toCC_ofCC _) F q Rt

end ZInQ.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ
