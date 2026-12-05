import ZInQKernel.Contrib.OneProof.R10Stages.Stages
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreJCycle

/-!
# The Kummer cycle `j_{t+1}(b₁)` of a point on the fibre cone of `C_∅`

Manuscript `diophantine_zq.tex`, display (4.5) in the fibre `t = 0` (tex 3895–3925, 3912–3916),
with the old local conditions of `C_∅` (tex 2743–2760, 3470–3498: Kummer above `2N`, full at the
other places of `S₀`), at an address with no unused prime (tex 4150: no chain place).

The proof of `Ms2Heegner.exists_jCycle` over the no-chain presentation: for `P ∈ E(K)`, a
division point `2^{t+1} Q = P` in `E(K_{S₀})` and the lift `c = ncJLift` of the Kummer cocycle
`g ↦ g Q − Q` to the stage global cochains,

* `d c ∈ t C²` (`ncJLift_d_mem`);
* at a place above `2N` the restriction of `c` is a Kummer cocycle plus a coboundary
  (`ncJLift_res_kummer`, `exists_kummer_decomp`); at the other places the full condition;

hence `(1 ⊗ c, 1 ⊗ u, 1 ⊗ ℓ)` is a cycle of the fibre cone (`selBc_cycle_of_mod`), and the class of
`1 ⊗ c` is the Kummer class of `P` (`ncFibCls_jLift`).

* **`ncExists_jCycle`** (PROVED, for `h_x = 1`); **`ncJCycleOf`** (definition): an `NcJCycle` of
  every point (the non-vacuity of `NcJCycle`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0 placeE famXE famEUE cx0
  NoChainE2Inputs)
open ZInQ.Manuscript.RC.KummerMaps (oneTmul oneTmul_apply kummerIotaS isElliptic_localTwist
  ne_zero_of_sqrt localTwist)
open scoped Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {N : NoChainPres C D F x G.toFamily}

omit [(Ecurve ℓ).IsElliptic] in
/-- `E(K) → E(K_{S₀}) → E(K_{S₀})` along `S₀ ⊆ S₀` is `E(K) → E(K_{S₀})`. PROVED. -/
theorem ncPtMap_inclK (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) :
    ptMap (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K)
        (inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt) =
      inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt := by
  change WeierstrassCurve.Affine.Point.map (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
      (ksIncl (Set.Subset.refl (N.S₀ (t + 1)))) (WeierstrassCurve.Affine.Point.map
        (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
        (Algebra.ofId C.K (KS C.K (N.S₀ (t + 1)))) Pt) =
    WeierstrassCurve.Affine.Point.map (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
      (Algebra.ofId C.K (KS C.K (N.S₀ (t + 1)))) Pt
  have e1 := WeierstrassCurve.Affine.Point.map_map (W' := ((Ecurve ℓ).baseChange C.K).toAffine)
    (Algebra.ofId C.K (KS C.K (N.S₀ (t + 1)))) (ksIncl (Set.Subset.refl (N.S₀ (t + 1)))) Pt
  have e3 : (ksIncl (Set.Subset.refl (N.S₀ (t + 1)))).comp
      (Algebra.ofId C.K (KS C.K (N.S₀ (t + 1)))) = Algebra.ofId C.K (KS C.K (N.S₀ (t + 1))) :=
    AlgHom.ext fun a => by
      rw [AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.commutes]
  exact e1.trans (congrArg (fun f => WeierstrassCurve.Affine.Point.map
    (W' := ((Ecurve ℓ).baseChange C.K).toAffine) f Pt) e3)

variable (N) in
/-- **The lift of the Kummer cocycle to the stage global cochains** `g ↦ 1 ⊗ (g Q − Q)`
(tex 3912–3916). Kind: definition. -/
def ncJLift (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt) :
    (ncSelData N (t + 1)).G.X 1 :=
  (contSubCx (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1))).ofSub
    ⟨(fun y => (oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
        (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ))
        (kumQ (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K) (t + 1) Pt Q hQ (y 0)) :
          famM0 N (t + 1) (t + 1)) :
        (Fin 1 → GKS C.K (N.S₀ (t + 1))) → famM0 N (t + 1) (t + 1)),
      (continuous_comp_kumQ (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K) (t + 1)
        Pt Q hQ (fun z => (oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
          (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) z :
            famM0 N (t + 1) (t + 1)))).comp (continuous_apply 0)⟩

/-- **The fibre image of `1 ⊗ ncJLift` is the coboundary of `Q`** (tex 3912–3916). PROVED. -/
theorem ncFibCochain1_jLift (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt) :
    letI := (fib0 (t + 1)).toAlgebra
    ncFibCochain1 N (t + 1) ((1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] ncJLift N t Pt Q hQ) =
      cobHom (GKS C.K (N.S₀ (t + 1))) (PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (ptMap (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K) Q) := by
  let _ := (fib0 (t + 1)).toAlgebra
  funext g
  erw [ncFibCochain1_tmul]
  rw [map_one, val_one_nsmul, cobHom_apply]
  change torsInclS (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K) (t + 1)
      (fibT ((Ecurve ℓ).baseChange C.K) (t + 1) (N.alphaF (t + 1) (t + 1))
        (oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
          (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ))
          (kumQ (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K) (t + 1) Pt Q hQ g))) =
    _
  rw [fibT_oneTmul, torsInclS_apply, coe_kumQ, map_sub, ptMap_smul]

/-- **The class of `1 ⊗ ncJLift` is the Kummer class of the point** (tex 3912–3916). PROVED. -/
theorem ncFibCls_jLift (t : ℕ) (I : NoChainE2Inputs N t)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt) :
    letI := (fib0 (t + 1)).toAlgebra
    ncFibCls N (t + 1) ((1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] ncJLift N t Pt Q hQ) =
      ncFibKummer I Pt := by
  let _ := (fib0 (t + 1)).toAlgebra
  change QuotientAddGroup.mk' _ (ncFibCochain1 N (t + 1)
    ((1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] ncJLift N t Pt Q hQ)) = _
  rw [ncFibCochain1_jLift]
  have h : ((2 ^ (t + 1) : ℕ) : ℤ) • ptMap (Set.Subset.refl (N.S₀ (t + 1)))
      ((Ecurve ℓ).baseChange C.K) Q = inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt := by
    rw [← map_zsmul, hQ, ncPtMap_inclK]
  exact (kummerMap_eq _ _ Pt _ h).symm

/-- **`d(ncJLift) ∈ t · C²`** for `h_x = 1` (tex 2725, 3912–3916; the proof of
`Ms2Heegner.jLift_d_mem`). PROVED. -/
theorem ncJLift_d_mem (hh : F.h x = 1) (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt) :
    ∃ c' : (ncSelData N (t + 1)).G.X 2,
      (ncSelData N (t + 1)).G.d 1 2 rfl (ncJLift N t Pt Q hQ) = tauS (t + 1) • c' := by
  set ι₁ := oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
    (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) with hι₁
  set κ := kumQ (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K) (t + 1) Pt Q hQ
    with hκ
  refine Exists.imp (fun c' hc' => hc') (exists_smul_eq_contCochain (k := StageRing (t + 1))
    (G := GKS C.K (N.S₀ (t + 1))) (M := famM0 N (t + 1) (t + 1)) (tauS (t + 1)) (n := 2)
    (((contCochains (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1))).d 1
      (1 + 1)).hom (ncJLift N t Pt Q hQ)) ?_)
  · intro y
    have h1 := contCochains_d_apply (k := StageRing (t + 1)) (G := GKS C.K (N.S₀ (t + 1)))
      (M := famM0 N (t + 1) (t + 1)) 1 (ncJLift N t Pt Q hQ) y
    have hval : asFun (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1))
        (((contSubCx (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1))).el
          (((contCochains (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1)))
            (famM0 N (t + 1) (t + 1))).d 1 (1 + 1)).hom (ncJLift N t Pt Q hQ))) :
          (groupCohomology.inhomogeneousCochains (rep (StageRing (t + 1))
            (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1)))).X (1 + 1)) y =
        (y 0 • (show famM0 N (t + 1) (t + 1) from ι₁ (κ (y 1))) -
          (show famM0 N (t + 1) (t + 1) from ι₁ (κ (y 0 * y 1))) +
          (show famM0 N (t + 1) (t + 1) from ι₁ (κ (y 0)))) := by
      refine h1.trans ?_
      rw [Fin.sum_univ_two]
      change y 0 • (show famM0 N (t + 1) (t + 1) from ι₁ (κ (y 1))) +
        ((-1 : StageRing (t + 1)) ^ ((0 : ℕ) + 1) •
            (show famM0 N (t + 1) (t + 1) from ι₁ (κ (y 0 * y 1))) +
          (-1 : StageRing (t + 1)) ^ ((1 : ℕ) + 1) •
            (show famM0 N (t + 1) (t + 1) from ι₁ (κ (y 0)))) = _
      rw [show (-1 : StageRing (t + 1)) ^ ((0 : ℕ) + 1) = -1 by ring,
        show (-1 : StageRing (t + 1)) ^ ((1 : ℕ) + 1) = 1 by ring, neg_one_smul, one_smul]
      abel
    have hz : fibT ((Ecurve ℓ).baseChange C.K) (t + 1) (N.alphaF (t + 1) (t + 1))
        (y 0 • (show famM0 N (t + 1) (t + 1) from ι₁ (κ (y 1))) -
          (show famM0 N (t + 1) (t + 1) from ι₁ (κ (y 0 * y 1))) +
          (show famM0 N (t + 1) (t + 1) from ι₁ (κ (y 0)))) = 0 := by
      change fibT ((Ecurve ℓ).baseChange C.K) (t + 1) (N.alphaF (t + 1) (t + 1))
        (inflMap C.K (Set.Subset.refl (N.S₀ (t + 1))) (y 0) • ι₁ (κ (y 1)) - ι₁ (κ (y 0 * y 1)) +
          ι₁ (κ (y 0))) = 0
      rw [map_add, map_sub, fibT_galois _ _ _ _ (ncAlphaF_reduces N hh (t + 1) _), hι₁,
        fibT_oneTmul, fibT_oneTmul, fibT_oneTmul, hκ, kumQ_mul]
      abel
    obtain ⟨m', hm'⟩ := fibT_ker (t + 1) ((Ecurve ℓ).baseChange C.K) (N.alphaF (t + 1) (t + 1)) _ hz
    refine ⟨m', ?_⟩
    rw [hval]
    change ZInQ.Manuscript.RC.Limits.stageEquiv (t + 1) (tauS (t + 1)) • m' = _
    rw [stageEquiv_X]
    exact hm'

/-- The coefficient map `ι_v` of the Kummer condition at a place `v` of `S₀`. Kind: definition. -/
abbrev ncIotaV (t : ℕ) (v₀ : Places C.K (N.S₀ (t + 1))) :=
  kummerIotaS (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K) (t + 1) (N.sh (t + 1))
    (N.hs (t + 1)) (N.hs0 (t + 1)) (N.alphaF (t + 1) (t + 1))
    (ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion.full (t + 1))
    ⟨v₀.1, Set.Subset.refl (N.S₀ (t + 1)) v₀.2⟩

/-- **The restriction of the global lift at a place above `2N` is a Kummer cocycle plus a
coboundary** (for `h_x = 1`; tex 2743–2760, 3413–3438, 3912–3916; the proof of
`Ms2Heegner.jLift_res_kummer`). PROVED. -/
theorem ncJLift_res_kummer (hh : F.h x = 1) (t : ℕ)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt)
    (v₀ : Places C.K (N.S₀ (t + 1))) (hP : (v₀ : HeightOneSpectrum (𝓞 C.K)) ∈ placesTwoN C.K ℓ)
    [(localTwist ((Ecurve ℓ).baseChange C.K) ((F.h x : ℤ) : C.K) v₀.1).IsElliptic] :
    ∃ (P' : (localTwist ((Ecurve ℓ).baseChange C.K) ((F.h x : ℤ) : C.K) v₀.1).toAffine.Point)
      (m₀ : ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1))),
      ((ncSelData N (t + 1)).res.f 1 1 rfl (ncJLift N t Pt Q hQ) (Sum.inl v₀) :
        contCochain (StageRing (t + 1)) (Gloc C.K v₀.1)
          (ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1))) 1) =
        kummerCocycleIn (k := StageRing (t + 1)) (ncIotaV t v₀) 1 P' +
          contD (StageRing (t + 1)) (Gloc C.K v₀.1)
            (ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1))) 0
            (constCochain m₀) := by
  have hχ : ∀ σ : Gloc C.K v₀.1, quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
      (locMap C.K (N.S₀ (t + 1)) v₀.1 σ) = 1 :=
    fun σ => quadChar_eq_one (N.sh (t + 1)) (by rw [N.hs (t + 1), hh]) (N.hs0 (t + 1)) _
  have hα : ∀ σ : Gloc C.K v₀.1,
      N.alphaF (t + 1) (t + 1) (locMap C.K (N.S₀ (t + 1)) v₀.1 σ) = 1 :=
    fun σ => by
      rw [isLocallyQuadAt_stage (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) (N.ξ (t + 1))
        (N.ψf (t + 1) (t + 1)) (N.hΨ (t + 1) (t + 1)) v₀.1 hP σ, hχ σ, map_one]
  have hd := exists_kummer_decomp (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K)
    (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) (N.alphaF (t + 1) (t + 1))
    (ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion.full (t + 1)) v₀.1 Pt Q hQ hχ hα
  rcases hd with ⟨P', hd⟩
  rcases hd with ⟨t₀, hdec⟩
  refine ⟨P', oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
    (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀, ?_⟩
  apply Subtype.ext
  funext g
  have h2 := cfun_contD_constCochain (k := StageRing (t + 1)) (G := Gloc C.K v₀.1)
    (M := ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1)))
    (oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
      (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀) g
  change (show ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1)) from
      oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
        (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ))
        (kumQ (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K) (t + 1) Pt Q hQ
          (locMap C.K (N.S₀ (t + 1)) v₀.1 (g 0)))) =
    (1 : StageRing (t + 1)) • ncIotaV t v₀ (kummerFun (v₀.1.adicCompletion C.K)
      (localTwist ((Ecurve ℓ).baseChange C.K) ((F.h x : ℤ) : C.K) v₀.1) (2 ^ (t + 1)) P' (g 0)) +
      cfun (contD (StageRing (t + 1)) (Gloc C.K v₀.1)
        (ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1))) 0
        (constCochain (oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
          (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀))) g
  rw [h2, one_smul]
  have h3 : (show Gloc C.K v₀.1 from g 0) •
      (show ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1)) from
        oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
          (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀) =
      (show ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1)) from
        locMap C.K (N.S₀ (t + 1)) v₀.1 (g 0) • oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
          (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀) := by
    change inflMap C.K (Set.Subset.refl (N.S₀ (t + 1))) (locMap C.K (N.S₀ (t + 1)) v₀.1 (g 0)) •
        oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
          (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀ =
      locMap C.K (N.S₀ (t + 1)) v₀.1 (g 0) • oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
          (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀
    exact congrArg (fun γ => γ • oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
      (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀)
      (locMap_compat C.K (Set.Subset.refl (N.S₀ (t + 1))) v₀.1 (g 0))
  rw [h3]
  exact hdec (g 0)

/-- **The restriction of the global lift at a place above `2N` lies in the Kummer condition**
(for `h_x = 1`; tex 2743–2760, 3413–3438). PROVED. -/
theorem ncJLift_kummer_mem (hh : F.h x = 1) (t : ℕ)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt)
    (v₀ : Places C.K (N.S₀ (t + 1))) (hP : (v₀ : HeightOneSpectrum (𝓞 C.K)) ∈ placesTwoN C.K ℓ)
    [(localTwist ((Ecurve ℓ).baseChange C.K) ((F.h x : ℤ) : C.K) v₀.1).IsElliptic] :
    ((ncSelData N (t + 1)).res.f 1 1 rfl (ncJLift N t Pt Q hQ) (Sum.inl v₀) :
        contCochain (StageRing (t + 1)) (Gloc C.K v₀.1)
          (ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1))) 1) ∈
      kummerZ' (StageRing (t + 1)) (ncIotaV t v₀) ⊔
        contB1 (StageRing (t + 1)) (Gloc C.K v₀.1)
          (ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1))) := by
  have hd := ncJLift_res_kummer hh t Pt Q hQ v₀ hP
  rcases hd with ⟨P', hd⟩
  rcases hd with ⟨m₀, hR⟩
  have hmem := Submodule.add_mem_sup
    (kummerCocycleIn_mem (k := StageRing (t + 1)) (ncIotaV t v₀) 1 P')
    ((mem_contB1_iff (k := StageRing (t + 1)) (G := Gloc C.K v₀.1)
      (M := ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1))) _).2
      ⟨constCochain m₀, rfl⟩)
  exact (congrArg (fun z => z ∈ kummerZ' (StageRing (t + 1)) (ncIotaV t v₀) ⊔
    contB1 (StageRing (t + 1)) (Gloc C.K v₀.1)
      (ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1)))) hR).mpr hmem

/-- **`d(res c) = res(d c) ∈ t L²`** at every place. PROVED. -/
theorem ncJLift_res_d (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt)
    (c'' : (ncSelData N (t + 1)).G.X 2)
    (hc : (ncSelData N (t + 1)).G.d 1 2 rfl (ncJLift N t Pt Q hQ) = tauS (t + 1) • c'')
    (v : Places C.K (N.S₀ (t + 1)) ⊕ Empty × Bool) :
    ((ncSelData N (t + 1)).L.d 1 2 rfl
        ((ncSelData N (t + 1)).res.f 1 1 rfl (ncJLift N t Pt Q hQ))) v =
      tauS (t + 1) • ((ncSelData N (t + 1)).res.f 2 2 rfl c'') v := by
  have h := (ncSelData N (t + 1)).res.comm 1 2 1 2 rfl rfl rfl rfl (ncJLift N t Pt Q hQ)
  rw [hc, map_smul] at h
  exact (congrFun h v).symm

/-- **The local lift at a place of `S₀`** (for `h_x = 1`; tex 2743–2760, 3413–3438): Kummer above
`2N` (`ncJLift_kummer_mem`), full elsewhere (`ncJLift_res_d`). PROVED. -/
theorem ncJLift_oldLift (hh : F.h x = 1) (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt)
    (c'' : (ncSelData N (t + 1)).G.X 2)
    (hc : (ncSelData N (t + 1)).G.d 1 2 rfl (ncJLift N t Pt Q hQ) = tauS (t + 1) • c'')
    (v₀ : Places C.K (N.S₀ (t + 1))) :
    LiftMod (tauS (t + 1)) ((famConds0 N (t + 1) (t + 1)).i v₀)
      ((ncSelData N (t + 1)).res.f 1 1 rfl (ncJLift N t Pt Q hQ) (Sum.inl v₀)) := by
  change LiftMod (tauS (t + 1)) (condK (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K)
    (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) _ (N.ξ (t + 1)) (N.ψf (t + 1) (t + 1))
    (placesTwoN C.K ℓ) (N.hΨ (t + 1) (t + 1)) (StageRing (t + 1)) v₀).i _
  unfold condK
  by_cases hP : (v₀ : HeightOneSpectrum (𝓞 C.K)) ∈ placesTwoN C.K ℓ
  · rw [dite_eq_left hP]
    have := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
      (ne_zero_of_sqrt (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))) v₀.1
    exact liftMod_cocycleCondition (tauS (t + 1)) _ _ _ (ncJLift_kummer_mem hh t Pt Q hQ v₀ hP)
  · rw [dite_eq_right hP]
    exact liftMod_id (tauS (t + 1)) (locAt C.K (N.S₀ (t + 1)) (StageRing (t + 1))
      (famM0 N (t + 1) (t + 1)) ⟨v₀.1, Set.Subset.refl (N.S₀ (t + 1)) v₀.2⟩) _
      ⟨_, ncJLift_res_d t Pt Q hQ c'' hc (Sum.inl v₀)⟩

/-- **The local component of the Kummer cycle modulo `t`** (for `h_x = 1`): `LiftMod` for the
local conditions of `C_∅` (no chain place) and the restriction of the global lift. PROVED. -/
theorem ncJLift_liftMod (hh : F.h x = 1) (t : ℕ)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt) :
    LiftMod (tauS (t + 1)) (ncSelData N (t + 1)).ι
      ((ncSelData N (t + 1)).res.f 1 1 rfl (ncJLift N t Pt Q hQ)) := by
  obtain ⟨c'', hc⟩ := ncJLift_d_mem hh t Pt Q hQ
  refine liftMod_pi (tauS (t + 1)) _ _ fun v => ?_
  rcases v with v₀ | j
  · exact ncJLift_oldLift hh t Pt Q hQ c'' hc v₀
  · exact j.1.elim

/-- **The Kummer cycle `j_{t+1}(b₁)` of a point of `E(K)` on the fibre cone of `C_∅`**
(tex 3895–3925, 3912–3916, 2743–2760), for `h_x = 1`. PROVED. -/
theorem ncExists_jCycle (hh : F.h x = 1) {t : ℕ} (I : NoChainE2Inputs N t)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) :
    ∃ (jG : (ncFibreData N (t + 1)).G.X 1) (jU : (ncFibreData N (t + 1)).U.X 1)
      (jL : (ncFibreData N (t + 1)).L.X 0),
      (ncFibreData N (t + 1)).G.d 1 2 rfl jG = 0 ∧
        (ncFibreData N (t + 1)).U.d 1 2 rfl jU = 0 ∧
        (ncFibreData N (t + 1)).res.f 1 1 rfl jG - (ncFibreData N (t + 1)).ι.f 1 1 rfl jU =
          (ncFibreData N (t + 1)).L.d 0 1 rfl jL ∧
        ncFibCls N (t + 1) jG = ncFibKummer I Pt := by
  obtain ⟨Q, hQ⟩ := exists_div_of_K ((Ecurve ℓ).baseChange C.K) (S0 := N.S₀ (t + 1))
    (m := 2 ^ (t + 1)) (pow_ne_zero _ two_ne_zero)
    (fun v hv => NoChainE2Inputs.htwo (N := N) (t := t) v
      (v.isPrime.mem_of_pow_mem _ (by exact_mod_cast hv))) I.hgood Pt
  obtain ⟨c'', hc⟩ := ncJLift_d_mem hh t Pt Q hQ
  obtain ⟨u, ℓ', hu, hl⟩ := exists_cone_of_liftMod (tauS (t + 1)) (ncSelData N (t + 1))
    (ncJLift N t Pt Q hQ) (ncJLift_liftMod hh t Pt Q hQ)
  obtain ⟨h1, h2, h3⟩ := selBc_cycle_of_mod (fib0 (t + 1)) (fib0_surjective _) (tauS (t + 1))
    (ker_fib0 _) (ncSelData N (t + 1)) (ncJLift N t Pt Q hQ) u ℓ' ⟨c'', hc⟩ hu hl
  let _ := (fib0 (t + 1)).toAlgebra
  exact ⟨(1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] ncJLift N t Pt Q hQ,
    (1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] u, (1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] ℓ',
    h1, h2, h3, ncFibCls_jLift t I Pt Q hQ⟩

/-- **A Kummer cycle of every point** (definition: chosen from `ncExists_jCycle`): `NcJCycle` is
inhabited at every stage, every point, for `h_x = 1` (non-vacuity). -/
def ncJCycleOf (hh : F.h x = 1) {t : ℕ} (I : NoChainE2Inputs N t)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) : NcJCycle I Pt :=
  let h := ncExists_jCycle hh I Pt
  { jG := Classical.choose h
    jU := Classical.choose (Classical.choose_spec h)
    jL := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    hjG := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).1
    hjU := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.1
    hj := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.1
    hjcls := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2 }

end ZInQ.Contrib.OneProof.R10Stages
