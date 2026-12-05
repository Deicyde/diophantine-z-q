import ZInQKernel.Contrib.OneProof.R10Stages.TwAssembly
import ZInQKernel.Contrib.OneProof.R10Stages.JCycle
import ZInQKernel.Contrib.OneProof.HPcB.TwKummer
import ZInQKernel.Contrib.OneProof.HPcB.TwPoint

/-!
# The twisted Kummer cycle `J^χ` of a χ-eigen point (hPc-B, (b′) step 3)

Manuscript `diophantine_zq.tex`, display (4.5) in the fibre `t = 0` (tex 3895–3925, 3912–3916), at
an address with no unused prime (tex 4150) and any `h_x`, with the old local conditions of `C_∅`
(tex 2743–2760, 3470–3498: Kummer above `2N`, full elsewhere).

The χ-port of `R10Stages.JCycle` (the `h_x = 1` case): for a `χ_h`-eigen `P₀ ∈ E(K_{S₀})`
(`g P₀ = χ_h(g) P₀`) and `2^{t+1} Q = P₀`, the lift `g ↦ 1 ⊗ (χ_h(g) g Q − Q)` of the twisted Kummer
cocycle is a cycle of the fibre cone, its local components are Kummer above `2N`
(`exists_kummer_decompχ`) and full elsewhere, and its twisted class is the twisted Kummer class of
`P₀`.

* `twKumT_mul`, `twKumT_mul_fix`, `continuous_comp_twKumT` (PROVED): cocycle identity, local
  constancy;
* **`ncJLiftχ`** (definition), `ncFibCochain1_jLiftχ`, `ncJLiftχ_d_mem`, `ncJLiftχ_res_kummer`,
  `ncJLiftχ_oldLift`, `ncJLiftχ_liftMod` (PROVED);
* **`ncExists_jCycleχ`** (PROVED), **`ncJCycleχOf`** (definition): an `NcJCycleχ` of the point.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.HPcB

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.OneProof.Ms2Heegner
open Classical
open scoped Pointwise

attribute [local instance] ptSAction

/-! ### The twisted Kummer function: cocycle identity and local constancy -/

section Kum

variable {K : Type} [Field K] [NumberField K] {S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (i : ℕ) (s : KS K S₀) {h : K}
  (hs : s ^ 2 = algebraMap K (KS K S₀) h) (hs0 : s ≠ 0)
  (P₀ : PtS K S₀ W) (hP₀ : ∀ g : GKS K S₀, g • P₀ = ((quadChar s hs hs0 g : ℤˣ) : ℤ) • P₀)
  (Q : PtS K S₀ W) (hQ : ((2 ^ i : ℕ) : ℤ) • Q = P₀)

theorem coe_twKumT (g : GKS K S₀) :
    (twKumT W i s hs hs0 P₀ hP₀ Q hQ g : PtS K S₀ W) =
      ((quadChar s hs hs0 g : ℤˣ) : ℤ) • (g • Q) - Q := rfl

/-- The twisted cocycle identity. PROVED. -/
theorem twKumT_mul (g g' : GKS K S₀) :
    twKumT W i s hs hs0 P₀ hP₀ Q hQ (g * g') =
      ((quadChar s hs hs0 g : ℤˣ) : ℤ) • (g • twKumT W i s hs hs0 P₀ hP₀ Q hQ g') +
        twKumT W i s hs hs0 P₀ hP₀ Q hQ g := by
  apply Subtype.ext
  change ((quadChar s hs hs0 (g * g') : ℤˣ) : ℤ) • ((g * g') • Q) - Q =
    ((quadChar s hs hs0 g : ℤˣ) : ℤ) • (g • (((quadChar s hs hs0 g' : ℤˣ) : ℤ) • (g' • Q) - Q)) +
      (((quadChar s hs hs0 g : ℤˣ) : ℤ) • (g • Q) - Q)
  rw [map_mul, Units.val_mul, mul_smul g g' Q, smul_sub, smul_sub,
    smul_comm g ((quadChar s hs hs0 g' : ℤˣ) : ℤ), smul_smul, smul_smul]
  abel

/-- **Constant on the cosets of an open subgroup** fixing `Q` and in `ker χ_h`. PROVED. -/
theorem twKumT_mul_fix (g v : GKS K S₀) (hv : v • Q = Q) (hχ : quadChar s hs hs0 v = 1) :
    twKumT W i s hs hs0 P₀ hP₀ Q hQ (g * v) = twKumT W i s hs hs0 P₀ hP₀ Q hQ g := by
  apply Subtype.ext
  change ((quadChar s hs hs0 (g * v) : ℤˣ) : ℤ) • ((g * v) • Q) - Q =
    ((quadChar s hs hs0 g : ℤˣ) : ℤ) • (g • Q) - Q
  rw [map_mul, hχ, mul_one, mul_smul, hv]

/-- **The twisted Kummer function is locally constant**, composed with any map. PROVED. -/
theorem continuous_comp_twKumT {X : Type} [TopologicalSpace X]
    (f : TorsS K S₀ W ((2 ^ i : ℕ) : ℤ) → X) :
    Continuous (fun g => f (twKumT W i s hs hs0 P₀ hP₀ Q hQ g)) := by
  set V : Subgroup (GKS K S₀) := divV (Set.Subset.refl S₀) W ⊥ Q ⊓ (quadChar s hs hs0).ker
    with hVdef
  have hV : IsOpen (V : Set (GKS K S₀)) :=
    IsOpen.inter (fixH_isOpen (Set.Subset.refl S₀) _) IsOpenKer.isOpen_ker
  refine continuous_def.mpr fun t _ => ?_
  have : (fun g => f (twKumT W i s hs hs0 P₀ hP₀ Q hQ g)) ⁻¹' t =
      ⋃ g ∈ (fun g => f (twKumT W i s hs hs0 P₀ hP₀ Q hQ g)) ⁻¹' t, g • (V : Set (GKS K S₀)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨x, hx, ⟨1, V.one_mem, by simp⟩⟩
    · rintro ⟨g, hg, v, hv, rfl⟩
      have hfix : v • Q = Q := by
        have := divV_fixes (Set.Subset.refl S₀) W ⊥ Q v hv.1
        rwa [ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply] at this
      simpa [twKumT_mul_fix W i s hs hs0 P₀ hP₀ Q hQ g v hfix hv.2] using hg
  rw [this]
  exact isOpen_biUnion fun g _ => hV.smul g

end Kum

/-! ### The twisted lift at a no-chain address -/

section Stage

open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.R10Stages
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0 cx0 NoChainE2Inputs)
open ZInQ.Contrib.OneProof.Ms7Mx.GE (cobHomχ cobHomχ_apply kumBχ KumH1χ kumClsχ fibT_galoisχ)
open scoped PowerSeries.WithPiTopology

attribute [local instance] acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {N : NoChainPres C D F x G.toFamily}

/-- `ptMap` along `S₀ ⊆ S₀` is the identity. PROVED. -/
theorem ptMap_refl_apply {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    (W : WeierstrassCurve K) (P : PtS K S W) : ptMap (Set.Subset.refl S) W P = P := by
  change WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (ksIncl (Set.Subset.refl S)) P = P
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

variable (N) in
/-- **The lift of the twisted Kummer cocycle to the stage global cochains**
`g ↦ 1 ⊗ (χ_h(g) g Q − Q)` (tex 3912–3916). Kind: definition. -/
def ncJLiftχ (t : ℕ) (P₀ : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hP₀ : ∀ g : GKS C.K (N.S₀ (t + 1)),
      g • P₀ = ((quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) g : ℤˣ) : ℤ) • P₀)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = P₀) :
    (ncSelData N (t + 1)).G.X 1 :=
  (contSubCx (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1))).ofSub
    ⟨(fun y => (oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
        (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ))
        (twKumT ((Ecurve ℓ).baseChange C.K) (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
          P₀ hP₀ Q hQ (y 0)) : famM0 N (t + 1) (t + 1)) :
        (Fin 1 → GKS C.K (N.S₀ (t + 1))) → famM0 N (t + 1) (t + 1)),
      (continuous_comp_twKumT ((Ecurve ℓ).baseChange C.K) (t + 1) (N.sh (t + 1)) (N.hs (t + 1))
        (N.hs0 (t + 1)) P₀ hP₀ Q hQ (fun z => (oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
          (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) z :
            famM0 N (t + 1) (t + 1)))).comp (continuous_apply 0)⟩

/-- **The fibre image of `1 ⊗ ncJLiftχ` is the twisted coboundary of `Q`** (tex 3912–3916).
PROVED. -/
theorem ncFibCochain1_jLiftχ (t : ℕ) (P₀ : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hP₀ : ∀ g : GKS C.K (N.S₀ (t + 1)),
      g • P₀ = ((quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) g : ℤˣ) : ℤ) • P₀)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = P₀) :
    letI := (fib0 (t + 1)).toAlgebra
    ncFibCochain1 N (t + 1) ((1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] ncJLiftχ N t P₀ hP₀ Q hQ) =
      cobHomχ (GKS C.K (N.S₀ (t + 1))) (PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (ncChi N (t + 1)) Q := by
  let _ := (fib0 (t + 1)).toAlgebra
  funext g
  erw [ncFibCochain1_tmul]
  rw [map_one, val_one_nsmul, cobHomχ_apply]
  change torsInclS (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K) (t + 1)
      (fibT ((Ecurve ℓ).baseChange C.K) (t + 1) (N.alphaF (t + 1) (t + 1))
        (oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
          (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ))
          (twKumT ((Ecurve ℓ).baseChange C.K) (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
            P₀ hP₀ Q hQ g))) = _
  rw [fibT_oneTmul, torsInclS_apply, coe_twKumT, ptMap_refl_apply]
  change _ = ((ncChiS N (t + 1) (inflMap C.K (Set.Subset.refl (N.S₀ (t + 1))) g) : ℤˣ) : ℤ) •
    (g • Q) - Q
  rw [ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply]
  rfl

/-- **The twisted class of `1 ⊗ ncJLiftχ` is the twisted Kummer class of `Q`.** PROVED. -/
theorem ncFibClsχ_jLiftχ (t : ℕ) (P₀ : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hP₀ : ∀ g : GKS C.K (N.S₀ (t + 1)),
      g • P₀ = ((quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) g : ℤˣ) : ℤ) • P₀)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = P₀) :
    letI := (fib0 (t + 1)).toAlgebra
    ncFibClsχ N (t + 1) ((1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] ncJLiftχ N t P₀ hP₀ Q hQ) =
      kumClsχ (GKS C.K (N.S₀ (t + 1))) (PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (ncChi N (t + 1)) (2 ^ (t + 1)) Q := by
  let _ := (fib0 (t + 1)).toAlgebra
  change QuotientAddGroup.mk' _ (ncFibCochain1 N (t + 1)
    ((1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] ncJLiftχ N t P₀ hP₀ Q hQ)) = _
  rw [ncFibCochain1_jLiftχ]
  rfl

/-- **`d(ncJLiftχ) ∈ t · C²`** for every `h_x` (tex 2725, 3912–3916). PROVED. -/
theorem ncJLiftχ_d_mem (t : ℕ) (P₀ : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hP₀ : ∀ g : GKS C.K (N.S₀ (t + 1)),
      g • P₀ = ((quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) g : ℤˣ) : ℤ) • P₀)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = P₀) :
    ∃ c' : (ncSelData N (t + 1)).G.X 2,
      (ncSelData N (t + 1)).G.d 1 2 rfl (ncJLiftχ N t P₀ hP₀ Q hQ) = tauS (t + 1) • c' := by
  set ι₁ := oneTmul (Acoef (t + 1)) (N.alphaF (t + 1) (t + 1))
    (TorsS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) with hι₁
  set κ := twKumT ((Ecurve ℓ).baseChange C.K) (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
    P₀ hP₀ Q hQ with hκ
  refine Exists.imp (fun c' hc' => hc') (exists_smul_eq_contCochain (k := StageRing (t + 1))
    (G := GKS C.K (N.S₀ (t + 1))) (M := famM0 N (t + 1) (t + 1)) (tauS (t + 1)) (n := 2)
    (((contCochains (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1))).d 1
      (1 + 1)).hom (ncJLiftχ N t P₀ hP₀ Q hQ)) ?_)
  · intro y
    have h1 := contCochains_d_apply (k := StageRing (t + 1)) (G := GKS C.K (N.S₀ (t + 1)))
      (M := famM0 N (t + 1) (t + 1)) 1 (ncJLiftχ N t P₀ hP₀ Q hQ) y
    have hval : asFun (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1))
        (((contSubCx (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1))) (famM0 N (t + 1) (t + 1))).el
          (((contCochains (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1)))
            (famM0 N (t + 1) (t + 1))).d 1 (1 + 1)).hom (ncJLiftχ N t P₀ hP₀ Q hQ))) :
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
      rw [map_add, map_sub, fibT_galoisχ _ _ _ _ _ (ncAlphaF_reducesχ N (t + 1) _), hι₁,
        fibT_oneTmul, fibT_oneTmul, fibT_oneTmul, hκ,
        ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply, twKumT_mul]
      change ((quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) (y 0) : ℤˣ) : ℤ) • _ - _ + _ = _
      abel
    obtain ⟨m', hm'⟩ := fibT_ker (t + 1) ((Ecurve ℓ).baseChange C.K) (N.alphaF (t + 1) (t + 1)) _ hz
    refine ⟨m', ?_⟩
    rw [hval]
    change ZInQ.Manuscript.RC.Limits.stageEquiv (t + 1) (tauS (t + 1)) • m' = _
    rw [stageEquiv_X]
    exact hm'

/-- **The restriction of the twisted lift at a place above `2N` is a Kummer cocycle plus a
coboundary** (any `h_x`; tex 2743–2760, 3413–3438, 3912–3916). PROVED. -/
theorem ncJLiftχ_res_kummer (t : ℕ) (P₀ : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hP₀ : ∀ g : GKS C.K (N.S₀ (t + 1)),
      g • P₀ = ((quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) g : ℤˣ) : ℤ) • P₀)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = P₀)
    (v₀ : Places C.K (N.S₀ (t + 1))) (hP : (v₀ : HeightOneSpectrum (𝓞 C.K)) ∈ placesTwoN C.K ℓ)
    [(localTwist ((Ecurve ℓ).baseChange C.K) ((F.h x : ℤ) : C.K) v₀.1).IsElliptic] :
    ∃ (P' : (localTwist ((Ecurve ℓ).baseChange C.K) ((F.h x : ℤ) : C.K) v₀.1).toAffine.Point)
      (m₀ : ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1))),
      ((ncSelData N (t + 1)).res.f 1 1 rfl (ncJLiftχ N t P₀ hP₀ Q hQ) (Sum.inl v₀) :
        contCochain (StageRing (t + 1)) (Gloc C.K v₀.1)
          (ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1))) 1) =
        kummerCocycleIn (k := StageRing (t + 1)) (ncIotaV t v₀) 1 P' +
          contD (StageRing (t + 1)) (Gloc C.K v₀.1)
            (ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1))) 0
            (constCochain m₀) := by
  have hα : ∀ σ : Gloc C.K v₀.1,
      N.alphaF (t + 1) (t + 1) (locMap C.K (N.S₀ (t + 1)) v₀.1 σ) =
        intUnitsTo (Acoef (t + 1))
          (quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) (locMap C.K (N.S₀ (t + 1)) v₀.1 σ)) :=
    fun σ => isLocallyQuadAt_stage (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) (N.ξ (t + 1))
      (N.ψf (t + 1) (t + 1)) (N.hΨ (t + 1) (t + 1)) v₀.1 hP σ
  have hd := exists_kummer_decompχ ((Ecurve ℓ).baseChange C.K) (t + 1) (N.sh (t + 1)) (N.hs (t + 1))
    (N.hs0 (t + 1)) (N.alphaF (t + 1) (t + 1))
    (ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion.full (t + 1)) v₀.1 P₀ hP₀ Q hQ hα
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
        (twKumT ((Ecurve ℓ).baseChange C.K) (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
          P₀ hP₀ Q hQ (locMap C.K (N.S₀ (t + 1)) v₀.1 (g 0)))) =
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

/-- **The restriction of the twisted lift at a place above `2N` lies in the Kummer condition**
(any `h_x`). PROVED. -/
theorem ncJLiftχ_kummer_mem (t : ℕ) (P₀ : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hP₀ : ∀ g : GKS C.K (N.S₀ (t + 1)),
      g • P₀ = ((quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) g : ℤˣ) : ℤ) • P₀)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = P₀)
    (v₀ : Places C.K (N.S₀ (t + 1))) (hP : (v₀ : HeightOneSpectrum (𝓞 C.K)) ∈ placesTwoN C.K ℓ)
    [(localTwist ((Ecurve ℓ).baseChange C.K) ((F.h x : ℤ) : C.K) v₀.1).IsElliptic] :
    ((ncSelData N (t + 1)).res.f 1 1 rfl (ncJLiftχ N t P₀ hP₀ Q hQ) (Sum.inl v₀) :
        contCochain (StageRing (t + 1)) (Gloc C.K v₀.1)
          (ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1))) 1) ∈
      kummerZ' (StageRing (t + 1)) (ncIotaV t v₀) ⊔
        contB1 (StageRing (t + 1)) (Gloc C.K v₀.1)
          (ResMod (locMap C.K (N.S₀ (t + 1)) v₀.1) (famM0 N (t + 1) (t + 1))) := by
  have hd := ncJLiftχ_res_kummer t P₀ hP₀ Q hQ v₀ hP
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
theorem ncJLiftχ_res_d (t : ℕ) (P₀ : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hP₀ : ∀ g : GKS C.K (N.S₀ (t + 1)),
      g • P₀ = ((quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) g : ℤˣ) : ℤ) • P₀)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = P₀)
    (c'' : (ncSelData N (t + 1)).G.X 2)
    (hc : (ncSelData N (t + 1)).G.d 1 2 rfl (ncJLiftχ N t P₀ hP₀ Q hQ) = tauS (t + 1) • c'')
    (v : Places C.K (N.S₀ (t + 1)) ⊕ Empty × Bool) :
    ((ncSelData N (t + 1)).L.d 1 2 rfl
        ((ncSelData N (t + 1)).res.f 1 1 rfl (ncJLiftχ N t P₀ hP₀ Q hQ))) v =
      tauS (t + 1) • ((ncSelData N (t + 1)).res.f 2 2 rfl c'') v := by
  have h := (ncSelData N (t + 1)).res.comm 1 2 1 2 rfl rfl rfl rfl (ncJLiftχ N t P₀ hP₀ Q hQ)
  rw [hc, map_smul] at h
  exact (congrFun h v).symm

/-- **The local lift at a place of `S₀`** (any `h_x`): Kummer above `2N`, full elsewhere. PROVED. -/
theorem ncJLiftχ_oldLift (t : ℕ) (P₀ : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hP₀ : ∀ g : GKS C.K (N.S₀ (t + 1)),
      g • P₀ = ((quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) g : ℤˣ) : ℤ) • P₀)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = P₀)
    (c'' : (ncSelData N (t + 1)).G.X 2)
    (hc : (ncSelData N (t + 1)).G.d 1 2 rfl (ncJLiftχ N t P₀ hP₀ Q hQ) = tauS (t + 1) • c'')
    (v₀ : Places C.K (N.S₀ (t + 1))) :
    LiftMod (tauS (t + 1)) ((famConds0 N (t + 1) (t + 1)).i v₀)
      ((ncSelData N (t + 1)).res.f 1 1 rfl (ncJLiftχ N t P₀ hP₀ Q hQ) (Sum.inl v₀)) := by
  change LiftMod (tauS (t + 1)) (condK (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K)
    (t + 1) (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) _ (N.ξ (t + 1)) (N.ψf (t + 1) (t + 1))
    (placesTwoN C.K ℓ) (N.hΨ (t + 1) (t + 1)) (StageRing (t + 1)) v₀).i _
  unfold condK
  by_cases hP : (v₀ : HeightOneSpectrum (𝓞 C.K)) ∈ placesTwoN C.K ℓ
  · rw [dite_eq_left hP]
    have := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
      (ne_zero_of_sqrt (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))) v₀.1
    exact liftMod_cocycleCondition (tauS (t + 1)) _ _ _
      (ncJLiftχ_kummer_mem t P₀ hP₀ Q hQ v₀ hP)
  · rw [dite_eq_right hP]
    exact liftMod_id (tauS (t + 1)) (locAt C.K (N.S₀ (t + 1)) (StageRing (t + 1))
      (famM0 N (t + 1) (t + 1)) ⟨v₀.1, Set.Subset.refl (N.S₀ (t + 1)) v₀.2⟩) _
      ⟨_, ncJLiftχ_res_d t P₀ hP₀ Q hQ c'' hc (Sum.inl v₀)⟩

/-- **The local component of the twisted Kummer cycle modulo `t`** (any `h_x`). PROVED. -/
theorem ncJLiftχ_liftMod (t : ℕ) (P₀ : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hP₀ : ∀ g : GKS C.K (N.S₀ (t + 1)),
      g • P₀ = ((quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) g : ℤˣ) : ℤ) • P₀)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = P₀) :
    LiftMod (tauS (t + 1)) (ncSelData N (t + 1)).ι
      ((ncSelData N (t + 1)).res.f 1 1 rfl (ncJLiftχ N t P₀ hP₀ Q hQ)) := by
  obtain ⟨c'', hc⟩ := ncJLiftχ_d_mem t P₀ hP₀ Q hQ
  refine liftMod_pi (tauS (t + 1)) _ _ fun v => ?_
  rcases v with v₀ | j
  · exact ncJLiftχ_oldLift t P₀ hP₀ Q hQ c'' hc v₀
  · exact j.1.elim

/-- **A twisted Kummer cycle of any point whose twisted class is computed by a χ-eigen division
datum** (tex 3895–3925, 3912–3916), at a no-chain address with any `h_x`. PROVED. -/
theorem nonempty_ncJCycleχ {t : ℕ} (I : NoChainE2Inputs N t) {Gp : Type} [AddCommGroup Gp]
    (δ : Gp →+ KumH1χ (GKS C.K (N.S₀ (t + 1))) (PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
      (ncChi N (t + 1)) (2 ^ (t + 1))) (Pt : Gp)
    (P₀ : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hP₀ : ∀ g : GKS C.K (N.S₀ (t + 1)),
      g • P₀ = ((quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) g : ℤˣ) : ℤ) • P₀)
    (Q : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = P₀)
    (hcls : kumClsχ (GKS C.K (N.S₀ (t + 1))) (PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
      (ncChi N (t + 1)) (2 ^ (t + 1)) Q = δ Pt) :
    Nonempty (NcJCycleχ I δ Pt) := by
  obtain ⟨c'', hc⟩ := ncJLiftχ_d_mem t P₀ hP₀ Q hQ
  obtain ⟨u, ℓ', hu, hl⟩ := exists_cone_of_liftMod (tauS (t + 1)) (ncSelData N (t + 1))
    (ncJLiftχ N t P₀ hP₀ Q hQ) (ncJLiftχ_liftMod t P₀ hP₀ Q hQ)
  obtain ⟨h1, h2, h3⟩ := selBc_cycle_of_mod (fib0 (t + 1)) (fib0_surjective _) (tauS (t + 1))
    (ker_fib0 _) (ncSelData N (t + 1)) (ncJLiftχ N t P₀ hP₀ Q hQ) u ℓ' ⟨c'', hc⟩ hu hl
  let _ := (fib0 (t + 1)).toAlgebra
  exact ⟨{ jG := (1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] ncJLiftχ N t P₀ hP₀ Q hQ
           jU := (1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] u
           jL := (1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] ℓ'
           hjG := h1
           hjU := h2
           hj := h3
           hjcls := (ncFibClsχ_jLiftχ t P₀ hP₀ Q hQ).trans hcls }⟩

end Stage

/-! ### `J^χ` of the twisted base point `P^χ` -/

section Anchor

open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.R10Stages
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres NoChainE2Inputs)
open ZInQ.Contrib.OneProof.Ms7Mx.GE (KumH1χ kumClsχ kumClsχ_eq_of kummerMapχ kummerMapχ_eq inclH
  epsAt basePointχ)
open ZInQ.Manuscript.RC.PrintsArith (HeegnerPointData)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {N : NoChainPres C D F x G.toFamily} {t : ℕ} (I : NoChainE2Inputs N t)
  {H : HeegnerPointData (Ecurve ℓ)} (hA : FullAnchor (Ecurve ℓ) C.K I.cp I.emb I.κ H)
  {c r : ℕ} [NeZero c] [NeZero r] (hadm : H.Admissible c r) (hspl : jacobiSym H.DK r = 1)
  {w : ringField C.K c} (hw : w ^ 2 = algebraMap C.K _ ((F.h x : ℤ) : C.K)) (hw0 : w ≠ 0)

/-- **`J^χ` exists at `P^χ`** (PROVED): a twisted Kummer cycle of the twisted base point for the
Kummer map `ncKumδ = ε • δ^χ` of `R10Stages.TwStages`, from `P₀ := inclH (ε • P^χ)` (χ-eigen,
`inclH_basePointχ_eigen`) and `ncDivH`. -/
theorem nonempty_ncJCycleχ_basePoint [((Ecurve ℓ).baseChange C.K).IsElliptic] (hd : I.d = c * r)
    (hcop : c.Coprime (H.N * H.DK.natAbs)) :
    Nonempty (NcJCycleχ I (ncKumδ I hA hadm hspl hw hw0 hd) (basePointχ hA hcop hw hw0)) := by
  set ε : ℤ := ((epsAt hA hadm hspl hw hw0 : ℤˣ) : ℤ) with hε
  obtain ⟨Q, hQ⟩ := ncDivH I hd (ε • basePointχ hA hcop hw hw0)
  obtain ⟨Q₁, hQ₁⟩ := ncDivH I hd (basePointχ hA hcop hw hw0)
  refine nonempty_ncJCycleχ I _ _ _
    (inclH_basePointχ_eigen (N.S₀ (t + 1)) (ncCondH I hd) hA hcop hw hw0 (N.hs (t + 1))
      (N.hs0 (t + 1)) ε) Q hQ ?_
  change _ = ε • kummerMapχ (inclH (Ecurve ℓ) (N.S₀ (t + 1)) c (ncCondH I hd)) (ncDivH I hd)
    (basePointχ hA hcop hw hw0)
  rw [kummerMapχ_eq _ _ _ Q₁ hQ₁, ← map_zsmul]
  apply kumClsχ_eq_of
  rw [hQ, smul_comm, hQ₁, map_zsmul]

/-- **`J^χ` at `P^χ`** (definition: chosen from `nonempty_ncJCycleχ_basePoint`), read at any point
equal to `P^χ`. -/
def ncJCycleχAt [((Ecurve ℓ).baseChange C.K).IsElliptic] (hd : I.d = c * r)
    (hcop : c.Coprime (H.N * H.DK.natAbs))
    {Pt : ((Ecurve ℓ).baseChange (ringField C.K c)).toAffine.Point}
    (hPt : basePointχ hA hcop hw hw0 = Pt) :
    NcJCycleχ I (ncKumδ I hA hadm hspl hw hw0 hd) Pt :=
  hPt ▸ Classical.choice (nonempty_ncJCycleχ_basePoint I hA hadm hspl hw hw0 hd hcop)

end Anchor

/-! ### Wiring `J^χ` into the twisted no-chain stage data -/

section Wire

open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.R10Stages
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0 NoChainE2Inputs st0Mat)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zActOf)
open ZInQ.Contrib.OneProof.Ms7Mx.GE (basePointχ)
open ZInQ.Manuscript.RC.PrintsArith (HeegnerPointData)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  [((Ecurve ℓ).baseChange C.K).IsElliptic] {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {N : NoChainPres C D F x G.toFamily} {m0 m1 m2 : ℕ}

/-- **The twisted no-chain stage data from the retained models and the anchored datum**
(definition): the twisted Kummer cycles are `ncJCycleχAt` (`J^χ`, (b′)) and their lifted model
coordinates are chosen lifts. Every other field is an input. -/
def noChainStageDataχOfModels {U : Ultrafilter ℕ} {cm : ℕ → ChainMat LamI m0 m1 m2}
    {H : HeegnerPointData (Ecurve ℓ)} {c : ℕ} [NeZero c] {w : ringField C.K c}
    {Pt : ((Ecurve ℓ).baseChange (ringField C.K c)).toAffine.Point} {L : ℤ} (Gs : Set ℕ)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ Gs) (hpos : ∀ s ∈ Gs, 0 < s)
    (st : ∀ s, s ∈ Gs → CMState m0 m1 m2 (cx0 N s) 0)
    (hc : ∀ s (h : s ∈ Gs), cm s = stageLift s (st0Mat (st s h)))
    (I : ∀ t, t + 1 ∈ Gs → NoChainE2Inputs N t)
    (hA : ∀ t (h : t + 1 ∈ Gs), FullAnchor (Ecurve ℓ) C.K (I t h).cp (I t h).emb (I t h).κ H)
    (hN : H.NormRelations) (hw : w ^ 2 = algebraMap C.K _ ((F.h x : ℤ) : C.K)) (hw0 : w ≠ 0)
    (hcop : c.Coprime (H.N * H.DK.natAbs)) (r : ∀ t, t + 1 ∈ Gs → ℕ)
    (hr : ∀ t h, NeZero (r t h)) (hd : ∀ t h, (I t h).d = c * r t h)
    (hadm : ∀ t h, H.Admissible c (r t h)) (hspl : ∀ t h, jacobiSym H.DK (r t h) = 1)
    (hPt : ∀ t h, basePointχ (hA t h) hcop hw hw0 = Pt)
    (hz : ∀ t (h : t + 1 ∈ Gs), (st (t + 1) h).z = L • zActOf (I t h) (hA t h)) :
    NoChainStageDataχ N U cm H c w Pt L where
  Gs := Gs
  hG := hG
  hpos := hpos
  st := st
  hc := hc
  I := I
  hAnc := hA
  hN := hN
  hw := hw
  hw0 := hw0
  hcop := hcop
  r := r
  hr := hr
  hd := hd
  hadm := hadm
  hspl := hspl
  hPt := hPt
  hz := hz
  J := fun t h => haveI := hr t h
    ncJCycleχAt (I t h) (hA t h) (hadm t h) (hspl t h) hw hw0 (hd t h) hcop (hPt t h)
  jay := fun t h k => haveI := hr t h
    Classical.choose (Ideal.Quotient.mk_surjective
    ((CMState.fibre0 (st (t + 1) h)).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (ncSelData N (t + 1)) 1).symm)
        (((ncJCycleχAt (I t h) (hA t h) (hadm t h) (hspl t h) hw hw0 (hd t h) hcop (hPt t h)).jG,
          (ncJCycleχAt (I t h) (hA t h) (hadm t h) (hspl t h) hw hw0 (hd t h) hcop (hPt t h)).jU,
          (ncJCycleχAt (I t h) (hA t h) (hadm t h) (hspl t h) hw hw0 (hd t h) hcop (hPt t h)).jL) :
            selT (ncFibreData N (t + 1)) 1))
      ((Fintype.equivFin (cD1 m0 m1 0)).symm k)))
  hjay := fun t h k => haveI := hr t h
    (Classical.choose_spec (Ideal.Quotient.mk_surjective
    ((CMState.fibre0 (st (t + 1) h)).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (ncSelData N (t + 1)) 1).symm)
        (((ncJCycleχAt (I t h) (hA t h) (hadm t h) (hspl t h) hw hw0 (hd t h) hcop (hPt t h)).jG,
          (ncJCycleχAt (I t h) (hA t h) (hadm t h) (hspl t h) hw hw0 (hd t h) hcop (hPt t h)).jU,
          (ncJCycleχAt (I t h) (hA t h) (hadm t h) (hspl t h) hw hw0 (hd t h) hcop (hPt t h)).jL) :
            selT (ncFibreData N (t + 1)) 1))
      ((Fintype.equivFin (cD1 m0 m1 0)).symm k)))).symm

end Wire

end ZInQ.Contrib.OneProof.HPcB
