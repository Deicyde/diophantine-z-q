import ZInQKernel.Contrib.OneProof.Ms3StageInverse.OldCondPkCoef
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.CondBridge
import ZInQKernel.Contrib.RC53Assist.DiskOrders.DegreeZero

/-!
# The comparison of the Kummer conditions above `2N`, degree zero

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986; the old conditions above `2N` are
retained, tex 3937–3938) and Lemma `ex:arith-local-kummer` (tex 3413–3438).

At a place `v ∈ P_K` of the stage support (and `h_x = 1`), the stage coefficient map carries the
`2`-adic Kummer condition into the finite-level Kummer condition of the stage
(`stageCoef_kummer_mem`), so it gives a coefficient map of condition complexes
(`kummerPkMap`). Its `A_s`-linear extension is bijective in degree zero (the condition is the
full degree-zero cochain module on both sides), and every finite coboundary lies in the image of
its degree-one component.

* `kummerPkMap` (definition);
* `kummerPkMap_zero_bijective` (PROVED);
* `kummerPkMap_boundaries` (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (TateS Lev levTop continuousSMul_lev)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerCondition tateKummerZ
  tateKummerZ_cocycle tateKummerCocycle)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (CoefficientComplexMap
  cocycleCoefficientComplexMap cochainCoefficientMap continuousCoefficientComplexMap)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (stageCoefLoc continuous_stageCoefLoc stageCoefLoc_smul_Pk
  coefCochain)
open scoped PowerSeries.WithPiTopology TensorProduct

attribute [local instance] levTop continuousSMul_lev

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) {v : HeightOneSpectrum (𝓞 C.K)} (hv : v ∈ P.Pk)
  (hv0 : v ∈ P.S₀ s)

/-- The two descriptions of the coefficient map on continuous cochains agree. PROVED. -/
theorem coefCochain_id_eq {k k' : Type} [CommRing k] [CommRing k'] (σ : k →+* k')
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
    [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M]
    {N : Type} [AddCommGroup N] [Module k' N] [DistribMulAction G N] [SMulCommClass G k' N]
    [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul k' N]
    (c : M →ₛₗ[σ] N) (hc : Continuous c) (n : ℕ) (z : contCochain k G M n) :
    coefCochain σ (ContinuousMonoidHom.id G) c hc n z = cochainCoefficientMap c hc n z :=
  rfl

/-- **The finite-level Kummer map of the stage at `v`**: `B(K̄_v)[2^s] → M_s`, for the local
twist `B`. Definition. -/
abbrev iotaPk :=
  ZInQ.Manuscript.RC.KummerMaps.kummerIotaS (P.hS s) ((Ecurve ℓ).baseChange C.K) s (P.sh s)
    (P.hs s) (P.hs0 s) (P.alphaF s s) ((P.full s).full s) ⟨v, P.hS s hv0⟩

include hv in
/-- The finite-level Kummer map is `G_v`-equivariant above `2N`. PROVED. -/
theorem iotaPk_smul : ∀ (σ : Gloc C.K v) t, iotaPk P s hv0 (σ • t) = σ • iotaPk P s hv0 t :=
  ZInQ.Manuscript.RC.KummerMaps.kummerIotaS_smul (P.hS s) ((Ecurve ℓ).baseChange C.K) s
    (P.sh s) (P.hs s) (P.hs0 s) (P.alphaF s s) ((P.full s).full s) ⟨v, P.hS s hv0⟩
    (ZInQ.Contrib.OneProof.Ms7Mx.E4.kpk_isLocallyQuadAt P s hv)

variable [DecidableEq (v.adicCompletion C.K)]
  [(ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
    ((Fam.h x : ℤ) : C.K) v).IsElliptic]

/-- **The comparison of the Kummer conditions above `2N`**: the stage coefficient map restricted
to the `2`-adic Kummer condition, into the finite-level Kummer condition of the stage.
Definition. -/
def kummerPkMap :
    CoefficientComplexMap (algebraMap ℤ_[2] (StageRing s))
      (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v)
      (cocycleCondition (kummerZ' (StageRing s) (iotaPk P s hv0))
        (kummerZ'_cocycle (StageRing s) (iotaPk P s hv0) (iotaPk_smul P s hv hv0))) :=
  cocycleCoefficientComplexMap (stageCoefLoc P hFull s v) (continuous_stageCoefLoc P hFull s v)
    (fun g t => (stageCoefLoc_smul_Pk P hFull s hh hSs hv g t).symm)
    (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v)
    (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v) _ _
    (fun z hz => ZInQ.Contrib.OneProof.Ms7Mx.E4.coefCochain_span_sup_mem
      (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v))
      (stageCoefLoc P hFull s v) (continuous_stageCoefLoc P hFull s v)
      (kummerZ' (StageRing s) (iotaPk P s hv0))
      (fun g t => stageCoefLoc_smul_Pk P hFull s hh hSs hv g t)
      (Set.range (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v))
      (by
        rintro _ ⟨Q, rfl⟩
        exact ZInQ.Contrib.OneProof.Ms7Mx.E4.stageCoef_kummer_mem P hFull s hh hv hv0 Q)
      z (Submodule.mem_sup_left hz))

/-- **The extended comparison followed by the inclusion of the target condition is the full
coefficient reduction after the inclusion of the source condition**, in every degree. PROVED. -/
theorem kummerPkMap_extend_comm (n : ℕ)
    (z : (ModuleCat.restrictScalars (algebraMap ℤ_[2] (StageRing s))).obj
      (ModuleCat.of (StageRing s) (StageRing s)) ⊗[ℤ_[2]]
        (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v).X n) :
    (cocycleConditionι (kummerZ' (StageRing s) (iotaPk P s hv0))
        (kummerZ'_cocycle (StageRing s) (iotaPk P s hv0) (iotaPk_smul P s hv hv0))).f n n rfl
        (((kummerPkMap P hFull s hh hSs hv hv0).extend.f n).hom z) =
      ((continuousCoefficientComplexMap (stageCoefLoc P hFull s v)
        (continuous_stageCoefLoc P hFull s v)
        (fun g t => (stageCoefLoc_smul_Pk P hFull s hh hSs hv g t).symm)).extend.f n).hom
        (LinearMap.lTensor _ ((cocycleConditionι (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v)
          (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v)).f n n rfl) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a c => rcases n with _ | _ | n <;> rfl
  | add x y hx hy =>
    exact (congrArg _ (map_add _ x y)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans ((map_add _ _ _).symm.trans
        (congrArg _ (map_add _ x y).symm))))

/-- **Degree zero**: the extended comparison is bijective (both conditions are the full
degree-zero cochain modules). PROVED. -/
theorem kummerPkMap_zero_bijective :
    Function.Bijective ((kummerPkMap P hFull s hh hSs hv hv0).extend.f 0).hom := by
  have hT := ZInQ.Contrib.RC53Assist.DiskOrders.cocycleConditionι_zero_bijective
    (kummerZ' (StageRing s) (iotaPk P s hv0))
    (kummerZ'_cocycle (StageRing s) (iotaPk P s hv0) (iotaPk_smul P s hv hv0))
  have hS := ZInQ.Contrib.RC53Assist.DiskOrders.cocycleConditionι_zero_bijective
    (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v)
    (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v)
  have hL : Function.Bijective (LinearMap.lTensor
      ((ModuleCat.restrictScalars (algebraMap ℤ_[2] (StageRing s))).obj
        (ModuleCat.of (StageRing s) (StageRing s)))
      ((cocycleConditionι (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v)
        (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v)).f 0 0 rfl)) :=
    (LinearEquiv.lTensor _ (LinearEquiv.ofBijective _ hS)).bijective
  have hF := (fullLocalStageReduction_bijective P hFull s hh hSs hv 0).comp hL
  constructor
  · intro a b hab
    apply hF.1
    have ha := kummerPkMap_extend_comm P hFull s hh hSs hv hv0 0 a
    have hb := kummerPkMap_extend_comm P hFull s hh hSs hv hv0 0 b
    exact ha.symm.trans ((congrArg _ hab).trans hb)
  · intro y
    obtain ⟨z, hz⟩ := hF.2 ((cocycleConditionι (kummerZ' (StageRing s) (iotaPk P s hv0))
      (kummerZ'_cocycle (StageRing s) (iotaPk P s hv0) (iotaPk_smul P s hv hv0))).f 0 0 rfl y)
    refine ⟨z, hT.1 ?_⟩
    exact (kummerPkMap_extend_comm P hFull s hh hSs hv hv0 0 z).trans hz

omit [(ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
    ((Fam.h x : ℤ) : C.K) v).IsElliptic] in
/-- **Saturation**: the inclusion of the `2`-adic Kummer condition into the local cochains stays
injective after extension of scalars to `A_s` (the quotient is torsion-free, hence flat).
PROVED. -/
theorem tk_lTensor_injective :
    Function.Injective (LinearMap.lTensor
      ((ModuleCat.restrictScalars (algebraMap ℤ_[2] (StageRing s))).obj
        (ModuleCat.of (StageRing s) (StageRing s)))
      ((cocycleConditionι (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v)
        (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v)).f 1 1 rfl)) := by
  let U := ZInQ.Contrib.RC53Assist.CalibrationShape.localKummerLattice
    ((Ecurve ℓ).baseChange C.K) hFull v
  have := ZInQ.Contrib.RC53Assist.CalibrationShape.localKummer_quotient_torsionFree
    ((Ecurve ℓ).baseChange C.K) hFull v
  have h := ZInQ.Contrib.RC53Assist.CalibrationModel.tensor_kernel_injective
    ((ModuleCat.restrictScalars (algebraMap ℤ_[2] (StageRing s))).obj
      (ModuleCat.of (StageRing s) (StageRing s))) U.mkQ U.mkQ_surjective
  rw [Submodule.ker_mkQ] at h
  exact h

/-- **Degree one, injectivity**: by saturation and the bijectivity of the full coefficient
reduction. PROVED. -/
theorem kummerPkMap_one_injective :
    Function.Injective ((kummerPkMap P hFull s hh hSs hv hv0).extend.f 1).hom := by
  have hF := (fullLocalStageReduction_bijective P hFull s hh hSs hv 1).1.comp
    (tk_lTensor_injective hFull s (v := v))
  intro a b hab
  apply hF
  have ha := kummerPkMap_extend_comm P hFull s hh hSs hv hv0 1 a
  have hb := kummerPkMap_extend_comm P hFull s hh hSs hv hv0 1 b
  exact ha.symm.trans ((congrArg _ hab).trans hb)

omit [(ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
    ((Fam.h x : ℤ) : C.K) v).IsElliptic] in
include hh hv in
/-- **The reduction of a `2`-adic Kummer cocycle is the finite-level Kummer cocycle of the
corresponding point of the local twist, plus a coboundary** (tex 3413–3438). PROVED. -/
theorem stageCoef_kummer_eq [(ZInQ.Manuscript.RC.KummerMaps.localTwist
      ((Ecurve ℓ).baseChange C.K) ((Fam.h x : ℤ) : C.K) v).IsElliptic]
    (Q : (((Ecurve ℓ).baseChange C.K).baseChange (v.adicCompletion C.K)).toAffine.Point)
    (Q' : (ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
      ((Fam.h x : ℤ) : C.K) v).toAffine.Point)
    (hQ' : basePt _ _ Q' = (ZInQ.Manuscript.RC.KummerMaps.twistPt _ _ two_ne_zero
      (ZInQ.Manuscript.RC.KummerMaps.localSqrt_ne_zero (P.sh s) (P.hs0 s) v)
      (ZInQ.Manuscript.RC.KummerMaps.localSqrt_sq (P.sh s) (P.hs s) v)).symm (basePt _ _ Q)) :
    kummerCocycleIn (iotaPk P s hv0) (1 : StageRing s) Q' +
        contD (StageRing s) (Gloc C.K v) (ResMod (locMap C.K (P.S s) v) (famM P s s)) 0
          (constCochain (iotaPk P s hv0 (ZInQ.Contrib.OneProof.Ms7Mx.E4.kpkDiff
            (ZInQ.Contrib.OneProof.Ms7Mx.E4.kpk_nsmul_twist_symm _ _ _ _
              ((ZInQ.Manuscript.RC53Assist.CentralKummer.isDivTower_divTower _ _ Q).two_pow_smul s)
              hQ')))) =
      coefCochain (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v))
        (stageCoefLoc P hFull s v) (continuous_stageCoefLoc P hFull s v) 1
        (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v Q) := by
  have hsign := ZInQ.Contrib.OneProof.Ms7Mx.E4.kpk_twistSign P s hh v
  have hR := (ZInQ.Manuscript.RC53Assist.CentralKummer.isDivTower_divTower _ _ Q).two_pow_smul s
  have hR' := ZInQ.Contrib.OneProof.Ms7Mx.E4.kpk_nsmul_twist_symm _ _ _ _ hR hQ'
  have hι := iotaPk_smul P s hv hv0
  apply Subtype.ext
  funext g
  refine Eq.trans (b := iotaPk P s hv0 (kummerFunOf _ _ (2 ^ s) hR' (g 0))) ?_ ?_
  · refine Eq.trans (b := cfun (kummerCocycleIn (iotaPk P s hv0) (1 : StageRing s) Q') g +
      cfun (contD (StageRing s) (Gloc C.K v) _ 0 (constCochain (iotaPk P s hv0
        (ZInQ.Contrib.OneProof.Ms7Mx.E4.kpkDiff hR')))) g) rfl ?_
    rw [cfun_contD_constCochain, cfun_kummerCocycleIn, one_smul, ← hι, ← map_sub (iotaPk P s hv0),
      ← map_add (iotaPk P s hv0), ← ZInQ.Contrib.OneProof.Ms7Mx.E4.kpk_kummerFunOf_eq]
  · change iotaPk P s hv0 (kummerFunOf _ _ (2 ^ s) hR' (g 0)) =
      ZInQ.Contrib.OneProof.Ms7Mx.E4.famMk P s
        ((1 : ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s) ⊗ₜ[ℤ]
          ZInQ.Contrib.OneProof.Ms7Mx.E4.stageTors P hFull s
            ((ZInQ.Manuscript.RC.KummerMaps.compTorsEquiv ((Ecurve ℓ).baseChange C.K) (2 ^ s)
              (hFull s) v).symm (kummerFunOf _ _ (2 ^ s) hR (g 0))))
    rw [ZInQ.Contrib.OneProof.Ms7Mx.E4.kpk_stageTors_symm,
      ← ZInQ.Contrib.OneProof.Ms7Mx.E4.kpk_twistTors_kummerFunOf _ _ _ _ hsign hR hQ']
    rfl

omit [(Ecurve ℓ).IsElliptic] [(ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
    ((Fam.h x : ℤ) : C.K) v).IsElliptic] in
include hh in
/-- **Every point of the local twist comes from a point of `E(K_v)`** (Galois descent through
the equivariant twist identification at `h_x = 1`). PROVED. -/
theorem exists_point_of_twist
    (Q' : (ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
      ((Fam.h x : ℤ) : C.K) v).toAffine.Point) :
    ∃ Q : (((Ecurve ℓ).baseChange C.K).baseChange (v.adicCompletion C.K)).toAffine.Point,
      basePt _ _ Q' = (ZInQ.Manuscript.RC.KummerMaps.twistPt _ _ two_ne_zero
        (ZInQ.Manuscript.RC.KummerMaps.localSqrt_ne_zero (P.sh s) (P.hs0 s) v)
        (ZInQ.Manuscript.RC.KummerMaps.localSqrt_sq (P.sh s) (P.hs s) v)).symm (basePt _ _ Q) := by
  have hsign := ZInQ.Contrib.OneProof.Ms7Mx.E4.kpk_twistSign P s hh v
  obtain ⟨Q, hQ⟩ := exists_basePt_of_fixed (fun σ => by
    rw [← ZInQ.Contrib.OneProof.Ms7Mx.E4.kpk_twistPt_smul _ _ _ _ hsign, smul_basePt] :
    ∀ σ, σ • (ZInQ.Manuscript.RC.KummerMaps.twistPt _ _ two_ne_zero
        (ZInQ.Manuscript.RC.KummerMaps.localSqrt_ne_zero (P.sh s) (P.hs0 s) v)
        (ZInQ.Manuscript.RC.KummerMaps.localSqrt_sq (P.sh s) (P.hs s) v)) (basePt _ _ Q') =
      (ZInQ.Manuscript.RC.KummerMaps.twistPt _ _ two_ne_zero
        (ZInQ.Manuscript.RC.KummerMaps.localSqrt_ne_zero (P.sh s) (P.hs0 s) v)
        (ZInQ.Manuscript.RC.KummerMaps.localSqrt_sq (P.sh s) (P.hs s) v)) (basePt _ _ Q'))
  exact ⟨Q, by rw [hQ, AddEquiv.symm_apply_apply]⟩

/-- Degree-zero surjectivity, on the cochain-complex side. PROVED. -/
theorem kummerPkMap_zero_surj (c : contCochain (StageRing s) (Gloc C.K v)
    (ResMod (locMap C.K (P.S s) v) (famM P s s)) 0) :
    ∃ z0, ((kummerPkMap P hFull s hh hSs hv hv0).extend.f 0).hom z0 =
      ofCondZeroCC (kummerZ' (StageRing s) (iotaPk P s hv0))
        (kummerZ'_cocycle (StageRing s) (iotaPk P s hv0) (iotaPk_smul P s hv hv0)) c :=
  (kummerPkMap_zero_bijective P hFull s hh hSs hv hv0).2 _

/-- The chain-map square of the extended comparison from degree zero to degree one. PROVED. -/
theorem kummerPkMap_square (z0 : (ModuleCat.restrictScalars (algebraMap ℤ_[2] (StageRing s))).obj
      (ModuleCat.of (StageRing s) (StageRing s)) ⊗[ℤ_[2]]
        (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v).X 0) :
    ((kummerPkMap P hFull s hh hSs hv hv0).extend.f 1).hom
      (((ZInQ.Manuscript.RC53Assist.CentralSelmer.scalarChangedComplex
        (algebraMap ℤ_[2] (StageRing s))
        (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v).toCC).d 0 1).hom z0) =
    ((cocycleCondition (kummerZ' (StageRing s) (iotaPk P s hv0))
        (kummerZ'_cocycle (StageRing s) (iotaPk P s hv0) (iotaPk_smul P s hv hv0))).toCC.d 0 1).hom
      (((kummerPkMap P hFull s hh hSs hv hv0).extend.f 0).hom z0) :=
  (congrArg (fun f => ModuleCat.Hom.hom f z0)
    ((kummerPkMap P hFull s hh hSs hv hv0).extend.comm 0 1)).symm

/-- A finite Kummer cocycle with coefficient `a` is `a` times the one with coefficient `1`.
PROVED. -/
theorem kummerCocycleIn_eq_smul {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {B : WeierstrassCurve F} [B.IsElliptic] {m : ℕ} [NeZero m] {k : Type} [CommRing k] {M : Type}
    [AddCommGroup M] [Module k M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
    [SMulCommClass (Field.absoluteGaloisGroup F) k M] [TopologicalSpace M] [DiscreteTopology M]
    (ι : TorsAlg F B m →+ M) (a : k) (Q : B.toAffine.Point) :
    kummerCocycleIn ι a Q = a • kummerCocycleIn ι (1 : k) Q := by
  apply Subtype.ext
  funext g
  change a • ι (kummerFun F B m Q (g 0)) = a • ((1 : k) • ι (kummerFun F B m Q (g 0)))
  rw [one_smul]

/-- **The extended comparison in degree one on `1 ⊗ (the 2-adic Kummer cocycle of Q)`** is the
stage reduction of that cocycle. PROVED. -/
private theorem kummerPkMap_extend_one_tmul
    (Q : (((Ecurve ℓ).baseChange C.K).baseChange (v.adicCompletion C.K)).toAffine.Point) :
    (condOneCC (kummerZ' (StageRing s) (iotaPk P s hv0))
      (kummerZ'_cocycle (StageRing s) (iotaPk P s hv0) (iotaPk_smul P s hv hv0))
      (((kummerPkMap P hFull s hh hSs hv hv0).extend.f 1).hom
        ((show ↑((ModuleCat.restrictScalars (algebraMap ℤ_[2] (StageRing s))).obj
          (ModuleCat.of (StageRing s) (StageRing s))) from (1 : StageRing s)) ⊗ₜ[ℤ_[2]]
        ofCondOneCC (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v)
          (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v)
          ⟨tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v Q,
            Submodule.mem_sup_left (Submodule.subset_span ⟨Q, rfl⟩)⟩)) :
        contCochain (StageRing s) (Gloc C.K v) (ResMod (locMap C.K (P.S s) v) (famM P s s)) 1) =
      coefCochain (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v))
        (stageCoefLoc P hFull s v) (continuous_stageCoefLoc P hFull s v) 1
        (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v Q) :=
  one_smul _ _

omit [(ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
    ((Fam.h x : ℤ) : C.K) v).IsElliptic] in
include hh in
/-- The image of `1 ⊗ (the 2-adic Kummer cocycle of Q)` differs from the finite Kummer cocycle of
the matching point `Q'` of the local twist by a coboundary. PROVED. -/
private theorem kummerPkMap_gen_one_aux [(ZInQ.Manuscript.RC.KummerMaps.localTwist
      ((Ecurve ℓ).baseChange C.K) ((Fam.h x : ℤ) : C.K) v).IsElliptic]
    (Q : (((Ecurve ℓ).baseChange C.K).baseChange (v.adicCompletion C.K)).toAffine.Point)
    (Q' : (ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
      ((Fam.h x : ℤ) : C.K) v).toAffine.Point)
    (hQ' : basePt _ _ Q' = (ZInQ.Manuscript.RC.KummerMaps.twistPt _ _ two_ne_zero
      (ZInQ.Manuscript.RC.KummerMaps.localSqrt_ne_zero (P.sh s) (P.hs0 s) v)
      (ZInQ.Manuscript.RC.KummerMaps.localSqrt_sq (P.sh s) (P.hs s) v)).symm (basePt _ _ Q)) :
    (condOneCC (kummerZ' (StageRing s) (iotaPk P s hv0))
        (kummerZ'_cocycle (StageRing s) (iotaPk P s hv0) (iotaPk_smul P s hv hv0))
        (((kummerPkMap P hFull s hh hSs hv hv0).extend.f 1).hom
          ((show ↑((ModuleCat.restrictScalars (algebraMap ℤ_[2] (StageRing s))).obj
            (ModuleCat.of (StageRing s) (StageRing s))) from (1 : StageRing s)) ⊗ₜ[ℤ_[2]]
          ofCondOneCC (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v)
            (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v)
            ⟨tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v Q,
              Submodule.mem_sup_left (Submodule.subset_span ⟨Q, rfl⟩)⟩)) :
          contCochain (StageRing s) (Gloc C.K v) (ResMod (locMap C.K (P.S s) v) (famM P s s)) 1) -
        kummerCocycleIn (iotaPk P s hv0) (1 : StageRing s) Q' ∈
      contB1 (StageRing s) (Gloc C.K v) (ResMod (locMap C.K (P.S s) v) (famM P s s)) := by
  rw [kummerPkMap_extend_one_tmul P hFull s hh hSs hv hv0 Q,
    sub_eq_iff_eq_add'.mpr (stageCoef_kummer_eq P hFull s hh hv hv0 Q Q' hQ').symm]
  exact (mem_contB1_iff _).2 ⟨_, rfl⟩

omit [(ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
    ((Fam.h x : ℤ) : C.K) v).IsElliptic] in
include hh in
/-- **Each finite Kummer cocycle with coefficient `1` is in the image in degree one, up to a
coboundary.** PROVED. -/
theorem kummerPkMap_gen_one [(ZInQ.Manuscript.RC.KummerMaps.localTwist
      ((Ecurve ℓ).baseChange C.K) ((Fam.h x : ℤ) : C.K) v).IsElliptic]
    (Q' : (ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
      ((Fam.h x : ℤ) : C.K) v).toAffine.Point) :
    ∃ z, (condOneCC (kummerZ' (StageRing s) (iotaPk P s hv0))
        (kummerZ'_cocycle (StageRing s) (iotaPk P s hv0) (iotaPk_smul P s hv hv0))
        (((kummerPkMap P hFull s hh hSs hv hv0).extend.f 1).hom z) :
          contCochain (StageRing s) (Gloc C.K v) (ResMod (locMap C.K (P.S s) v) (famM P s s)) 1) -
        kummerCocycleIn (iotaPk P s hv0) (1 : StageRing s) Q' ∈
      contB1 (StageRing s) (Gloc C.K v) (ResMod (locMap C.K (P.S s) v) (famM P s s)) :=
  (exists_point_of_twist P s hh Q').elim fun Q hQ' =>
    ⟨_, kummerPkMap_gen_one_aux P hFull s hh hSs hv hv0 Q Q' hQ'⟩

/-- **The finite Kummer span is spanned by the cocycles with coefficient `1`.** PROVED. -/
theorem kummerZ'_eq_span_one {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {B : WeierstrassCurve F} [B.IsElliptic] {m : ℕ} [NeZero m] (k : Type) [CommRing k] {M : Type}
    [AddCommGroup M] [Module k M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
    [SMulCommClass (Field.absoluteGaloisGroup F) k M] [TopologicalSpace M] [DiscreteTopology M]
    (ι : TorsAlg F B m →+ M) :
    kummerZ' k ι = Submodule.span k (Set.range fun Q : B.toAffine.Point =>
      kummerCocycleIn ι (1 : k) Q) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, Q⟩, rfl⟩
    change kummerCocycleIn ι a Q ∈ _
    rw [kummerCocycleIn_eq_smul ι a Q]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨Q, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨Q, rfl⟩
    exact Submodule.subset_span ⟨((1 : k), Q), rfl⟩

omit [(ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
    ((Fam.h x : ℤ) : C.K) v).IsElliptic] in
include hh in
/-- **The extended comparison is surjective in degree one.** PROVED. -/
theorem kummerPkMap_one_surjective [(ZInQ.Manuscript.RC.KummerMaps.localTwist
      ((Ecurve ℓ).baseChange C.K) ((Fam.h x : ℤ) : C.K) v).IsElliptic] :
    Function.Surjective ((kummerPkMap P hFull s hh hSs hv hv0).extend.f 1).hom :=
  surjective_of_generators (kummerZ' (StageRing s) (iotaPk P s hv0))
    (kummerZ'_cocycle (StageRing s) (iotaPk P s hv0) (iotaPk_smul P s hv hv0))
    ((ZInQ.Manuscript.RC53Assist.CentralSelmer.scalarChangedComplex
      (algebraMap ℤ_[2] (StageRing s))
      (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v).toCC).d 0 1).hom
    ((kummerPkMap P hFull s hh hSs hv hv0).extend.f 0).hom
    ((kummerPkMap P hFull s hh hSs hv hv0).extend.f 1).hom
    (kummerPkMap_square P hFull s hh hSs hv hv0)
    (kummerPkMap_zero_bijective P hFull s hh hSs hv hv0).2
    _ (kummerZ'_eq_span_one (StageRing s) (iotaPk P s hv0)) (by
      rintro _ ⟨Q', rfl⟩
      exact kummerPkMap_gen_one P hFull s hh hSs hv hv0 Q')

omit [(ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
    ((Fam.h x : ℤ) : C.K) v).IsElliptic] in
/-- **The extended comparison is bijective in degree one.** PROVED. -/
theorem kummerPkMap_one_bijective [(ZInQ.Manuscript.RC.KummerMaps.localTwist
      ((Ecurve ℓ).baseChange C.K) ((Fam.h x : ℤ) : C.K) v).IsElliptic] :
    Function.Bijective ((kummerPkMap P hFull s hh hSs hv hv0).extend.f 1).hom :=
  ⟨kummerPkMap_one_injective P hFull s hh hSs hv hv0,
    kummerPkMap_one_surjective P hFull s hh hSs hv hv0⟩

end ZInQ.Contrib.OneProof.Ms3StageInverse
