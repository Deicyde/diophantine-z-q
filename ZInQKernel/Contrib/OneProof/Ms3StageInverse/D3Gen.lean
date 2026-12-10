import ZInQKernel.Contrib.OneProof.Ms3StageInverse.OldCondPk
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.FibreLev

/-!
# The comparison of the Kummer conditions above `2N`, over an abstract coefficient map

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986; the old conditions above `2N` are
retained, tex 3937–3938), Lemma `ex:arith-local-kummer` (tex 3413–3438) and (5.7c)
(tex 5315–5335).

The comparison of the `2`-adic Kummer condition at a place `v` with a finite-level Kummer
condition, for an abstract coefficient map `c : T₂E → N` (semilinear over `ℤ₂ → A_s`, continuous,
`G_v`-equivariant) and an abstract finite Kummer map `ι : B(K̄_v)[2^s] → N` (equivariant), with
named hypotheses:

* `hmem`: `c` carries the `2`-adic Kummer cocycles into the finite Kummer span up to coboundaries;
* `e`, `he`: `N ≅ A_s ⊗ E[2^s]` with `c t = e (1 ⊗ (t mod 2^s))`;
* `hgen`: every finite Kummer cocycle with coefficient `1` is the image of a `2`-adic one, up to a
  coboundary.

Results:

* `kummerPkMapG` (definition), `kummerPkMapG_zero_bijective`, `kummerPkMapG_one_bijective`;
* `fibreLevEquivG` (definition), `fibreLevEquivG_tmul`, `fibreLevEquivG_smul`: the stage module on
  the fibre `t = 0`, for any `A_s`-module `M ≅ A_s ⊗ E[2^s]`;
* the presentation versions as instances: `kummerPkMap_eq_G`, `hgen_of_presentation`,
  `kummerPkMap_zero_bijective_G`, `kummerPkMap_one_bijective_G`, `fibreLevEquiv_eq_G`.

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.D3G

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (TateS Lev levTop continuousSMul_lev)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerCondition tateKummerZ
  tateKummerZ_cocycle tateKummerCocycle)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (CoefficientComplexMap
  cocycleCoefficientComplexMap continuousCoefficientComplexMap)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (coefCochain)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz)
open ZInQ.Contrib.OneProof.Ms3StageInverse (condOneCC ofCondOneCC ofCondZeroCC
  surjective_of_generators kummerZ'_eq_span_one tk_lTensor_injective algebraMap_two_pow_stage)
open scoped PowerSeries.WithPiTopology TensorProduct

attribute [local instance] levTop continuousSMul_lev

section Core

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)
  (v : HeightOneSpectrum (𝓞 C.K)) [DecidableEq (v.adicCompletion C.K)]
  {N : Type} [AddCommGroup N] [Module (StageRing s) N] [DistribMulAction (Gloc C.K v) N]
  [SMulCommClass (Gloc C.K v) (StageRing s) N] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousAdd N] [ContinuousConstSMul (StageRing s) N] [ContinuousSMul (Gloc C.K v) N]
  (c : ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K)) →ₛₗ[
    algebraMap ℤ_[2] (StageRing s)] N)
  (hc : Continuous c) (hcg : ∀ (g : Gloc C.K v) t, g • c t = c (g • t))
  {B : WeierstrassCurve (v.adicCompletion C.K)} [B.IsElliptic]
  (ι : TorsAlg (v.adicCompletion C.K) B (2 ^ s) →+ N)
  (hι : ∀ (σ : Gloc C.K v) t, ι (σ • t) = σ • ι t)
  (hmem : ∀ Q, coefCochain (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v))
    c hc 1 (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v Q) ∈
      kummerZ' (StageRing s) ι ⊔ contB1 (StageRing s) (Gloc C.K v) N)

/-- **The comparison of the Kummer conditions** for an abstract coefficient map: `c` restricted to
the `2`-adic Kummer condition, into the finite Kummer condition of `ι`. Definition. -/
def kummerPkMapG :
    CoefficientComplexMap (algebraMap ℤ_[2] (StageRing s))
      (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v)
      (cocycleCondition (kummerZ' (StageRing s) ι) (kummerZ'_cocycle (StageRing s) ι hι)) :=
  cocycleCoefficientComplexMap c hc (fun g t => (hcg g t).symm)
    (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v)
    (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v) _ _
    (fun z hz => ZInQ.Contrib.OneProof.Ms7Mx.E4.coefCochain_span_sup_mem
      (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v)) c hc
      (kummerZ' (StageRing s) ι) (fun g t => hcg g t)
      (Set.range (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v))
      (by
        rintro _ ⟨Q, rfl⟩
        exact hmem Q)
      z (Submodule.mem_sup_left hz))

variable (e : StageRing s ⊗[ℤ] ResMod (locMap C.K S v) (Lev C.K S ((Ecurve ℓ).baseChange C.K) s)
    ≃ₗ[StageRing s] N)
  (he : ∀ t, c t = e ((1 : StageRing s) ⊗ₜ[ℤ]
    ZInQ.Contrib.RC53Assist.Finiteness.projLevRes (locMap C.K S v) s t))

omit [DecidableEq (v.adicCompletion C.K)] in
include hFull he in
/-- **The coefficient reduction of the local cochains is an isomorphism** in every degree.
PROVED. -/
theorem fullLocalReductionG_bijective (m : ℤ) :
    Function.Bijective ((continuousCoefficientComplexMap c hc
      (fun g t => (hcg g t).symm)).extend.f m).hom := by
  have : ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) :=
    ⟨hFull⟩
  exact ZInQ.Contrib.RC53Assist.CalibrationShape.continuousReduction_bijective
    (ZInQ.Contrib.RC53Assist.Finiteness.isTwoAdicLimit_tateRes C.K S
      ((Ecurve ℓ).baseChange C.K) (locMap C.K S v)) s c hc (fun g t => (hcg g t).symm) e he
    (algebraMap_two_pow_stage s) m

/-- The extended comparison followed by the inclusion of the target condition is the full
coefficient reduction after the inclusion of the source condition. PROVED. -/
theorem kummerPkMapG_extend_comm (n : ℕ)
    (z : (ModuleCat.restrictScalars (algebraMap ℤ_[2] (StageRing s))).obj
      (ModuleCat.of (StageRing s) (StageRing s)) ⊗[ℤ_[2]]
        (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v).X n) :
    (cocycleConditionι (kummerZ' (StageRing s) ι) (kummerZ'_cocycle (StageRing s) ι hι)).f n n rfl
        (((kummerPkMapG hFull s v c hc hcg ι hι hmem).extend.f n).hom z) =
      ((continuousCoefficientComplexMap c hc (fun g t => (hcg g t).symm)).extend.f n).hom
        (LinearMap.lTensor _ ((cocycleConditionι (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v)
          (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v)).f n n rfl) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a c => rcases n with _ | _ | n <;> rfl
  | add x y hx hy =>
    exact (congrArg _ (map_add _ x y)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans ((map_add _ _ _).symm.trans
        (congrArg _ (map_add _ x y).symm))))

include he in
/-- **Degree zero**: the extended comparison is bijective. PROVED. -/
theorem kummerPkMapG_zero_bijective :
    Function.Bijective ((kummerPkMapG hFull s v c hc hcg ι hι hmem).extend.f 0).hom := by
  have hT := ZInQ.Contrib.RC53Assist.DiskOrders.cocycleConditionι_zero_bijective
    (kummerZ' (StageRing s) ι) (kummerZ'_cocycle (StageRing s) ι hι)
  have hS := ZInQ.Contrib.RC53Assist.DiskOrders.cocycleConditionι_zero_bijective
    (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v)
    (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v)
  have hL : Function.Bijective (LinearMap.lTensor
      ((ModuleCat.restrictScalars (algebraMap ℤ_[2] (StageRing s))).obj
        (ModuleCat.of (StageRing s) (StageRing s)))
      ((cocycleConditionι (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v)
        (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v)).f 0 0 rfl)) :=
    (LinearEquiv.lTensor _ (LinearEquiv.ofBijective _ hS)).bijective
  have hF := (fullLocalReductionG_bijective hFull s v c hc hcg e he 0).comp hL
  constructor
  · intro a b hab
    apply hF.1
    have ha := kummerPkMapG_extend_comm hFull s v c hc hcg ι hι hmem 0 a
    have hb := kummerPkMapG_extend_comm hFull s v c hc hcg ι hι hmem 0 b
    exact ha.symm.trans ((congrArg _ hab).trans hb)
  · intro y
    obtain ⟨z, hz⟩ := hF.2 ((cocycleConditionι (kummerZ' (StageRing s) ι)
      (kummerZ'_cocycle (StageRing s) ι hι)).f 0 0 rfl y)
    refine ⟨z, hT.1 ?_⟩
    exact (kummerPkMapG_extend_comm hFull s v c hc hcg ι hι hmem 0 z).trans hz

include he in
/-- **Degree one, injectivity.** PROVED. -/
theorem kummerPkMapG_one_injective :
    Function.Injective ((kummerPkMapG hFull s v c hc hcg ι hι hmem).extend.f 1).hom := by
  have hF := (fullLocalReductionG_bijective hFull s v c hc hcg e he 1).1.comp
    (tk_lTensor_injective hFull s (v := v))
  intro a b hab
  apply hF
  have ha := kummerPkMapG_extend_comm hFull s v c hc hcg ι hι hmem 1 a
  have hb := kummerPkMapG_extend_comm hFull s v c hc hcg ι hι hmem 1 b
  exact ha.symm.trans ((congrArg _ hab).trans hb)

/-- The chain-map square of the extended comparison from degree zero to degree one. PROVED. -/
theorem kummerPkMapG_square (z0 : (ModuleCat.restrictScalars (algebraMap ℤ_[2] (StageRing s))).obj
      (ModuleCat.of (StageRing s) (StageRing s)) ⊗[ℤ_[2]]
        (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v).X 0) :
    ((kummerPkMapG hFull s v c hc hcg ι hι hmem).extend.f 1).hom
      (((ZInQ.Manuscript.RC53Assist.CentralSelmer.scalarChangedComplex
        (algebraMap ℤ_[2] (StageRing s))
        (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v).toCC).d 0 1).hom z0) =
    ((cocycleCondition (kummerZ' (StageRing s) ι) (kummerZ'_cocycle (StageRing s) ι hι)).toCC.d
      0 1).hom (((kummerPkMapG hFull s v c hc hcg ι hι hmem).extend.f 0).hom z0) :=
  (congrArg (fun f => ModuleCat.Hom.hom f z0)
    ((kummerPkMapG hFull s v c hc hcg ι hι hmem).extend.comm 0 1)).symm

/-- The element `1 ⊗ (the 2-adic Kummer cocycle of Q)` of the extended source in degree one. -/
abbrev kummerOneG (Q : (((Ecurve ℓ).baseChange C.K).baseChange
    (v.adicCompletion C.K)).toAffine.Point) :
    (ModuleCat.restrictScalars (algebraMap ℤ_[2] (StageRing s))).obj
      (ModuleCat.of (StageRing s) (StageRing s)) ⊗[ℤ_[2]]
        (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v).toCC.X 1 :=
  (show ↑((ModuleCat.restrictScalars (algebraMap ℤ_[2] (StageRing s))).obj
      (ModuleCat.of (StageRing s) (StageRing s))) from (1 : StageRing s)) ⊗ₜ[ℤ_[2]]
    ofCondOneCC (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v)
      (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v)
      ⟨tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v Q,
        Submodule.mem_sup_left (Submodule.subset_span ⟨Q, rfl⟩)⟩

/-- The image of `kummerOneG Q` is the reduction of the `2`-adic Kummer cocycle. PROVED. -/
theorem kummerPkMapG_kummerOne (Q : (((Ecurve ℓ).baseChange C.K).baseChange
    (v.adicCompletion C.K)).toAffine.Point) :
    (condOneCC (kummerZ' (StageRing s) ι) (kummerZ'_cocycle (StageRing s) ι hι)
        (((kummerPkMapG hFull s v c hc hcg ι hι hmem).extend.f 1).hom
          (kummerOneG hFull s v Q)) : contCochain (StageRing s) (Gloc C.K v) N 1) =
      coefCochain (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v)) c hc 1
        (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v Q) :=
  one_smul _ _

variable (hgen : ∀ Q' : B.toAffine.Point, ∃ Q, coefCochain (algebraMap ℤ_[2] (StageRing s))
    (ContinuousMonoidHom.id (Gloc C.K v)) c hc 1
    (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v Q) -
      kummerCocycleIn ι (1 : StageRing s) Q' ∈ contB1 (StageRing s) (Gloc C.K v) N)

include hgen in
/-- **Each finite Kummer cocycle with coefficient `1` is in the image in degree one, up to a
coboundary.** PROVED. -/
theorem kummerPkMapG_gen_one (Q' : B.toAffine.Point) :
    ∃ z, (condOneCC (kummerZ' (StageRing s) ι) (kummerZ'_cocycle (StageRing s) ι hι)
        (((kummerPkMapG hFull s v c hc hcg ι hι hmem).extend.f 1).hom z) :
          contCochain (StageRing s) (Gloc C.K v) N 1) -
        kummerCocycleIn ι (1 : StageRing s) Q' ∈ contB1 (StageRing s) (Gloc C.K v) N := by
  obtain ⟨Q, hQ⟩ := hgen Q'
  exact ⟨kummerOneG hFull s v Q,
    (kummerPkMapG_kummerOne hFull s v c hc hcg ι hι hmem Q).symm ▸ hQ⟩

include he hgen in
/-- **Degree one**: the extended comparison is bijective. PROVED. -/
theorem kummerPkMapG_one_bijective :
    Function.Bijective ((kummerPkMapG hFull s v c hc hcg ι hι hmem).extend.f 1).hom :=
  ⟨kummerPkMapG_one_injective hFull s v c hc hcg ι hι hmem e he,
    surjective_of_generators (kummerZ' (StageRing s) ι) (kummerZ'_cocycle (StageRing s) ι hι)
      ((ZInQ.Manuscript.RC53Assist.CentralSelmer.scalarChangedComplex
        (algebraMap ℤ_[2] (StageRing s))
        (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v).toCC).d 0 1).hom
      ((kummerPkMapG hFull s v c hc hcg ι hι hmem).extend.f 0).hom
      ((kummerPkMapG hFull s v c hc hcg ι hι hmem).extend.f 1).hom
      (kummerPkMapG_square hFull s v c hc hcg ι hι hmem)
      (kummerPkMapG_zero_bijective hFull s v c hc hcg ι hι hmem e he).2
      _ (kummerZ'_eq_span_one (StageRing s) ι) (by
        rintro _ ⟨Q', rfl⟩
        exact kummerPkMapG_gen_one hFull s v c hc hcg ι hι hmem hgen Q')⟩

end Core

section Fibre

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  {S : Set (HeightOneSpectrum (𝓞 C.K))} (s : ℕ)
  {M : Type} [AddCommGroup M] [Module (StageRing s) M]
  (e : StageRing s ⊗[ℤ] Lev C.K S ((Ecurve ℓ).baseChange C.K) s ≃ₗ[StageRing s] M)

/-- **The stage module on the fibre `t = 0`**, for any `A_s`-module `M ≅ A_s ⊗ E[2^s]`:
`Rz s ⊗[A_s] M ≃ CoefMod (Rz s) 1 (Lev s)`. Definition. -/
def fibreLevEquivG :
    letI := (fib0 s).toAlgebra
    Rz s ⊗[StageRing s] M ≃ₗ[Rz s]
      CoefMod (Rz s) (1 : GKS C.K S →* (Rz s)ˣ) (Lev C.K S ((Ecurve ℓ).baseChange C.K) s) :=
  letI := (fib0 s).toAlgebra
  letI : @IsScalarTower ℤ (StageRing s) (Rz s) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun n => RingHom.congr_fun (Subsingleton.elim
      (algebraMap ℤ (Rz s)) ((algebraMap (StageRing s) (Rz s)).comp (algebraMap ℤ (StageRing s)))) n
  ((LinearEquiv.baseChange (StageRing s) (Rz s) _ _ e.symm).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ (StageRing s) (Rz s) (Rz s)
      (Lev C.K S ((Ecurve ℓ).baseChange C.K) s))).trans
    (CoefMod.equiv (Rz s) 1 (Lev C.K S ((Ecurve ℓ).baseChange C.K) s))

omit [(Ecurve ℓ).IsElliptic] in
/-- The fibre equivalence on elementary tensors. PROVED. -/
theorem fibreLevEquivG_tmul (b : Rz s) (a : StageRing s)
    (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) s) :
    letI := (fib0 s).toAlgebra
    fibreLevEquivG s e (b ⊗ₜ[StageRing s] e (a ⊗ₜ[ℤ] l)) =
      CoefMod.equiv (Rz s) 1 (Lev C.K S ((Ecurve ℓ).baseChange C.K) s)
        ((b * fib0 s a) ⊗ₜ[ℤ] l) := by
  let _ : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra
  have _ : @IsScalarTower ℤ (StageRing s) (Rz s) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun n => RingHom.congr_fun (Subsingleton.elim
      (algebraMap ℤ (Rz s)) ((algebraMap (StageRing s) (Rz s)).comp (algebraMap ℤ (StageRing s)))) n
  change CoefMod.equiv (Rz s) 1 _ (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ
    (StageRing s) (Rz s) (Rz s) _ (LinearEquiv.baseChange (StageRing s) (Rz s) _ _
      e.symm (b ⊗ₜ[StageRing s] e (a ⊗ₜ[ℤ] l)))) = _
  rw [LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
  refine congrArg (CoefMod.equiv (Rz s) 1 (Lev C.K S ((Ecurve ℓ).baseChange C.K) s))
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul ℤ (StageRing s) (Rz s) _ _ _).trans
      ?_)
  exact congrArg (· ⊗ₜ[ℤ] l) ((Algebra.smul_def a b).trans (mul_comm _ _))

omit [(Ecurve ℓ).IsElliptic] in
/-- **The fibre equivalence is Galois equivariant**, for an action of `G_{K,S′}` on `M` through a
character `χ` trivial on the fibre and the inflation `G_{K,S′} → G_{K,S}`. PROVED. -/
theorem fibreLevEquivG_smul {S' : Set (HeightOneSpectrum (𝓞 C.K))} (hSs : S ⊆ S')
    [DistribMulAction (GKS C.K S') M] (χ : GKS C.K S' → StageRing s)
    (hes : ∀ (g : GKS C.K S') a l, g • e (a ⊗ₜ[ℤ] l) =
      e ((χ g * a) ⊗ₜ[ℤ] (inflMap C.K hSs g • l)))
    (hχ : ∀ g, fib0 s (χ g) = 1) (g : GKS C.K S') (b : Rz s) (m : M) :
    letI := (fib0 s).toAlgebra
    fibreLevEquivG s e (b ⊗ₜ[StageRing s] (g • m)) =
      inflMap C.K hSs g • fibreLevEquivG s e (b ⊗ₜ[StageRing s] m) := by
  let _ : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra
  obtain ⟨z, rfl⟩ := e.surjective m
  induction z using TensorProduct.inductionOn with
  | tmul a l =>
    rw [hes, fibreLevEquivG_tmul, fibreLevEquivG_tmul, CoefMod.smul_tmul]
    congr 2
    rw [map_mul, hχ, MonoidHom.one_apply, Units.val_one]
    ring
  | add z z' hz hz' =>
    rw [map_add, smul_add, TensorProduct.tmul_add, map_add, hz, hz', TensorProduct.tmul_add,
      map_add, smul_add]

end Fibre

/-! ### The presentation versions -/

section Generic

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]

/-- A cochain differing from another by a coboundary: the difference is a coboundary. PROVED. -/
theorem sub_mem_of_add_d_eq (x y : contCochain k G M 1) (c0 : contCochain k G M 0)
    (h : x + contD k G M 0 c0 = y) : y - x ∈ contB1 k G M := by
  rw [← h, add_sub_cancel_left]
  exact (mem_contB1_iff _).2 ⟨_, rfl⟩

end Generic

section Presentation

open ZInQ.Contrib.OneProof.Ms3StageInverse (kummerPkMap iotaPk iotaPk_smul stageTensorEquiv
  stageTensorEquivLoc stageCoefLoc_eq_tensor exists_point_of_twist stageCoef_kummer_eq
  fibreLevEquiv)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (stageCoefLoc continuous_stageCoefLoc stageCoefLoc_smul_Pk
  stageCoef_kummer_mem)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) {v : HeightOneSpectrum (𝓞 C.K)} (hv : v ∈ P.Pk)
  (hv0 : v ∈ P.S₀ s) [DecidableEq (v.adicCompletion C.K)]
  [(ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
    ((Fam.h x : ℤ) : C.K) v).IsElliptic]

/-- **The presentation comparison is the generic one** at E4's coefficient map. PROVED. -/
theorem kummerPkMap_eq_G :
    kummerPkMap P hFull s hh hSs hv hv0 =
      kummerPkMapG hFull s v (stageCoefLoc P hFull s v) (continuous_stageCoefLoc P hFull s v)
        (fun g t => stageCoefLoc_smul_Pk P hFull s hh hSs hv g t) (iotaPk P s hv0)
        (iotaPk_smul P s hv hv0) (fun Q => stageCoef_kummer_mem P hFull s hh hv hv0 Q) :=
  rfl

include hh hv in
/-- **The generator hypothesis holds for a presentation** (`exists_point_of_twist`,
`stageCoef_kummer_eq`). PROVED. -/
theorem hgen_of_presentation
    (Q' : (ZInQ.Manuscript.RC.KummerMaps.localTwist ((Ecurve ℓ).baseChange C.K)
      ((Fam.h x : ℤ) : C.K) v).toAffine.Point) :
    ∃ Q, coefCochain (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v))
      (stageCoefLoc P hFull s v) (continuous_stageCoefLoc P hFull s v) 1
      (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull v Q) -
        kummerCocycleIn (iotaPk P s hv0) (1 : StageRing s) Q' ∈
      contB1 (StageRing s) (Gloc C.K v) (ResMod (locMap C.K (P.S s) v) (famM P s s)) := by
  obtain ⟨Q, hQ'⟩ := exists_point_of_twist P s hh Q'
  exact ⟨Q, sub_mem_of_add_d_eq _ _ _ (stageCoef_kummer_eq P hFull s hh hv hv0 Q Q' hQ')⟩

/-- Degree zero, through the generic core. PROVED. -/
theorem kummerPkMap_zero_bijective_G :
    Function.Bijective ((kummerPkMap P hFull s hh hSs hv hv0).extend.f 0).hom :=
  kummerPkMapG_zero_bijective hFull s v (stageCoefLoc P hFull s v)
    (continuous_stageCoefLoc P hFull s v) (fun g t => stageCoefLoc_smul_Pk P hFull s hh hSs hv g t)
    (iotaPk P s hv0) (iotaPk_smul P s hv hv0) (fun Q => stageCoef_kummer_mem P hFull s hh hv hv0 Q)
    (stageTensorEquivLoc P hFull s v) (stageCoefLoc_eq_tensor P hFull s v)

/-- Degree one, through the generic core. PROVED. -/
theorem kummerPkMap_one_bijective_G :
    Function.Bijective ((kummerPkMap P hFull s hh hSs hv hv0).extend.f 1).hom :=
  kummerPkMapG_one_bijective hFull s v (stageCoefLoc P hFull s v)
    (continuous_stageCoefLoc P hFull s v) (fun g t => stageCoefLoc_smul_Pk P hFull s hh hSs hv g t)
    (iotaPk P s hv0) (iotaPk_smul P s hv hv0) (fun Q => stageCoef_kummer_mem P hFull s hh hv hv0 Q)
    (stageTensorEquivLoc P hFull s v) (stageCoefLoc_eq_tensor P hFull s v)
    (hgen_of_presentation P hFull s hh hv hv0)

omit [DecidableEq (v.adicCompletion C.K)] [(ZInQ.Manuscript.RC.KummerMaps.localTwist
  ((Ecurve ℓ).baseChange C.K) ((Fam.h x : ℤ) : C.K) v).IsElliptic] in
/-- **The presentation fibre equivalence is the generic one** at `stageTensorEquiv`. PROVED. -/
theorem fibreLevEquiv_eq_G : fibreLevEquiv P hFull s = fibreLevEquivG s (stageTensorEquiv P hFull s) :=
  rfl

end Presentation

end ZInQ.Contrib.OneProof.Ms3StageInverse.D3G
