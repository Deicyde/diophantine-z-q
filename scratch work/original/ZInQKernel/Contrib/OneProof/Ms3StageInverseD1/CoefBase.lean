import ZInQKernel.Contrib.RC53Assist.CalibrationShape.CalibrationDischarge
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseChange

/-!
# Coefficient maps as chain maps out of a base change

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5324: the coefficient map `T₂E → T₂E/2^s`
on continuous cochains) and the support change at the moving prime (tex 3483–3496).

Main's `CoefficientComplexMap π C D` (a `π`-semilinear map of complexes) has an extension
`extend` in the category of cochain complexes, along `π.toAlgebra`. Here the same extension is
built as a chain map of relation-indexed complexes out of main's base change `bcCx A C`, for the
algebra structure `A` already carries, so that it composes with `bcHom`, `selBcGHom` and the
Selmer-data maps of the stage files without changing algebra instances.

* `semilinearLift` (definition): `A ⊗[R] M → N`, `a ⊗ m ↦ a • f m`, for `f` semilinear along
  `algebraMap R A`;
* `coefGHom` (definition): the chain map `bcCx A C → D` of a coefficient map;
* `bcUnit` (definition): `c ↦ 1 ⊗ c`, the coefficient map `C → bcCx A C`;
  `coefGHom_bcUnit_bijective` (PROVED);
* `coefGHom_pi_bijective` (PROVED): products over a finite index;
* **`coefGHom_continuous_bijective`** (PROVED): for a coefficient map of continuous cochains
  with a two-adic limit presentation, every component is bijective (main's
  `continuousReduction_bijective`, restated for `bcCx`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseD1

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral
open ZInQ.Contrib.RC53Assist.Finiteness
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules (cfun)
section Lift

variable {R : Type} [CommRing R] (A : Type) [CommRing A] [Algebra R A]
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module A N]

/-- The additive map `a ⊗ m ↦ a • f m`. Definition. -/
def semilinearLiftAdd (f : M →ₛₗ[algebraMap R A] N) : A ⊗[R] M →+ N :=
  TensorProduct.liftAddHom
    { toFun := fun a => a • f.toAddMonoidHom
      map_zero' := by ext m; simp
      map_add' := by intro a b; ext m; simp [add_smul] }
    (by
      intro r a m
      change (r • a) • f m = a • f (r • m)
      rw [Algebra.smul_def, f.map_smulₛₗ, smul_smul, mul_comm])

theorem semilinearLiftAdd_tmul (f : M →ₛₗ[algebraMap R A] N) (a : A) (m : M) :
    semilinearLiftAdd A f (a ⊗ₜ[R] m) = a • f m := by
  rw [semilinearLiftAdd, TensorProduct.liftAddHom_tmul]
  rfl

/-- **The `A`-linear extension `A ⊗[R] M → N`, `a ⊗ m ↦ a • f m`**, of a map semilinear along
`algebraMap R A`. Definition. -/
def semilinearLift (f : M →ₛₗ[algebraMap R A] N) : A ⊗[R] M →ₗ[A] N where
  toFun := semilinearLiftAdd A f
  map_add' := map_add _
  map_smul' c z := by
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
      rw [TensorProduct.smul_tmul', semilinearLiftAdd_tmul, semilinearLiftAdd_tmul, smul_eq_mul,
        mul_smul]
      rfl
    | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy, RingHom.id_apply]

theorem semilinearLift_tmul (f : M →ₛₗ[algebraMap R A] N) (a : A) (m : M) :
    semilinearLift A f (a ⊗ₜ[R] m) = a • f m :=
  semilinearLiftAdd_tmul A f a m

end Lift

section CoefGHom

variable {R : Type} [CommRing R] (A : Type) [CommRing A] [Algebra R A]

/-- **The chain map `bcCx A C → D` of a coefficient map** `C → D` semilinear along
`algebraMap R A`: `a ⊗ c ↦ a • f c` in every degree. Definition (commutation PROVED). -/
def coefGHom {C : GCx R} {D : GCx A} (f : CoefficientComplexMap (algebraMap R A) C D) :
    GHom (bcCx A C) D where
  f i j h := h ▸ (semilinearLift A (f.f i) : (bcCx A C).X i →ₗ[A] D.X i)
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    change semilinearLift A (f.f i₁) ((C.d i i₁ h₁).baseChange A x) =
      D.d i i₁ h₂ (semilinearLift A (f.f i) x)
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      rw [LinearMap.baseChange_tmul, semilinearLift_tmul, semilinearLift_tmul, map_smul, f.comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem coefGHom_tmul {C : GCx R} {D : GCx A} (f : CoefficientComplexMap (algebraMap R A) C D)
    (n : ℤ) (a : A) (c : C.X n) :
    (coefGHom A f).f n n rfl (a ⊗ₜ[R] c) = a • f.f n c :=
  semilinearLift_tmul A (f.f n) a c

/-- **`c ↦ 1 ⊗ c`**, the coefficient map `C → bcCx A C`. Definition (PROVED commutation). -/
def bcUnit (C : GCx R) : CoefficientComplexMap (algebraMap R A) C (bcCx A C) where
  f n :=
    { toFun := fun c => (1 : A) ⊗ₜ[R] c
      map_add' := fun c c' => TensorProduct.tmul_add _ _ _
      map_smul' := fun r c => by
        change (1 : A) ⊗ₜ[R] (r • c) = algebraMap R A r • ((1 : A) ⊗ₜ[R] c)
        rw [algebraMap_smul, TensorProduct.tmul_smul] }
  comm i j hij c := by
    change (1 : A) ⊗ₜ[R] (C.d i j hij c) = (C.d i j hij).baseChange A ((1 : A) ⊗ₜ[R] c)
    rw [LinearMap.baseChange_tmul]

/-- The chain map of `bcUnit` is the identity in every degree. PROVED. -/
theorem coefGHom_bcUnit_apply (C : GCx R) (n : ℤ) (z : A ⊗[R] C.X n) :
    (coefGHom A (bcUnit A C)).f n n rfl z = z := by
  change semilinearLift A ((bcUnit A C).f n) z = z
  induction z using TensorProduct.inductionOn with
  | tmul a c =>
    rw [semilinearLift_tmul]
    change a • ((1 : A) ⊗ₜ[R] c) = a ⊗ₜ[R] c
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, hx, hy]; rfl

/-- The chain map of `bcUnit` is bijective in every degree. PROVED. -/
theorem coefGHom_bcUnit_bijective (C : GCx R) (n : ℤ) :
    Function.Bijective ((coefGHom A (bcUnit A C)).f n n rfl) := by
  have h : ⇑((coefGHom A (bcUnit A C)).f n n rfl) = id := funext (coefGHom_bcUnit_apply A C n)
  rw [h]
  exact Function.bijective_id

/-- **Products of coefficient maps over a finite index**: the chain map of the product is
bijective in a degree when every factor's is. PROVED. -/
theorem coefGHom_pi_bijective {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → GCx R}
    {D : ι → GCx A} (f : ∀ v, CoefficientComplexMap (algebraMap R A) (C v) (D v)) (n : ℤ)
    (hf : ∀ v, Function.Bijective ((coefGHom A (f v)).f n n rfl)) :
    Function.Bijective ((coefGHom A (CoefficientComplexMap.pi f)).f n n rfl) := by
  let E : A ⊗[R] (piCx C).X n ≃ₗ[A] ∀ v, A ⊗[R] (C v).X n :=
    TensorProduct.piRight R A A (fun v => (C v).X n)
  have hE : ∀ (a : A) (x : (piCx C).X n),
      E (a ⊗ₜ[R] x) = fun v => a ⊗ₜ[R] (show ∀ w, (C w).X n from x) v := fun a x =>
    TensorProduct.piRightHom_tmul R A A (fun v => (C v).X n) a x
  let F : (∀ v, A ⊗[R] (C v).X n) →ₗ[A] ∀ v, (D v).X n :=
    LinearMap.pi fun v => ((coefGHom A (f v)).f n n rfl).comp (LinearMap.proj v)
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      funext v
      exact (hf v).1 (congrFun hxy v)
    · intro y
      choose x hx using fun v => (hf v).2 (y v)
      exact ⟨x, funext hx⟩
  have h : ∀ z : A ⊗[R] (piCx C).X n,
      (coefGHom A (CoefficientComplexMap.pi f)).f n n rfl z = F (E z) := by
    intro z
    change semilinearLift A ((CoefficientComplexMap.pi f).f n) z = F (E z)
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      rw [semilinearLift_tmul, hE]
      funext v
      exact (coefGHom_tmul A (f v) n a ((show ∀ w, (C w).X n from x) v)).symm
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]; rfl

  have h' : ⇑((coefGHom A (CoefficientComplexMap.pi f)).f n n rfl) = ⇑F ∘ ⇑E := funext h
  rw [h']
  exact hF.comp E.bijective

end CoefGHom

section Continuous

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  [DistribMulAction G T] [SMulCommClass G ℤ_[2] T]
  [TopologicalSpace T] [ContinuousAdd T] [ContinuousConstSMul ℤ_[2] T] [ContinuousSMul G T]
  {L : ℕ → Type} [∀ k, AddCommGroup (L k)] [∀ k, DistribMulAction G (L k)]
  [∀ k, TopologicalSpace (L k)] [∀ k, DiscreteTopology (L k)] [∀ k, ContinuousSMul G (L k)]
  {p : ∀ k, T →+ L k}
  {A : Type} [CommRing A] [Algebra ℤ_[2] A]
  {N : Type} [AddCommGroup N] [Module A N] [DistribMulAction G N] [SMulCommClass G A N]
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul G N]

/-- **Reduction of continuous cochains, as a chain map out of `bcCx`, is bijective in every
degree**, for a coefficient map `f : T → N` with `f t = e (1 ⊗ p_i t)`, `e : A ⊗ L_i ≅ N`, and
`2^i = 0` in `A` (main's `continuousReduction_bijective`, for the algebra structure of `A`).
PROVED. -/
theorem coefGHom_continuous_bijective (hp : IsTwoAdicLimit p) (i : ℕ)
    (f : T →ₛₗ[algebraMap ℤ_[2] A] N) (hfc : Continuous f)
    (hf : ∀ (g : G) (t : T), f (g • t) = g • f t)
    (e : A ⊗[ℤ] L i ≃ₗ[A] N)
    (he : ∀ t, f t = e ((1 : A) ⊗ₜ[ℤ] p i t))
    (hA : algebraMap ℤ_[2] A ((2 : ℤ_[2]) ^ i) = 0) (n : ℤ) :
    Function.Bijective
      ((coefGHom A (continuousCoefficientComplexMap f hfc hf)).f n n rfl) := by
  cases n with
  | ofNat j =>
    let E := ZInQ.Contrib.RC53Assist.ResidualFiniteness.cochainBaseChangeEquivOf
      ℤ A G (L i) e j
    let L' : A ⊗[ℤ_[2]] (contCochains ℤ_[2] G T).X j →ₗ[A] (contCochains A G N).X j :=
      semilinearLift A (cochainCoefficientMap f hfc j)
    have hL : ∀ (a : A) (c : (contCochains ℤ_[2] G T).X j),
        L' (a ⊗ₜ[ℤ_[2]] c) = a • cochainCoefficientMap f hfc j c := fun a c =>
      semilinearLift_tmul A (cochainCoefficientMap f hfc j) a c
    let F : A ⊗[ℤ_[2]] (contCochains ℤ_[2] G T).X j →ₗ[A]
        A ⊗[ℤ] (contCochains ℤ G (L i)).X j :=
      E.symm.toLinearMap.comp L'
    have hF : ∀ (a : A) (c : (contCochains ℤ_[2] G T).X j),
        F (a ⊗ₜ[ℤ_[2]] c) = a ⊗ₜ[ℤ] redCochain G p hp i j c := by
      intro a c
      apply E.injective
      change E (E.symm (L' (a ⊗ₜ[ℤ_[2]] c))) = E (a ⊗ₜ[ℤ] redCochain G p hp i j c)
      rw [E.apply_symm_apply, hL]
      apply Subtype.ext
      funext g
      change a • f (cfun c g) = e (a ⊗ₜ[ℤ] p i (cfun c g))
      rw [he, ← e.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hbij := ZInQ.Contrib.RC53Assist.CalibrationShape.tensorReduction_bijective
      ((2 : ℤ_[2]) ^ i) (redCochain G p hp i j)
      (red_surjective hp i (.ofNat j)) (red_ker hp i (.ofNat j)) hA F hF
    have h : ∀ z : A ⊗[ℤ_[2]] (contCochains ℤ_[2] G T).X j,
        (coefGHom A (continuousCoefficientComplexMap f hfc hf)).f (.ofNat j)
        (.ofNat j) rfl z = E (F z) := fun z =>
      (E.apply_symm_apply _).symm
    have h' : ⇑((coefGHom A (continuousCoefficientComplexMap f hfc hf)).f (.ofNat j)
        (.ofNat j) rfl) = ⇑E ∘ ⇑F := funext h
    rw [h']
    exact E.bijective.comp hbij
  | negSucc j =>
    have h1 : Subsingleton (A ⊗[ℤ_[2]] PUnit.{1}) :=
      ZInQ.Contrib.RC53Assist.ResidualFiniteness.subsingleton_tensor_punit ℤ_[2] A
    have h2 : Subsingleton PUnit.{1} := inferInstance
    exact ⟨fun x y _ => @Subsingleton.elim _ h1 x y,
      fun y => ⟨0, @Subsingleton.elim _ h2 _ y⟩⟩

end Continuous

end ZInQ.Contrib.OneProof.Ms3StageInverseD1
