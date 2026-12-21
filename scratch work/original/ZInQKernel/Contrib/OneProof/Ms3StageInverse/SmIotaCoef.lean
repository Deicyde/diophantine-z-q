import ZInQKernel.Contrib.OneProof.Ms3StageInverseD1.CoefBase
import ZInQKernel.Contrib.OneProof.Ms7Mx.Shared.GCxTools

/-!
# si · `sm_ι_factor`: continuous cochains along a coefficient base change, and its inverse

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5335): on the fibre `t = 0` the stage cochains
`ℤ/2^s ⊗ C^•(G, M_s)` are the cochains `C^•(G, ℤ/2^s ⊗ M_s) = C^•(G, T/2^s)`.

For an `A`-algebra `B`, a compact group `H`, discrete `H`-modules `M₁` over `A` and `M₂` over `B`,
and an `H`-equivariant identification `e : B ⊗[A] M₁ ≃ M₂`:

* `coefSl` (definition): `m ↦ e (1 ⊗ m)`, semilinear along `A → B`;
* `coefN` (definition): the chain map `B ⊗[A] C^•(H, M₁) → C^•(H, M₂)`, `b ⊗ c ↦ b • e (1 ⊗ c)`;
* `coefN_bijective` (PROVED): it is bijective in every degree (main's
  `cochainBaseChangeEquivOf`);
* `coefNInv` (definition), `coefN_coefNInv`, `coefNInv_coefN` (PROVED): its inverse chain map.

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (coefGHom coefGHom_tmul)

section Coef

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M₁ : Type} [AddCommGroup M₁] [Module A M₁] [DistribMulAction H M₁] [SMulCommClass H A M₁]
  [TopologicalSpace M₁] [DiscreteTopology M₁] [ContinuousAdd M₁] [ContinuousConstSMul A M₁]
  [ContinuousSMul H M₁]
  {M₂ : Type} [AddCommGroup M₂] [Module B M₂] [DistribMulAction H M₂] [SMulCommClass H B M₂]
  [TopologicalSpace M₂] [DiscreteTopology M₂] [ContinuousAdd M₂] [ContinuousConstSMul B M₂]
  [ContinuousSMul H M₂]
  (e : B ⊗[A] M₁ ≃ₗ[B] M₂) (he : ∀ (h : H) (m : M₁), e (1 ⊗ₜ (h • m)) = h • e (1 ⊗ₜ m))

/-- The coefficient map `m ↦ e (1 ⊗ m)`, semilinear along `A → B`. Definition. -/
def coefSl : M₁ →ₛₗ[algebraMap A B] M₂ where
  toFun m := e (1 ⊗ₜ m)
  map_add' m m' := by rw [TensorProduct.tmul_add, map_add]
  map_smul' a m := by
    change e (1 ⊗ₜ (a • m)) = algebraMap A B a • e (1 ⊗ₜ m)
    rw [TensorProduct.tmul_smul, ← algebraMap_smul B a ((1 : B) ⊗ₜ[A] m), map_smul]

omit [TopologicalSpace M₁] [DiscreteTopology M₁] [ContinuousAdd M₁] [ContinuousConstSMul A M₁]
  [TopologicalSpace M₂] [DiscreteTopology M₂] [ContinuousAdd M₂] [ContinuousConstSMul B M₂] in
theorem coefSl_apply (m : M₁) : coefSl B e m = e (1 ⊗ₜ m) :=
  rfl

/-- **The chain map `B ⊗[A] C^•(H, M₁) → C^•(H, M₂)`**, `b ⊗ c ↦ b • e (1 ⊗ c)`. Definition. -/
def coefN : GHom (bcCx B (natCx (contCochains A H M₁))) (natCx (contCochains B H M₂)) :=
  coefGHom B (continuousCoefficientComplexMap (coefSl B e) continuous_of_discreteTopology he)

omit [DiscreteTopology M₂] in
theorem coefN_tmul (n : ℤ) (b : B) (c : (natCx (contCochains A H M₁)).X n) :
    (coefN B e he).f n n rfl (b ⊗ₜ[A] c) =
      b • (continuousCoefficientComplexMap (coefSl B e) continuous_of_discreteTopology he).f n c :=
  coefGHom_tmul B _ n b c

variable [CompactSpace H]

/-- `coefN` is main's cochain base change in the degrees `n ≥ 0`. PROVED. -/
theorem coefN_eq (j : ℕ) (z : (bcCx B (natCx (contCochains A H M₁))).X (Int.ofNat j)) :
    (coefN B e he).f (Int.ofNat j) (Int.ofNat j) rfl z =
      ZInQ.Contrib.RC53Assist.ResidualFiniteness.cochainBaseChangeEquivOf A B H M₁ e j z := by
  induction z using TensorProduct.inductionOn with
  | tmul b c =>
    rw [coefN_tmul]
    apply Subtype.ext
    funext g
    change b • e (1 ⊗ₜ ZInQ.Manuscript.RC.CoefModules.cfun c g) =
      e (b ⊗ₜ ZInQ.Manuscript.RC.CoefModules.cfun c g)
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy =>
    erw [map_add, map_add, hx, hy]
    rfl

/-- **`coefN` is bijective in every degree.** PROVED. -/
theorem coefN_bijective (n : ℤ) : Function.Bijective ((coefN B e he).f n n rfl) := by
  cases n with
  | ofNat j =>
    have h : ⇑((coefN B e he).f (Int.ofNat j) (Int.ofNat j) rfl) =
        ⇑(ZInQ.Contrib.RC53Assist.ResidualFiniteness.cochainBaseChangeEquivOf A B H M₁ e j) :=
      funext (coefN_eq B e he j)
    rw [h]
    exact LinearEquiv.bijective _
  | negSucc j =>
    have h1 : Subsingleton (B ⊗[A] PUnit.{1}) :=
      ZInQ.Contrib.RC53Assist.ResidualFiniteness.subsingleton_tensor_punit A B
    have h2 : Subsingleton PUnit.{1} := inferInstance
    exact ⟨fun x y _ => @Subsingleton.elim _ h1 x y,
      fun y => ⟨0, @Subsingleton.elim _ h2 _ y⟩⟩

/-- The degreewise inverse of `coefN`. Definition. -/
def coefNEquiv (n : ℤ) :
    (bcCx B (natCx (contCochains A H M₁))).X n ≃ₗ[B] (natCx (contCochains B H M₂)).X n :=
  LinearEquiv.ofBijective ((coefN B e he).f n n rfl) (coefN_bijective B e he n)

/-- **The inverse chain map `C^•(H, M₂) → B ⊗[A] C^•(H, M₁)`.** Definition. -/
def coefNInv : GHom (natCx (contCochains B H M₂)) (bcCx B (natCx (contCochains A H M₁))) :=
  ZInQ.Contrib.OneProof.Ms7Mx.Shared.GHom.ofEquivSymm (coefNEquiv B e he)
    (fun a b h x => ((coefN B e he).comm a b a b rfl h h rfl x).symm)

theorem coefN_coefNInv (n : ℤ) (y : (natCx (contCochains B H M₂)).X n) :
    (coefN B e he).f n n rfl ((coefNInv B e he).f n n rfl y) = y :=
  (coefNEquiv B e he n).apply_symm_apply y

theorem coefNInv_coefN (n : ℤ) (z : (bcCx B (natCx (contCochains A H M₁))).X n) :
    (coefNInv B e he).f n n rfl ((coefN B e he).f n n rfl z) = z :=
  (coefNEquiv B e he n).symm_apply_apply z

theorem coefNInv_bijective (n : ℤ) : Function.Bijective ((coefNInv B e he).f n n rfl) :=
  (coefNEquiv B e he n).symm.bijective

/-- `coefNInv x = z` from `x = coefN z`. PROVED. -/
theorem coefNInv_eq_of (n : ℤ) (y : (natCx (contCochains B H M₂)).X n)
    (z : (bcCx B (natCx (contCochains A H M₁))).X n) (h : (coefN B e he).f n n rfl z = y) :
    (coefNInv B e he).f n n rfl y = z := by
  rw [← h, coefNInv_coefN]

end Coef

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota
