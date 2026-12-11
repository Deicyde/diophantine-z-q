import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Right exactness of `A ⊗ −` along an equivariant dictionary (lane C, R4 assembly, generic)

For a commutative ring `A`, an abelian group `T` with an endomorphism `f`, an `A`-module `M`
with `e : M ≃ₗ[A] A ⊗_ℤ T` and an `A`-endomorphism `φ` of `M` carried by `e` to `1 ⊗ f`:

* **`lTensorQuotEquiv`** (definition): `A ⊗_ℤ (T ⧸ f(T)) ≃ₗ[A] M ⧸ φ(M)`;
* `lTensorQuotEquiv_tmul` (PROVED): `a ⊗ [t] ↦ [e⁻¹(a ⊗ t)]`.

Kinds: definitions and PROVED theorems. No arithmetic input.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open TensorProduct

section RightExact

variable {A : Type} [CommRing A] {T : Type} [AddCommGroup T] (f : T →ₗ[ℤ] T)
  {M : Type} [AddCommGroup M] [Module A M] (e : M ≃ₗ[A] A ⊗[ℤ] T) (φ : M →ₗ[A] M)
  (hφ : ∀ x, e (φ x) = LinearMap.lTensor A f (e x))

/-- The image of `φ(M)` in `A ⊗ T`. -/
def imgSub : Submodule A (A ⊗[ℤ] T) := (LinearMap.range φ).map e.toLinearMap

include hφ in
/-- `(1 ⊗ f)(A ⊗ T)`, the kernel of `A ⊗ T → A ⊗ (T ⧸ f(T))`, is the image of `φ(M)` (as
subgroups). PROVED. -/
theorem range_map_subtype_eq :
    (LinearMap.range (TensorProduct.map (LinearMap.id : A →ₗ[ℤ] A)
      (LinearMap.range f).subtype)).toAddSubgroup = (imgSub e φ).toAddSubgroup := by
  have hcomp : (LinearMap.range f).subtype.comp f.rangeRestrict = f := by ext; rfl
  have hlt : LinearMap.range (TensorProduct.map (LinearMap.id : A →ₗ[ℤ] A)
      (LinearMap.range f).subtype) = LinearMap.range (LinearMap.lTensor A f) := by
    conv_rhs => rw [← hcomp]
    rw [LinearMap.lTensor_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (LinearMap.lTensor_surjective A f.surjective_rangeRestrict))]
    rfl
  rw [hlt]
  ext y
  rw [Submodule.mem_toAddSubgroup, Submodule.mem_toAddSubgroup, LinearMap.mem_range, imgSub,
    Submodule.mem_map]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨φ (e.symm z), LinearMap.mem_range_self φ _, ?_⟩
    change e (φ (e.symm z)) = _
    rw [hφ, LinearEquiv.apply_symm_apply]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, (hφ x).symm⟩

include hφ in
/-- The additive composite `A ⊗ (T ⧸ f(T)) → (A ⊗ T) ⧸ e(φ(M))`. -/
def lTensorQuotAdd : A ⊗[ℤ] (T ⧸ LinearMap.range f) ≃+ (A ⊗[ℤ] T) ⧸ imgSub e φ :=
  (TensorProduct.tensorQuotientEquiv A (LinearMap.range f)).toAddEquiv.trans
    (QuotientAddGroup.quotientAddEquivOfEq (range_map_subtype_eq f e φ hφ))

include hφ in
theorem lTensorQuotAdd_tmul (a : A) (t : T) :
    lTensorQuotAdd f e φ hφ (a ⊗ₜ Submodule.Quotient.mk t) = Submodule.Quotient.mk (a ⊗ₜ t) :=
  rfl

include hφ in
/-- **`A ⊗ (T ⧸ f(T)) ≃ₗ[A] M ⧸ φ(M)`.** -/
def lTensorQuotEquiv : A ⊗[ℤ] (T ⧸ LinearMap.range f) ≃ₗ[A] M ⧸ LinearMap.range φ :=
  ((lTensorQuotAdd f e φ hφ).toLinearEquiv (fun c x => by
    induction x using TensorProduct.inductionOn with
    | tmul a y =>
      induction y using Submodule.Quotient.induction_on with
      | _ t =>
        rw [TensorProduct.smul_tmul', lTensorQuotAdd_tmul, lTensorQuotAdd_tmul,
          ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul']
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add])).trans
    (Submodule.Quotient.equiv (imgSub e φ) (LinearMap.range φ) e.symm (by
      ext x
      simp [imgSub]))

end RightExact

end ZInQ.Contrib.LocalCoh
