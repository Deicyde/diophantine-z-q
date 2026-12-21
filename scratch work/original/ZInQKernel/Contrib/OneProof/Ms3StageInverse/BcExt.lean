import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.ModT

/-!
# Base change of a bijective scalar extension

For a ring map `A → A'`, an `A'`-algebra `B` (compatibly an `A`-algebra) and an `A`-semilinear map
`f : M → N` into an `A'`-module whose `A'`-linear extension `A' ⊗[A] M → N` is bijective, the base
change `B ⊗[A] M → B ⊗[A'] N`, `b ⊗ m ↦ b ⊗ f m`, is bijective (it is the base change of the
extension, after the cancellation `B ⊗[A'] (A' ⊗[A] M) ≃ B ⊗[A] M`).

* `bcSl_bijective_of_extension` (PROVED).

Kinds: PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open scoped TensorProduct

variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A A'] [Algebra A B]
  [Algebra A' B] [IsScalarTower A A' B]

/-- **The base change of a bijective scalar extension is bijective.** PROVED. -/
theorem bcSl_bijective_of_extension
    (hσ : ∀ a : A, algebraMap A' B (algebraMap A A' a) = algebraMap A B a)
    {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A' N]
    (f : M →ₛₗ[algebraMap A A'] N) (ext : A' ⊗[A] M →ₗ[A'] N)
    (hext : ∀ (a : A') (m : M), ext (a ⊗ₜ m) = a • f m) (hbij : Function.Bijective ext) :
    Function.Bijective (ZInQ.Contrib.OneProof.Ms7Mx.E4.bcSl (algebraMap A A') hσ f) := by
  let e : A' ⊗[A] M ≃ₗ[A'] N := LinearEquiv.ofBijective ext hbij
  let Φ : B ⊗[A] M ≃ₗ[B] B ⊗[A'] N :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A A' B B M).symm.trans
      (LinearEquiv.baseChange A' B _ _ e)
  have hΦ : ∀ z, ZInQ.Contrib.OneProof.Ms7Mx.E4.bcSl (algebraMap A A') hσ f z = Φ z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      rw [ZInQ.Contrib.OneProof.Ms7Mx.E4.bcSl_tmul]
      change b ⊗ₜ[A'] f m = LinearEquiv.baseChange A' B _ _ e
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange A A' B B M).symm (b ⊗ₜ[A] m))
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
        LinearEquiv.baseChange_tmul]
      change b ⊗ₜ[A'] f m = b ⊗ₜ[A'] ext (1 ⊗ₜ m)
      rw [hext, one_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have : ⇑(ZInQ.Contrib.OneProof.Ms7Mx.E4.bcSl (algebraMap A A') hσ f) = ⇑Φ := funext hΦ
  rw [this]
  exact Φ.bijective

end ZInQ.Contrib.OneProof.Ms3StageInverse

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open scoped TensorProduct

/-- **The same, for an extension given on the extension of scalars** `(extendScalars σ).obj M`
(the model used by the scalar-changed complexes), along an arbitrary ring map `σ`. PROVED. -/
theorem bcSl_bijective_of_extendScalars {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B]
    (σ : A →+* A') [Algebra A B] [Algebra A' B]
    (hσ : ∀ a : A, algebraMap A' B (σ a) = algebraMap A B a) {Mc : ModuleCat.{0} A}
    {Nc : ModuleCat.{0} A'} (f : Mc →ₛₗ[σ] Nc) (ext : (ModuleCat.extendScalars σ).obj Mc ⟶ Nc)
    (hext : ∀ (a : A') (m : Mc),
      ext.hom ((show ((ModuleCat.restrictScalars σ).obj (ModuleCat.of A' A')) from a) ⊗ₜ[A] m) =
        a • f m)
    (hbij : Function.Bijective ext.hom) :
    Function.Bijective (ZInQ.Contrib.OneProof.Ms7Mx.E4.bcSl σ hσ f) := by
  let _ : Algebra A A' := σ.toAlgebra
  have _ : IsScalarTower A A' B := IsScalarTower.of_algebraMap_eq (fun a => (hσ a).symm)
  exact bcSl_bijective_of_extension (A := A) (A' := A') (B := B) hσ f ext.hom hext hbij

end ZInQ.Contrib.OneProof.Ms3StageInverse
