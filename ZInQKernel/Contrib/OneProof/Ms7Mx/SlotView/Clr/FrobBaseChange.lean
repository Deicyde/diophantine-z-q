import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate16Frob

/-!
# Base change of a Frobenius basis

For a ring map `φ : k →+* k'` and a basis `e : k ⊗ T ≃ₗ[k] (Fin 2 → k)`, the base-changed basis
`baseChangeBasis φ e : k' ⊗ T ≃ₗ[k'] (Fin 2 → k')` (through `k' ⊗[k] (k ⊗ T)`), with
`baseChangeBasis_tmul` (PROVED) and **`frobMatrixAt_baseChange`** (PROVED): if `id ⊗ g` has matrix
`F` in `e`, it has matrix `F.map φ` in the base-changed basis.

No global instance: the `k`-algebra structure on `k'` is the local `φ.toAlgebra`. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.Duality (baseChangeAct baseChangeAct_tmul)

variable {k k' : Type} [CommRing k] [CommRing k'] (φ : k →+* k') {T : Type} [AddCommGroup T]

/-- The base-changed basis `k' ⊗ T ≃ k' ⊗[k] (k ⊗ T) ≃ k' ⊗[k] (Fin 2 → k) ≃ (Fin 2 → k')`. -/
def baseChangeBasis (e : k ⊗[ℤ] T ≃ₗ[k] (Fin 2 → k)) : k' ⊗[ℤ] T ≃ₗ[k'] (Fin 2 → k') :=
  letI : Algebra k k' := φ.toAlgebra
  (AlgebraTensorModule.cancelBaseChange ℤ k k' k' T).symm ≪≫ₗ
    LinearEquiv.baseChange k k' _ _ e ≪≫ₗ TensorProduct.piScalarRight k k' k' (Fin 2)

theorem baseChangeBasis_tmul (e : k ⊗[ℤ] T ≃ₗ[k] (Fin 2 → k)) (a : k') (t : T) :
    baseChangeBasis φ e (a ⊗ₜ[ℤ] t) = fun i => φ (e (1 ⊗ₜ[ℤ] t) i) * a := by
  let _i : Algebra k k' := φ.toAlgebra
  funext i
  simp only [baseChangeBasis, LinearEquiv.trans_apply,
    AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  rw [Algebra.smul_def]
  rfl

/-- **The Frobenius matrix in the base-changed basis** is the image `F.map φ`. PROVED. -/
theorem frobMatrixAt_baseChange {G : Type} [Group G] [DistribMulAction G T]
    (e : k ⊗[ℤ] T ≃ₗ[k] (Fin 2 → k)) (g : G) (F : Matrix (Fin 2) (Fin 2) k)
    (hF : ∀ x, e (baseChangeAct k T g x) = Matrix.toLin' F (e x)) (x : k' ⊗[ℤ] T) :
    baseChangeBasis φ e (baseChangeAct k' T g x) =
      Matrix.toLin' (F.map φ) (baseChangeBasis φ e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a t =>
    rw [baseChangeAct_tmul, baseChangeBasis_tmul, baseChangeBasis_tmul]
    have h1 := hF (1 ⊗ₜ[ℤ] t)
    rw [baseChangeAct_tmul] at h1
    rw [h1]
    funext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
      map_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
