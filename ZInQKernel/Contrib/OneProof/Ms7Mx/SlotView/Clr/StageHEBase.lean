import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeFinal2
import ZInQKernel.Contrib.OneProof.Ms7Mx.Shared.GCxTools

/-!
# clrIn-univ, stage-HE glue (part 1): generic transports

* **`augS_famToStageA`** (PROVED): the ring square `aug ∘ famToStageA = stageEquiv ∘ sgnEv 0` at a
  stage;
* `bcE` (definition), **`matIn_bc`** (PROVED): the base change of a coordinate equivalence, and the
  matrix of a base-changed map is the mapped matrix;
* `FourFree.bc` (definition), **`fd0_bc`, `fd1_bc`, `fd2_bc`** (PROVED): base change of a four-term
  free basis;
* `transportX` (definition): transport of a model equivalence along a degreewise isomorphism of the
  genuine complex that commutes with the differentials.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.StageHE

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Contrib.OneProof.Ms7E3.Padding (GModelEquivalence)
open ZInQ.Manuscript.RC.Wiring (FourFree matIn)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx piScalarRight_baseChange_mulVecLin)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG (augS fd0 fd1 fd2)

/-! ### The ring square -/

/-- **The ring square at a stage**: `aug (famToStageA f) = stageEquiv (sgnEv 0 f)`. PROVED. -/
theorem augS_famToStageA (s b : ℕ) (f : ZInQ.Manuscript.RC.MsFamilySelmer.FamRing s b) :
    augS b s (ZInQ.Contrib.OneProof.Ms2Retained.famToStageA s b f) =
      ZInQ.Manuscript.RC.Limits.stageEquiv s
        (ZInQ.Manuscript.RC.MsFamilySelmer.sgnEv (0 : ZInQ.Manuscript.RC.Addr b) s f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | single g a =>
    simp [augS, ZInQ.Contrib.OneProof.Ms2Retained.famToStageA,
      ZInQ.Manuscript.RC.MsFamilySelmer.famRingEquiv, ZInQ.Manuscript.RC.Determinant.aug,
      ZInQ.Manuscript.RC.MsFamilySelmer.sgnEv, ZInQ.Manuscript.RC.Determinant.signEval,
      ZInQ.Manuscript.RC.Determinant.sgnChar]

/-- The ring square on matrices. PROVED. -/
theorem augS_famToStageA_map (s b : ℕ) {m n : Type}
    (M : Matrix m n (ZInQ.Manuscript.RC.MsFamilySelmer.FamRing s b)) :
    (M.map (ZInQ.Contrib.OneProof.Ms2Retained.famToStageA s b)).map (augS b s) =
      (M.map (ZInQ.Manuscript.RC.MsFamilySelmer.sgnEv (0 : ZInQ.Manuscript.RC.Addr b) s)).map
        (ZInQ.Manuscript.RC.Limits.stageEquiv s) :=
  Matrix.ext fun r c => augS_famToStageA s b (M r c)

/-! ### Base change of coordinates -/

section BC

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B]

/-- The base change of a coordinate equivalence `V ≅ Aⁱ`: `B ⊗ V ≅ B ⊗ Aⁱ ≅ Bⁱ`. Definition. -/
def bcE {V : Type} [AddCommGroup V] [Module A V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : V ≃ₗ[A] (ι → A)) : B ⊗[A] V ≃ₗ[B] (ι → B) :=
  (LinearEquiv.baseChange A B V (ι → A) e).trans (piScalarRight A B B ι)

/-- **The base change of a map in base-changed coordinates is the mapped matrix map.** PROVED. -/
theorem bcE_comp_eq {V W : Type} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : V ≃ₗ[A] (ι → A)) (e' : W ≃ₗ[A] (κ → A)) (φ : V →ₗ[A] W) :
    (bcE B e' : B ⊗[A] W →ₗ[B] (κ → B)) ∘ₗ φ.baseChange B ∘ₗ
        ((bcE B e).symm : (ι → B) →ₗ[B] B ⊗[A] V) =
      Matrix.toLin' ((matIn e e' φ).map (algebraMap A B)) := by
  have hM : Matrix.toLin' (matIn e e' φ) =
      (e' : W →ₗ[A] (κ → A)) ∘ₗ φ ∘ₗ (e.symm : (ι → A) →ₗ[A] V) :=
    Matrix.toLin'_toMatrix' _
  refine LinearMap.ext fun w => ?_
  obtain ⟨x, rfl⟩ := (bcE B e).surjective w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have h1 := piScalarRight_baseChange_mulVecLin (B := B) (matIn e e' φ)
    ((LinearEquiv.baseChange A B V (ι → A) e) x)
  rw [Matrix.toLin'_apply, ← Matrix.mulVecLin_apply]
  change _ = ((matIn e e' φ).map (algebraMap A B)).mulVecLin
    (piScalarRight A B B ι ((LinearEquiv.baseChange A B V (ι → A) e) x))
  rw [← h1]
  change piScalarRight A B B κ ((LinearEquiv.baseChange A B W (κ → A) e') (φ.baseChange B x)) = _
  congr 1
  rw [show (matIn e e' φ).mulVecLin = Matrix.toLin' (matIn e e' φ) from rfl, hM]
  have hx : LinearMap.baseChange B (e.symm : (ι → A) →ₗ[A] V)
      ((LinearEquiv.baseChange A B V (ι → A) e) x) = x := by
    change (LinearMap.baseChange B (e.symm : (ι → A) →ₗ[A] V) ∘ₗ
      LinearMap.baseChange B (e : V →ₗ[A] (ι → A))) x = x
    rw [← LinearMap.baseChange_comp]
    simp
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, hx]
  rfl

/-- **The matrix of a base-changed map is the mapped matrix.** PROVED. -/
theorem matIn_bc {V W : Type} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : V ≃ₗ[A] (ι → A)) (e' : W ≃ₗ[A] (κ → A)) (φ : V →ₗ[A] W) :
    matIn (bcE B e) (bcE B e') (φ.baseChange B) = (matIn e e' φ).map (algebraMap A B) := by
  unfold matIn
  rw [bcE_comp_eq B e e' φ, LinearMap.toMatrix'_toLin']
  rfl

/-- A term that vanishes still vanishes after base change. PROVED. -/
theorem bc_eq_zero {M : Type} [AddCommGroup M] [Module A M] (hM : ∀ y : M, y = 0)
    (y : B ⊗[A] M) : y = 0 := by
  induction y using TensorProduct.inductionOn with
  | tmul b v => rw [hM v, TensorProduct.tmul_zero]
  | add x z hx hz => rw [hx, hz, add_zero]

variable {B} in
/-- **The base change of a four-term free basis.** Definition. -/
def FourFree.bc {Y : GCx A} {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [DecidableEq ι0] [Fintype ι1]
    [DecidableEq ι1] [Fintype ι2] [DecidableEq ι2] [Fintype ι3] [DecidableEq ι3]
    (bY : FourFree Y ι0 ι1 ι2 ι3) : FourFree (bcCx B Y) ι0 ι1 ι2 ι3 where
  e0 := bcE B bY.e0
  e1 := bcE B bY.e1
  e2 := bcE B bY.e2
  e3 := bcE B bY.e3
  lo y := bc_eq_zero B bY.lo y
  hi y := bc_eq_zero B bY.hi y

variable {Y : GCx A} {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [DecidableEq ι0] [Fintype ι1]
  [DecidableEq ι1] [Fintype ι2] [DecidableEq ι2] [Fintype ι3] [DecidableEq ι3]
  (bY : FourFree Y ι0 ι1 ι2 ι3)

/-- `d⁰` of the base-changed basis. PROVED. -/
theorem fd0_bc : fd0 (FourFree.bc (B := B) bY) = (fd0 bY).map (algebraMap A B) :=
  matIn_bc B bY.e0 bY.e1 (Y.d 0 1 rfl)

/-- `d¹` of the base-changed basis. PROVED. -/
theorem fd1_bc : fd1 (FourFree.bc (B := B) bY) = (fd1 bY).map (algebraMap A B) :=
  matIn_bc B bY.e1 bY.e2 (Y.d 1 2 rfl)

/-- `d²` of the base-changed basis. PROVED. -/
theorem fd2_bc : fd2 (FourFree.bc (B := B) bY) = (fd2 bY).map (algebraMap A B) :=
  matIn_bc B bY.e2 bY.e3 (Y.d 2 3 rfl)

end BC

/-! ### Transport of a model equivalence along an isomorphism of the genuine complex -/

section Transport

variable {A : Type} [CommRing A] {X X' Y : GCx A} (e : ∀ n, X.X n ≃ₗ[A] X'.X n)
  (he : ∀ a b (h : a + 1 = b) (x : X.X a), X'.d a b h (e a x) = e b (X.d a b h x))

/-- **A model equivalence of `X`, transported to an isomorphic `X'`.** Definition. -/
def transportX (E : GModelEquivalence X Y) : GModelEquivalence X' Y where
  i := ZInQ.Contrib.OneProof.Ms7Mx.Shared.ghomComp
    (ZInQ.Contrib.OneProof.Ms7Mx.Shared.GHom.ofEquiv e he) E.i
  p := ZInQ.Contrib.OneProof.Ms7Mx.Shared.ghomComp E.p
    (ZInQ.Contrib.OneProof.Ms7Mx.Shared.GHom.ofEquivSymm e he)
  hX a b h := (e b : X.X b →ₗ[A] X'.X b) ∘ₗ E.hX a b h ∘ₗ ((e a).symm : X'.X a →ₗ[A] X.X a)
  hY := E.hY
  homotopyX n x := by
    have h0 := congrArg (e n) (E.homotopyX n ((e n).symm x))
    rw [map_sub, LinearEquiv.apply_symm_apply, map_add, ← he] at h0
    rw [ZInQ.Contrib.OneProof.Ms7Mx.Shared.ofEquiv_symm_comm e he n (n + 1) rfl x] at h0
    exact h0
  homotopyY n y := by
    have h0 := E.homotopyY n y
    change y - E.p.f n n rfl ((e n).symm (e n (E.i.f n n rfl y))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact h0

end Transport

/-! ### Reindexing of a four-term free basis -/

section Reindex

variable {A : Type} [CommRing A] {Y : GCx A} {ι0 ι1 ι2 ι3 κ0 κ1 κ2 κ3 : Type}
  [Fintype ι0] [DecidableEq ι0] [Fintype ι1] [DecidableEq ι1] [Fintype ι2] [DecidableEq ι2]
  [Fintype ι3] [DecidableEq ι3] [Fintype κ0] [DecidableEq κ0] [Fintype κ1] [DecidableEq κ1]
  [Fintype κ2] [DecidableEq κ2] [Fintype κ3] [DecidableEq κ3]

omit [Fintype ι1] [DecidableEq ι1] [Fintype κ1] [DecidableEq κ1] in
/-- The matrix in reindexed coordinates is the reindexed matrix. PROVED. -/
theorem matIn_reindex {V W : Type} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    (e : V ≃ₗ[A] (ι0 → A)) (e' : W ≃ₗ[A] (ι1 → A)) (σ : κ0 ≃ ι0) (τ : κ1 ≃ ι1)
    (φ : V →ₗ[A] W) :
    matIn (e.trans (LinearEquiv.funCongrLeft A A σ)) (e'.trans (LinearEquiv.funCongrLeft A A τ)) φ =
      (matIn e e' φ).submatrix τ σ := by
  refine Matrix.ext fun r c => ?_
  simp only [matIn, LinearMap.toMatrix'_apply, Matrix.submatrix_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
    LinearEquiv.funCongrLeft_apply, LinearEquiv.funCongrLeft_symm, LinearMap.funLeft_apply]
  have hs : (LinearMap.funLeft A A ⇑σ.symm) (Pi.single c (1 : A)) = Pi.single (σ c) 1 := by
    funext k
    simp only [LinearMap.funLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]
  rw [hs]

/-- **A four-term free basis, reindexed.** Definition. -/
def FourFree.reindex (bY : FourFree Y ι0 ι1 ι2 ι3) (σ0 : κ0 ≃ ι0) (σ1 : κ1 ≃ ι1)
    (σ2 : κ2 ≃ ι2) (σ3 : κ3 ≃ ι3) : FourFree Y κ0 κ1 κ2 κ3 where
  e0 := bY.e0.trans (LinearEquiv.funCongrLeft A A σ0)
  e1 := bY.e1.trans (LinearEquiv.funCongrLeft A A σ1)
  e2 := bY.e2.trans (LinearEquiv.funCongrLeft A A σ2)
  e3 := bY.e3.trans (LinearEquiv.funCongrLeft A A σ3)
  lo := bY.lo
  hi := bY.hi

end Reindex

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.StageHE
