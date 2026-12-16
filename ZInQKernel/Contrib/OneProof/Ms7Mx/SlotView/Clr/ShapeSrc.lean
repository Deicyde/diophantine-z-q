import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeStage
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.PadForm

/-!
# clrIn-univ, chain-built transfer (γ): the padded form of a padded source

For a homotopy family source whose stage model is a padded, reindexed retained model
(`homotopyModelReindex (concretePaddedModel RM k) (Equiv.refl _) e1 e2 (Equiv.refl _)`), the
augmented stage differentials are the padded matrices of `RM` in the coordinates `e1.symm`,
`e2.symm`:

* `matIn_eq_mat01/12/23` (PROVED): main's `matIn` of a four-term free model is the model matrix;
* **`src_d0_padded`, `src_d1_padded`, `src_d2_padded`** (PROVED).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Manuscript.RC.Wiring (FourFree matIn RetainedModel)
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7E3.Padding (homotopyModelReindex concretePaddedModel)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr (mat01 mat12 mat23 mat01_reindex mat12_reindex
  mat23_reindex mat01_padFree mat12_padFree mat23_padFree)
open ZInQ.Contrib.OneProof.Ms2Retained (Ix1 Ix2 famToStageA)

section Mat

variable {A : Type} [CommRing A] {Y : GCx A} {ι0 ι1 ι2 ι3 : Type}

/-- `matIn` of `d⁰` is `mat01`. PROVED. -/
theorem matIn_eq_mat01 [Fintype ι0] [DecidableEq ι0] (b : FourFree Y ι0 ι1 ι2 ι3) :
    matIn b.e0 b.e1 (Y.d 0 1 rfl) = mat01 b :=
  Matrix.ext fun r c => LinearMap.toMatrix'_apply _ r c

/-- `matIn` of `d¹` is `mat12`. PROVED. -/
theorem matIn_eq_mat12 [Fintype ι1] [DecidableEq ι1] (b : FourFree Y ι0 ι1 ι2 ι3) :
    matIn b.e1 b.e2 (Y.d 1 2 rfl) = mat12 b :=
  Matrix.ext fun r c => LinearMap.toMatrix'_apply _ r c

/-- `matIn` of `d²` is `mat23`. PROVED. -/
theorem matIn_eq_mat23 [Fintype ι2] [DecidableEq ι2] (b : FourFree Y ι0 ι1 ι2 ι3) :
    matIn b.e2 b.e3 (Y.d 2 3 rfl) = mat23 b :=
  Matrix.ext fun r c => LinearMap.toMatrix'_apply _ r c

end Mat

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (S : HomotopyFamilySource b N) {i : ℕ}
  (hi : i ∈ S.G) {B1 B2 : Type}
  (RM : RetainedModel (S.X i) (Fin S.m0) B1 B2 (Fin S.m2)) (k : ℕ)
  (e1 : B1 ⊕ Fin k ≃ Ix1 S.m0 S.m1 N) (e2 : B2 ⊕ Fin k ≃ Ix2 S.m1 S.m2 N)

/-- **The augmented `d⁰` of a padded source stage.** PROVED. -/
theorem src_d0_padded
    (hRM : S.RM i hi = homotopyModelReindex (concretePaddedModel RM k) (Equiv.refl _) e1 e2
      (Equiv.refl _)) :
    (S.d0 i).map (augS b i) = (padD0 (K := Fin k)
      (((mat01 RM.b).map (famToStageA i b)).map (augS b i))).submatrix e1.symm
        (Equiv.refl (Fin S.m0)) := by
  have e : S.d0 i = (matIn (S.RM i hi).b.e0 (S.RM i hi).b.e1
      ((S.RM i hi).Y.d 0 1 rfl)).map (famToStageA i b) :=
    dite_eq_left_of_eq_true (eq_true hi)
  rw [e, hRM, matIn_eq_mat01]
  show ((mat01 (ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex
    (ZInQ.Contrib.OneProof.Ms3Clearing.padFree k RM.b) (Equiv.refl _) e1 e2 (Equiv.refl _))).map
      (famToStageA i b)).map (augS b i) = _
  rw [mat01_reindex, mat01_padFree]
  refine Matrix.ext fun r c => ?_
  rcases h : e1.symm r with y | y
  · simp [Matrix.submatrix_apply, h]
  · simp [Matrix.submatrix_apply, h]

/-- **The augmented `d¹` of a padded source stage.** PROVED. -/
theorem src_d1_padded [Fintype B1] [DecidableEq B1]
    (hRM : S.RM i hi = homotopyModelReindex (concretePaddedModel RM k) (Equiv.refl _) e1 e2
      (Equiv.refl _)) :
    (S.d1 i).map (augS b i) = (padD1 (K := Fin k)
      (((mat12 RM.b).map (famToStageA i b)).map (augS b i))).submatrix e2.symm e1.symm := by
  have e : S.d1 i = (matIn (S.RM i hi).b.e1 (S.RM i hi).b.e2
      ((S.RM i hi).Y.d 1 2 rfl)).map (famToStageA i b) :=
    dite_eq_left_of_eq_true (eq_true hi)
  rw [e, hRM, matIn_eq_mat12]
  show ((mat12 (ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex
    (ZInQ.Contrib.OneProof.Ms3Clearing.padFree k RM.b) (Equiv.refl _) e1 e2 (Equiv.refl _))).map
      (famToStageA i b)).map (augS b i) = _
  rw [mat12_reindex, mat12_padFree]
  refine Matrix.ext fun r c => ?_
  rcases h : e2.symm r with y | y <;> rcases h' : e1.symm c with z | z
  · simp [Matrix.submatrix_apply, h, h']
  · simp [Matrix.submatrix_apply, h, h']
  · simp [Matrix.submatrix_apply, h, h']
  · by_cases hyz : y = z
    · subst hyz
      simp [Matrix.submatrix_apply, h, h']
    · simp [Matrix.submatrix_apply, h, h', Matrix.one_apply_ne hyz]

/-- **The augmented `d²` of a padded source stage.** PROVED. -/
theorem src_d2_padded [Fintype B2] [DecidableEq B2]
    (hRM : S.RM i hi = homotopyModelReindex (concretePaddedModel RM k) (Equiv.refl _) e1 e2
      (Equiv.refl _)) :
    (S.d2 i).map (augS b i) = (padD2 (K := Fin k)
      (((mat23 RM.b).map (famToStageA i b)).map (augS b i))).submatrix (Equiv.refl (Fin S.m2))
        e2.symm := by
  have e : S.d2 i = (matIn (S.RM i hi).b.e2 (S.RM i hi).b.e3
      ((S.RM i hi).Y.d 2 3 rfl)).map (famToStageA i b) :=
    dite_eq_left_of_eq_true (eq_true hi)
  rw [e, hRM, matIn_eq_mat23]
  show ((mat23 (ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex
    (ZInQ.Contrib.OneProof.Ms3Clearing.padFree k RM.b) (Equiv.refl _) e1 e2 (Equiv.refl _))).map
      (famToStageA i b)).map (augS b i) = _
  rw [mat23_reindex, mat23_padFree]
  refine Matrix.ext fun r c => ?_
  rcases h : e2.symm c with y | y
  · simp [Matrix.submatrix_apply, h]
  · simp [Matrix.submatrix_apply, h]

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
