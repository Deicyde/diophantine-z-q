import ZInQKernel.Contrib.OneProof.Ms7E3.Padding.Homotopy

/-!
# (c) export for the padded rigidity step: padded models are "minimal ⊕ unit disks"

For any four-term finite free model `b : FourFree Y ι₀ ι₁ ι₂ ι₃` the differentials have matrices
`mat01 b`, `mat12 b`, `mat23 b` (column `j` = image of the `j`-th basis vector). Main's padding
`padFree k b` (the bases of `padCx Y k = Y ⊕ k unit disks in degrees 1 → 2`) has the block form

* `mat01 (padFree k b) = fromRows (mat01 b) 0`,
* `mat12 (padFree k b) = fromBlocks (mat12 b) 0 0 1`,
* `mat23 (padFree k b) = fromCols (mat23 b) 0`,

and reindexing a basis reindexes the matrices (`mat*_reindex`). All PROVED.

Provenance (c), for 1564904b's padded rigidity.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Manuscript.RC.Wiring (FourFree)
open ZInQ.Contrib.OneProof.Ms3Clearing (padCx padFree padE DiskIx diskD diskD_apply_one)

variable {A : Type} [CommRing A] {Y : GCx A} {ι0 ι1 ι2 ι3 : Type}

/-- The matrix of `d⁰` in the bases `b`. -/
def mat01 [DecidableEq ι0] (b : FourFree Y ι0 ι1 ι2 ι3) : Matrix ι1 ι0 A :=
  fun i j => b.e1 (Y.d 0 1 rfl (b.e0.symm (Pi.single j 1))) i

/-- The matrix of `d¹` in the bases `b`. -/
def mat12 [DecidableEq ι1] (b : FourFree Y ι0 ι1 ι2 ι3) : Matrix ι2 ι1 A :=
  fun i j => b.e2 (Y.d 1 2 rfl (b.e1.symm (Pi.single j 1))) i

/-- The matrix of `d²` in the bases `b`. -/
def mat23 [DecidableEq ι2] (b : FourFree Y ι0 ι1 ι2 ι3) : Matrix ι3 ι2 A :=
  fun i j => b.e3 (Y.d 2 3 rfl (b.e2.symm (Pi.single j 1))) i

theorem single_comp_equiv {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι) (j : ι) :
    (fun x => (Pi.single j (1 : A) : ι → A) (e x)) = Pi.single (e.symm j) 1 := by
  funext x
  simp only [Pi.single_apply, Equiv.eq_symm_apply]

/-- Reindexing the bases reindexes the matrix of `d¹`. PROVED. -/
theorem mat12_reindex {κ0 κ1 κ2 κ3 : Type} [DecidableEq ι1] [DecidableEq κ1]
    (b : FourFree Y ι0 ι1 ι2 ι3) (e0 : ι0 ≃ κ0) (e1 : ι1 ≃ κ1) (e2 : ι2 ≃ κ2) (e3 : ι3 ≃ κ3) :
    mat12 (ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex b e0 e1 e2 e3) =
      (mat12 b).submatrix e2.symm e1.symm := by
  ext i j
  simp [mat12, ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex, LinearEquiv.funCongrLeft,
    LinearMap.funLeft]
  rw [show ((Pi.single j (1 : A) : κ1 → A) ∘ ⇑e1) = Pi.single (e1.symm j) 1 from
    single_comp_equiv e1 j]

/-- **The padded model's `d¹` is `fromBlocks (d¹ of the model) 0 0 1`.** PROVED. -/
theorem mat12_padFree {B0 B1 B2 B3 : Type} [DecidableEq B1] (k : ℕ)
    (b : FourFree Y B0 B1 B2 B3) :
    mat12 (padFree k b) = Matrix.fromBlocks (mat12 b) 0 0 (1 : Matrix (Fin k) (Fin k) A) := by
  have hl : ∀ j : B1, ((LinearEquiv.sumArrowLequivProdArrow B1 (DiskIx k 1) A A)
      (Pi.single (Sum.inl j) 1)).1 = Pi.single j 1 := fun j => by
    funext x
    simp [LinearEquiv.sumArrowLequivProdArrow, Pi.single_apply]
  have hr : ∀ j : DiskIx k 1, ((LinearEquiv.sumArrowLequivProdArrow B1 (DiskIx k 1) A A)
      (Pi.single (Sum.inr j) 1)).1 = 0 := fun j => by
    funext x
    simp [LinearEquiv.sumArrowLequivProdArrow]
  unfold padFree
  rw [mat12_reindex]
  ext (i | i) (j | j) <;>
    simp [mat12, padE, padCx, Matrix.fromBlocks, ZInQ.Contrib.OneProof.Ms3Clearing.DiskIx.equiv1,
      ZInQ.Contrib.OneProof.Ms3Clearing.DiskIx.equiv2, diskD_apply_one, Matrix.one_apply,
      Pi.single_apply, hl, hr]

/-- Reindexing the bases reindexes the matrix of `d⁰`. PROVED. -/
theorem mat01_reindex {κ0 κ1 κ2 κ3 : Type} [DecidableEq ι0] [DecidableEq κ0]
    (b : FourFree Y ι0 ι1 ι2 ι3) (e0 : ι0 ≃ κ0) (e1 : ι1 ≃ κ1) (e2 : ι2 ≃ κ2) (e3 : ι3 ≃ κ3) :
    mat01 (ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex b e0 e1 e2 e3) =
      (mat01 b).submatrix e1.symm e0.symm := by
  ext i j
  simp [mat01, ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex, LinearEquiv.funCongrLeft,
    LinearMap.funLeft]
  rw [show ((Pi.single j (1 : A) : κ0 → A) ∘ ⇑e0) = Pi.single (e0.symm j) 1 from
    single_comp_equiv e0 j]

/-- Reindexing the bases reindexes the matrix of `d²`. PROVED. -/
theorem mat23_reindex {κ0 κ1 κ2 κ3 : Type} [DecidableEq ι2] [DecidableEq κ2]
    (b : FourFree Y ι0 ι1 ι2 ι3) (e0 : ι0 ≃ κ0) (e1 : ι1 ≃ κ1) (e2 : ι2 ≃ κ2) (e3 : ι3 ≃ κ3) :
    mat23 (ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex b e0 e1 e2 e3) =
      (mat23 b).submatrix e3.symm e2.symm := by
  ext i j
  simp [mat23, ZInQ.Contrib.CloudB3E1Torsion.fourFreeReindex, LinearEquiv.funCongrLeft,
    LinearMap.funLeft]
  rw [show ((Pi.single j (1 : A) : κ2 → A) ∘ ⇑e2) = Pi.single (e2.symm j) 1 from
    single_comp_equiv e2 j]

/-- **The padded model's `d⁰` is `fromRows (d⁰ of the model) 0`.** PROVED. -/
theorem mat01_padFree {B0 B1 B2 B3 : Type} [DecidableEq B0] (k : ℕ)
    (b : FourFree Y B0 B1 B2 B3) :
    mat01 (padFree k b) = Matrix.fromRows (mat01 b) (0 : Matrix (Fin k) B0 A) := by
  have hl : ∀ j : B0, ((LinearEquiv.sumArrowLequivProdArrow B0 (DiskIx k 0) A A)
      (Pi.single (Sum.inl j) 1)).1 = Pi.single j 1 := fun j => by
    funext x
    simp [LinearEquiv.sumArrowLequivProdArrow, Pi.single_apply]
  unfold padFree
  rw [mat01_reindex]
  ext (i | i) j <;>
    simp [mat01, padE, padCx, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      ZInQ.Contrib.OneProof.Ms3Clearing.DiskIx.equiv1,
      hl, ZInQ.Contrib.OneProof.Ms3Clearing.diskD_eq_zero]

/-- **The padded model's `d²` is `fromCols (d² of the model) 0`.** PROVED. -/
theorem mat23_padFree {B0 B1 B2 B3 : Type} [DecidableEq B2] (k : ℕ)
    (b : FourFree Y B0 B1 B2 B3) :
    mat23 (padFree k b) = Matrix.fromCols (mat23 b) (0 : Matrix B3 (Fin k) A) := by
  have hl : ∀ j : B2, ((LinearEquiv.sumArrowLequivProdArrow B2 (DiskIx k 2) A A)
      (Pi.single (Sum.inl j) 1)).1 = Pi.single j 1 := fun j => by
    funext x
    simp [LinearEquiv.sumArrowLequivProdArrow, Pi.single_apply]
  have hr : ∀ j : DiskIx k 2, ((LinearEquiv.sumArrowLequivProdArrow B2 (DiskIx k 2) A A)
      (Pi.single (Sum.inr j) 1)).1 = 0 := fun j => by
    funext x
    simp [LinearEquiv.sumArrowLequivProdArrow]
  unfold padFree
  rw [mat23_reindex]
  ext i (j | j) <;>
    simp [mat23, padE, padCx, Matrix.fromCols, ZInQ.Contrib.OneProof.Ms3Clearing.DiskIx.equiv2,
      hl, hr]

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
