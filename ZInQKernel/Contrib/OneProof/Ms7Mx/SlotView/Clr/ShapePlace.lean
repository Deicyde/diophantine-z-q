import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeLim

/-!
# clrIn-univ, chain-built transfer (γ), part 3: the per-place basis change

The stage targets (P₀'s chain-built models) have block-diagonal disk blocks `blk i v` at the new
places; the support form asks for the Frobenius blocks `L.A v` of `ms6BlocksAtV`. A per-place basis
change `w v` at the limit (`Clr.placeBasis_hA_stage`) matches them:

* `placeQ w`: the identity on the old index, `blockDiagonal w` on the new places;
* `placeQ_mul`, `toBlocks₂₂_placeConj`, `toBlocks₂₁_placeConj`, `toRows₂_placeConj` (PROVED);
* `slim_blockDiagonal` (PROVED): the matrix ultralimit of block-diagonal matrices.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix Filter
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Manuscript.RC.Limits (StageA)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA scalarMatLim scalarMatLim_apply)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7Mx.E3

section Place

variable {R : Type} [CommRing R] {N0 : Type} [Fintype N0] [DecidableEq N0]

/-- **The place change**: the identity on the old index, `blockDiagonal w` on the new places.
Definition. -/
abbrev placeQ (D : Type) [Fintype D] [DecidableEq D] (w : N0 → Matrix (Fin 2) (Fin 2) R) :
    Matrix (D ⊕ (Fin 2 × N0)) (D ⊕ (Fin 2 × N0)) R :=
  Matrix.fromBlocks 1 0 0 (Matrix.blockDiagonal w)

/-- Inverse place changes compose to `1`. PROVED. -/
theorem placeQ_mul (D : Type) [Fintype D] [DecidableEq D] {w w' : N0 → Matrix (Fin 2) (Fin 2) R}
    (h : ∀ v, w' v * w v = 1) : placeQ D w' * placeQ D w = 1 := by
  have e : Matrix.blockDiagonal w' * Matrix.blockDiagonal w =
      (1 : Matrix (Fin 2 × N0) (Fin 2 × N0) R) := by
    rw [← Matrix.blockDiagonal_mul,
      show (fun v => w' v * w v) = (1 : N0 → Matrix (Fin 2) (Fin 2) R) from funext h,
      Matrix.blockDiagonal_one]
  rw [placeQ, placeQ, Matrix.fromBlocks_multiply, e, ← Matrix.fromBlocks_one]
  simp

/-- The new-place block of a place conjugate. PROVED. -/
theorem toBlocks₂₂_placeConj {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] (w w' : N0 → Matrix (Fin 2) (Fin 2) R)
    (M : Matrix (D ⊕ (Fin 2 × N0)) (D' ⊕ (Fin 2 × N0)) R) :
    (placeQ D w * M * placeQ D' w').toBlocks₂₂ =
      Matrix.blockDiagonal w * M.toBlocks₂₂ * Matrix.blockDiagonal w' := by
  rw [← Matrix.fromBlocks_toBlocks M, placeQ, placeQ, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

/-- The new-to-old block of a place conjugate. PROVED. -/
theorem toBlocks₂₁_placeConj {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] (w w' : N0 → Matrix (Fin 2) (Fin 2) R)
    (M : Matrix (D ⊕ (Fin 2 × N0)) (D' ⊕ (Fin 2 × N0)) R) :
    (placeQ D w * M * placeQ D' w').toBlocks₂₁ = Matrix.blockDiagonal w * M.toBlocks₂₁ := by
  rw [← Matrix.fromBlocks_toBlocks M, placeQ, placeQ, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

/-- The new-place rows of a place change. PROVED. -/
theorem toRows₂_placeConj {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    (w : N0 → Matrix (Fin 2) (Fin 2) R) (M : Matrix (D ⊕ (Fin 2 × N0)) X R) :
    (placeQ D w * M * (1 : Matrix X X R)).toRows₂ = Matrix.blockDiagonal w * M.toRows₂ := by
  rw [Matrix.mul_one]
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, Matrix.toRows₂, Fintype.sum_sum_type]

end Place

section SLimBlock

variable {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) {N0 : Type} [Fintype N0]
  [DecidableEq N0]

omit [Fintype N0] in
/-- The matrix ultralimit of block-diagonal matrices. PROVED. -/
theorem slim_blockDiagonal (blk : ∀ i, N0 → Matrix (Fin 2) (Fin 2) (StageA i)) :
    scalarMatLim (ulimA U hU) (fun i => Matrix.blockDiagonal (blk i)) =
      Matrix.blockDiagonal fun v => scalarMatLim (ulimA U hU) fun i => blk i v := by
  refine Matrix.ext fun ⟨a, v⟩ ⟨c, v'⟩ => ?_
  rw [scalarMatLim_apply]
  by_cases h : v = v'
  · subst h
    simp only [Matrix.blockDiagonal_apply_eq, scalarMatLim_apply]
  · simp only [Matrix.blockDiagonal_apply_ne _ _ _ h]
    exact map_zero (ulimA U hU)

end SLimBlock

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
