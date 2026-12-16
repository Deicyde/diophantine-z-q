import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeLimHE

/-!
# clrIn-univ, chain-built transfer (γ): two-slot padding

A minimal four-term complex `a` padded by `K` unit disks in degrees 1→2 and `K'` unit disks in
degrees 2→3, on `(Y0, Y1 ⊕ K, (Y2 ⊕ K) ⊕ K', Y3 ⊕ K')`:

* `padE0 a0 = fromRows a0 0`, `padE1 a1 = fromRows (fromBlocks a1 0 0 1) 0`,
  `padE2 a2 = fromBlocks (fromCols a2 0) 0 0 1` (definitions);
* **`PaddedHEIso2`** (Prop): over a local ring, a two-slot padded minimal complex (reindexed by
  explicit equivalences) and any complex homotopy equivalent to it on the same index types are
  conjugate by explicit invertible bases;
* `slim_padE0/1/2` (PROVED): ultralimits of reindexed two-slot padded stage complexes.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix Filter IsLocalRing
open ZInQ.Manuscript.RC.Limits (StageA)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA scalarMatLim)

section Pad2

variable {R : Type} [CommRing R] {K K' : Type} [DecidableEq K] [DecidableEq K']

/-- The two-slot padded `d⁰`. Definition. -/
abbrev padE0 {Y0 Y1 : Type} (a0 : Matrix Y1 Y0 R) : Matrix (Y1 ⊕ K) Y0 R :=
  Matrix.fromRows a0 0

/-- The two-slot padded `d¹`. Definition. -/
abbrev padE1 {Y1 Y2 : Type} (a1 : Matrix Y2 Y1 R) : Matrix ((Y2 ⊕ K) ⊕ K') (Y1 ⊕ K) R :=
  Matrix.fromRows (Matrix.fromBlocks a1 0 0 1) 0

/-- The two-slot padded `d²`. Definition. -/
abbrev padE2 {Y2 Y3 : Type} (a2 : Matrix Y3 Y2 R) : Matrix (Y3 ⊕ K') ((Y2 ⊕ K) ⊕ K') R :=
  Matrix.fromBlocks (Matrix.fromCols a2 0) 0 0 1

end Pad2

/-- **The standalone two-slot target.** Over a local ring `R`: let `a` be a minimal four-term
complex (entries in `𝔪`), padded by `K` unit disks in degrees 1→2 and `K'` in degrees 2→3, and
reindexed by explicit equivalences; let `D` be any four-term complex on the same index types that is
homotopy equivalent to it. Then they are conjugate by explicit invertible bases.
Definition (Prop). -/
def PaddedHEIso2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (Y0 Y1 Y2 Y3 K K' X0 X1 X2 X3 : Type)
    [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3] [Fintype K] [Fintype K']
    [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq K]
    [DecidableEq K']
    [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3]
    [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    (a0 : Matrix Y1 Y0 R) (a1 : Matrix Y2 Y1 R) (a2 : Matrix Y3 Y2 R),
    a1 * a0 = 0 → a2 * a1 = 0 →
    (∀ i j, a0 i j ∈ maximalIdeal R) → (∀ i j, a1 i j ∈ maximalIdeal R) →
    (∀ i j, a2 i j ∈ maximalIdeal R) →
    ∀ (e0 : X0 ≃ Y0) (e1 : X1 ≃ Y1 ⊕ K) (e2 : X2 ≃ (Y2 ⊕ K) ⊕ K') (e3 : X3 ≃ Y3 ⊕ K')
      (D0 : Matrix X1 X0 R) (D1 : Matrix X2 X1 R) (D2 : Matrix X3 X2 R),
      D1 * D0 = 0 → D2 * D1 = 0 →
      HEqI ((padE0 (K := K) a0).submatrix e1 e0) ((padE1 (K := K) (K' := K') a1).submatrix e2 e1)
        ((padE2 (K := K) (K' := K') a2).submatrix e3 e2) D0 D1 D2 →
      ∃ (Φ0 Ψ0 : Matrix X0 X0 R) (Φ1 Ψ1 : Matrix X1 X1 R) (Φ2 Ψ2 : Matrix X2 X2 R)
        (Φ3 Ψ3 : Matrix X3 X3 R),
        Φ0 * Ψ0 = 1 ∧ Ψ0 * Φ0 = 1 ∧ Φ1 * Ψ1 = 1 ∧ Ψ1 * Φ1 = 1 ∧ Φ2 * Ψ2 = 1 ∧ Ψ2 * Φ2 = 1 ∧
        Φ3 * Ψ3 = 1 ∧ Ψ3 * Φ3 = 1 ∧
        Φ1 * (padE0 (K := K) a0).submatrix e1 e0 * Ψ0 = D0 ∧
        Φ2 * (padE1 (K := K) (K' := K') a1).submatrix e2 e1 * Ψ1 = D1 ∧
        Φ3 * (padE2 (K := K) (K' := K') a2).submatrix e3 e2 * Ψ2 = D2

section Lim

variable {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
  {Y0 Y1 Y2 Y3 K K' X0 X1 X2 X3 : Type} [DecidableEq K] [DecidableEq K']

omit [DecidableEq K] [DecidableEq K'] in
/-- The ultralimit of two-slot padded reindexed `d⁰`s. PROVED. -/
theorem slim_padE0 (a : ∀ i, Matrix Y1 Y0 (StageA i)) (e1 : X1 ≃ Y1 ⊕ K) (e0 : X0 ≃ Y0) :
    scalarMatLim (ulimA U hU) (fun i => (padE0 (K := K) (a i)).submatrix e1 e0) =
      (padE0 (K := K) (scalarMatLim (ulimA U hU) a)).submatrix e1 e0 :=
  slim_padD0 hU a e1 e0

omit [DecidableEq K'] in
/-- The ultralimit of two-slot padded reindexed `d¹`s. PROVED. -/
theorem slim_padE1 (a : ∀ i, Matrix Y2 Y1 (StageA i)) (e2 : X2 ≃ (Y2 ⊕ K) ⊕ K')
    (e1 : X1 ≃ Y1 ⊕ K) :
    scalarMatLim (ulimA U hU) (fun i => (padE1 (K := K) (K' := K') (a i)).submatrix e2 e1) =
      (padE1 (K := K) (K' := K') (scalarMatLim (ulimA U hU) a)).submatrix e2 e1 := by
  refine Matrix.ext fun r c => ?_
  show ulimA U hU (fun i => padE1 (K := K) (K' := K') (a i) (e2 r) (e1 c)) =
    padE1 (K := K) (K' := K') (scalarMatLim (ulimA U hU) a) (e2 r) (e1 c)
  rcases e2 r with y | k'
  · have := congrFun (congrFun (slim_padD1 hU (K := K) a (Equiv.refl _) (Equiv.refl _)) y) (e1 c)
    exact this
  · exact map_zero (ulimA U hU)

omit [DecidableEq K] in
/-- The ultralimit of two-slot padded reindexed `d²`s. PROVED. -/
theorem slim_padE2 (a : ∀ i, Matrix Y3 Y2 (StageA i)) (e3 : X3 ≃ Y3 ⊕ K')
    (e2 : X2 ≃ (Y2 ⊕ K) ⊕ K') :
    scalarMatLim (ulimA U hU) (fun i => (padE2 (K := K) (K' := K') (a i)).submatrix e3 e2) =
      (padE2 (K := K) (K' := K') (scalarMatLim (ulimA U hU) a)).submatrix e3 e2 := by
  refine Matrix.ext fun r c => ?_
  show ulimA U hU (fun i => padE2 (K := K) (K' := K') (a i) (e3 r) (e2 c)) =
    padE2 (K := K) (K' := K') (scalarMatLim (ulimA U hU) a) (e3 r) (e2 c)
  rcases e3 r with y | k' <;> rcases e2 c with z | k''
  · have := congrFun (congrFun (slim_padD2 hU (K := K) a (Equiv.refl _) (Equiv.refl _)) y) z
    exact this
  · exact map_zero (ulimA U hU)
  · exact map_zero (ulimA U hU)
  · by_cases h : k' = k''
    · subst h
      simp only [padE2, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq]
      exact map_one (ulimA U hU)
    · simp only [padE2, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_ne h]
      exact map_zero (ulimA U hU)

end Lim

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
