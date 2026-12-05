import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeLimHE

/-!
# clrIn-univ, chain-built transfer (γ): the support shape from padded stage data

**`exists_supportShape_of_padded`** (PROVED, given `PaddedHEIso` as an explicit hypothesis): let
the augmented stage models of the source be eventually a minimal complex `a i` plus `K` unit disks
in fixed explicit coordinates; let `D i` be stage complexes on the source index types with
`T = Y = 0` and block-diagonal `B`, homotopy equivalent to the augmented stage models; and let a
per-place basis change match the limit blocks with `L.A`. Then explicit bases give the support
shape.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix Filter IsLocalRing
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Manuscript.RC.Limits (StageA stageMap Lambda)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA scalarMatLim scalarMatLim_mul)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7Mx.E3

/-- Transport of a homotopy equivalence along equalities of both complexes. Definition. -/
def HEqI.cast {R : Type} [CommRing R] {X0 X1 X2 X3 : Type} [Fintype X0] [Fintype X1]
    [Fintype X2] [Fintype X3] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    {d0 d0' e0 e0' : Matrix X1 X0 R} {d1 d1' e1 e1' : Matrix X2 X1 R}
    {d2 d2' e2 e2' : Matrix X3 X2 R} (H : HEqI d0 d1 d2 e0 e1 e2)
    (h0 : d0 = d0') (h1 : d1 = d1') (h2 : d2 = d2') (k0 : e0 = e0') (k1 : e1 = e1')
    (k2 : e2 = e2') : HEqI d0' d1' d2' e0' e1' e2' := by
  subst h0 h1 h2 k0 k1 k2
  exact H

variable {b : ℕ} {N0 : Type} [Fintype N0] [DecidableEq N0]

section PlaceOld

variable {R : Type} [CommRing R]

/-- The place change is the identity on the old rows. PROVED. -/
theorem toRows₁_placeConj {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    (w : N0 → Matrix (Fin 2) (Fin 2) R) (M : Matrix (D ⊕ (Fin 2 × N0)) X R) :
    (placeQ D w * M * (1 : Matrix X X R)).toRows₁ = M.toRows₁ := by
  rw [Matrix.mul_one]
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, Matrix.toRows₁, Fintype.sum_sum_type, Matrix.one_apply]

/-- The place conjugation is the identity on the old block. PROVED. -/
theorem toBlocks₁₁_placeConj {D D' : Type} [Fintype D] [DecidableEq D] [Fintype D']
    [DecidableEq D'] (w w' : N0 → Matrix (Fin 2) (Fin 2) R)
    (M : Matrix (D ⊕ (Fin 2 × N0)) (D' ⊕ (Fin 2 × N0)) R) :
    (placeQ D w * M * placeQ D' w').toBlocks₁₁ = M.toBlocks₁₁ := by
  rw [← Matrix.fromBlocks_toBlocks M, placeQ, placeQ, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

/-- The place change is the identity on the old columns. PROVED. -/
theorem toCols₁_placeConj {X D : Type} [Fintype D] [DecidableEq D]
    (w' : N0 → Matrix (Fin 2) (Fin 2) R) (M : Matrix X (D ⊕ (Fin 2 × N0)) R) :
    (M * placeQ D w').toCols₁ = M.toCols₁ := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, Matrix.toCols₁, Fintype.sum_sum_type, Matrix.one_apply]

end PlaceOld

variable {S : HomotopyFamilySource b (Fin 2 × N0)} {U : Ultrafilter ℕ}
  (hU : (U : Filter ℕ) ≤ cofinite)
  {Y0 Y1 Y2 Y3 K : Type} [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3] [Fintype K]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq K]

/-- **The support shape from padded stage data.** PROVED (with `PaddedHEIso` as hypothesis). -/
theorem exists_supportShape_of_padded (hIso : PaddedHEIso) {L : FrobeniusBlocks N0}
    {G : Set ℕ} (hG : ∀ᶠ i in (U : Filter ℕ), i ∈ G)
    (e0 : Fin S.m0 ≃ Y0) (e1 : IxA S ≃ Y1 ⊕ K) (e2 : IxB S ≃ Y2 ⊕ K) (e3 : Fin S.m2 ≃ Y3)
    (a0 : ∀ i, Matrix Y1 Y0 (StageA i)) (a1 : ∀ i, Matrix Y2 Y1 (StageA i))
    (a2 : ∀ i, Matrix Y3 Y2 (StageA i))
    (hsrc0 : ∀ i, i ∈ G → ((S.d0 i).map (augS b i) : Matrix (IxA S) (Fin S.m0) _) =
      (padD0 (K := K) (a0 i)).submatrix e1 e0)
    (hsrc1 : ∀ i, i ∈ G → ((S.d1 i).map (augS b i) : Matrix (IxB S) (IxA S) _) =
      (padD1 (K := K) (a1 i)).submatrix e2 e1)
    (hsrc2 : ∀ i, i ∈ G → ((S.d2 i).map (augS b i) : Matrix (Fin S.m2) (IxB S) _) =
      (padD2 (K := K) (a2 i)).submatrix e3 e2)
    (ha10 : ∀ i, i ∈ G → a1 i * a0 i = 0) (ha21 : ∀ i, i ∈ G → a2 i * a1 i = 0)
    (hmin0 : ∀ i, i ∈ G → ∀ r c, a0 i r c ∈ Ideal.map (stageMap i) (maximalIdeal Lambda))
    (hmin1 : ∀ i, i ∈ G → ∀ r c, a1 i r c ∈ Ideal.map (stageMap i) (maximalIdeal Lambda))
    (hmin2 : ∀ i, i ∈ G → ∀ r c, a2 i r c ∈ Ideal.map (stageMap i) (maximalIdeal Lambda))
    (D0 : ∀ i, Matrix (IxA S) (Fin S.m0) (StageA i)) (D1 : ∀ i, Matrix (IxB S) (IxA S) (StageA i))
    (D2 : ∀ i, Matrix (Fin S.m2) (IxB S) (StageA i))
    (hD10 : ∀ i, i ∈ G → D1 i * D0 i = 0) (hD21 : ∀ i, i ∈ G → D2 i * D1 i = 0)
    (H : ∀ i, i ∈ G → HEqI ((padD0 (K := K) (a0 i)).submatrix e1 e0)
      ((padD1 (K := K) (a1 i)).submatrix e2 e1) ((padD2 (K := K) (a2 i)).submatrix e3 e2)
      (D0 i) (D1 i) (D2 i))
    (blk : ∀ i, N0 → Matrix (Fin 2) (Fin 2) (StageA i))
    (hB : ∀ i, i ∈ G → (D1 i).toBlocks₂₂ = Matrix.blockDiagonal (blk i))
    (hT : ∀ i, i ∈ G → (D1 i).toBlocks₂₁ = 0) (hY : ∀ i, i ∈ G → (D0 i).toRows₂ = 0)
    (w w' : N0 → Matrix (Fin 2) (Fin 2) Lam) (hw : ∀ v, w' v * w v = 1) (hw' : ∀ v, w v * w' v = 1)
    (hwA : ∀ v, w v * scalarMatLim (ulimA U hU) (fun i => blk i v) * w' v = L.A v) :
    ∃ P : FullBases Lam S.m0 S.m1 S.m2 (Fin 2 × N0),
      SupportShape (conjLimR S (liftBases (b := b) P) U hU) (Equiv.refl _) L ∧
      (conjFull (augLim S U hU) P).c0 = (scalarMatLim (ulimA U hU) D0).toRows₁ ∧
      (conjFull (augLim S U hU) P).P = (scalarMatLim (ulimA U hU) D1).toBlocks₁₁ ∧
      (conjFull (augLim S U hU) P).U = (scalarMatLim (ulimA U hU) D2).toCols₁ := by
  -- the limit minimal part and target
  set A0 := scalarMatLim (ulimA U hU) a0
  set A1 := scalarMatLim (ulimA U hU) a1
  set A2 := scalarMatLim (ulimA U hU) a2
  set E0 := scalarMatLim (ulimA U hU) D0
  set E1 := scalarMatLim (ulimA U hU) D1
  set E2 := scalarMatLim (ulimA U hU) D2
  have hA10 : A1 * A0 = 0 := by
    rw [← scalarMatLim_mul, ← slim_zero hU]
    exact slim_congr hU (hG.mono ha10)
  have hA21 : A2 * A1 = 0 := by
    rw [← scalarMatLim_mul, ← slim_zero hU]
    exact slim_congr hU (hG.mono ha21)
  have hE10 : E1 * E0 = 0 := by
    rw [← scalarMatLim_mul, ← slim_zero hU]
    exact slim_congr hU (hG.mono hD10)
  have hE21 : E2 * E1 = 0 := by
    rw [← scalarMatLim_mul, ← slim_zero hU]
    exact slim_congr hU (hG.mono hD21)
  have hm0 := slim_mem_maximalIdeal hU (A := a0) (hG.mono hmin0)
  have hm1 := slim_mem_maximalIdeal hU (A := a1) (hG.mono hmin1)
  have hm2 := slim_mem_maximalIdeal hU (A := a2) (hG.mono hmin2)
  have HL := (heqI_slim hU H hG).cast (slim_padD0 hU a0 e1 e0) (slim_padD1 hU a1 e2 e1)
    (slim_padD2 hU a2 e3 e2) rfl rfl rfl
  obtain ⟨Φ0, Ψ0, Φ1, Ψ1, Φ2, Ψ2, Φ3, Ψ3, i0, i0', i1, i1', i2, i2', i3, i3', c0, c1, c2⟩ :=
    hIso Lam Y0 Y1 Y2 Y3 K (Fin S.m0) (IxA S) (IxB S) (Fin S.m2) A0 A1 A2 hA10 hA21 hm0 hm1 hm2
      e0 e1 e2 e3 E0 E1 E2 hE10 hE21 HL
  -- the augmented limit is the padded limit
  have hl0 : scalarMatLim (ulimA U hU)
      (fun i => ((S.d0 i).map (augS b i) : Matrix (IxA S) (Fin S.m0) _)) =
      (padD0 (K := K) A0).submatrix e1 e0 :=
    (slim_congr hU (hG.mono hsrc0)).trans (slim_padD0 hU a0 e1 e0)
  have hl1 : scalarMatLim (ulimA U hU)
      (fun i => ((S.d1 i).map (augS b i) : Matrix (IxB S) (IxA S) _)) =
      (padD1 (K := K) A1).submatrix e2 e1 :=
    (slim_congr hU (hG.mono hsrc1)).trans (slim_padD1 hU a1 e2 e1)
  -- compose with the place change
  have q1 := placeQ_mul (Fin S.m0 ⊕ Unit ⊕ Fin S.m1) hw
  have q1' := placeQ_mul (Fin S.m0 ⊕ Unit ⊕ Fin S.m1) hw'
  have q2 := placeQ_mul (Fin S.m1 ⊕ Unit ⊕ Fin S.m2) hw
  have q2' := placeQ_mul (Fin S.m1 ⊕ Unit ⊕ Fin S.m2) hw'
  have hB₀ : E1.toBlocks₂₂ =
      Matrix.blockDiagonal fun v => scalarMatLim (ulimA U hU) fun i => blk i v := by
    rw [← slim_blockDiagonal hU]
    exact slim_congr hU (hG.mono fun i hi => hB i hi)
  have hT₀ : E1.toBlocks₂₁ = 0 := by
    have e : ∀ᶠ i in (U : Filter ℕ), (D1 i).toBlocks₂₁ =
        (0 : Matrix (Fin 2 × N0) (Fin S.m0 ⊕ Unit ⊕ Fin S.m1) _) := hG.mono hT
    exact (slim_congr hU e).trans (slim_zero hU)
  have hY₀ : E0.toRows₂ = 0 := by
    have e : ∀ᶠ i in (U : Filter ℕ), (D0 i).toRows₂ =
        (0 : Matrix (Fin 2 × N0) (Fin S.m0) _) := hG.mono hY
    exact (slim_congr hU e).trans (slim_zero hU)
  have hl2 : scalarMatLim (ulimA U hU)
      (fun i => ((S.d2 i).map (augS b i) : Matrix (Fin S.m2) (IxB S) _)) =
      (padD2 (K := K) A2).submatrix e3 e2 :=
    (slim_congr hU (hG.mono hsrc2)).trans (slim_padD2 hU a2 e3 e2)
  have j1 : (placeQ _ w * Φ1) * (Ψ1 * placeQ _ w') = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φ1, i1, Matrix.one_mul, q1']
  have j1' : (Ψ1 * placeQ _ w') * (placeQ _ w * Φ1) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (placeQ _ w'), q1, Matrix.one_mul, i1']
  have j2 : (placeQ _ w * Φ2) * (Ψ2 * placeQ _ w') = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φ2, i2, Matrix.one_mul, q2']
  have j2' : (Ψ2 * placeQ _ w') * (placeQ _ w * Φ2) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (placeQ _ w'), q2, Matrix.one_mul, i2']
  have k0 : (placeQ _ w * Φ1) * scalarMatLim (ulimA U hU)
      (fun i => ((S.d0 i).map (augS b i) : Matrix (IxA S) (Fin S.m0) _)) * Ψ0 =
      placeQ (Fin S.m0 ⊕ Unit ⊕ Fin S.m1) w * E0 * (1 : Matrix (Fin S.m0) (Fin S.m0) Lam) := by
    rw [hl0, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Ψ0, c0, Matrix.mul_one]
  have k1 : (placeQ _ w * Φ2) * scalarMatLim (ulimA U hU)
      (fun i => ((S.d1 i).map (augS b i) : Matrix (IxB S) (IxA S) _)) * (Ψ1 * placeQ _ w') =
      placeQ (Fin S.m1 ⊕ Unit ⊕ Fin S.m2) w * E1 * placeQ (Fin S.m0 ⊕ Unit ⊕ Fin S.m1) w' := by
    rw [hl1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Ψ1 * _),
      ← Matrix.mul_assoc _ Ψ1, c1, ← Matrix.mul_assoc]
  have k2 : Φ3 * scalarMatLim (ulimA U hU)
      (fun i => ((S.d2 i).map (augS b i) : Matrix (Fin S.m2) (IxB S) _)) * (Ψ2 * placeQ _ w') =
      E2 * placeQ (Fin S.m1 ⊕ Unit ⊕ Fin S.m2) w' := by
    rw [hl2, ← Matrix.mul_assoc, c2]
  refine ⟨isoBases (augLim S U hU) Φ0 Ψ0 (placeQ _ w * Φ1) (Ψ1 * placeQ _ w')
    (placeQ _ w * Φ2) (Ψ2 * placeQ _ w') Φ3 Ψ3 i0 i0' j1 j1' j2 j2' i3 i3',
    supportShape_of_iso Φ0 Ψ0 (placeQ _ w * Φ1) (Ψ1 * placeQ _ w')
    (placeQ _ w * Φ2) (Ψ2 * placeQ _ w') Φ3 Ψ3 i0 i0' j1 j1' j2 j2' i3 i3'
    (placeQ (Fin S.m0 ⊕ Unit ⊕ Fin S.m1) w * E0 * (1 : Matrix (Fin S.m0) (Fin S.m0) Lam))
    (placeQ (Fin S.m1 ⊕ Unit ⊕ Fin S.m2) w * E1 * placeQ (Fin S.m0 ⊕ Unit ⊕ Fin S.m1) w')
    k0 k1 ?_ ?_ ?_, ?_, ?_, ?_⟩
  · rw [toBlocks₂₂_placeConj, hB₀, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    exact congrArg Matrix.blockDiagonal (funext hwA)
  · rw [toBlocks₂₁_placeConj, hT₀, Matrix.mul_zero]
  · rw [toRows₂_placeConj, hY₀, Matrix.mul_zero]
  · exact ((congrArg (fun M => ((placeQ _ w * Φ1) * M * Ψ0).toRows₁) (augLim_dA0 S hU)).symm.trans
      (congrArg Matrix.toRows₁ k0)).trans (toRows₁_placeConj w E0)
  · exact ((congrArg (fun M => ((placeQ _ w * Φ2) * M * (Ψ1 * placeQ _ w')).toBlocks₁₁)
      (augLim_dA1 S hU)).symm.trans (congrArg Matrix.toBlocks₁₁ k1)).trans
      (toBlocks₁₁_placeConj w w' E1)
  · exact ((congrArg (fun M => (Φ3 * M * (Ψ2 * placeQ _ w')).toCols₁)
      (augLim_dA2 S hU)).symm.trans (congrArg Matrix.toCols₁ k2)).trans (toCols₁_placeConj w' E2)

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
