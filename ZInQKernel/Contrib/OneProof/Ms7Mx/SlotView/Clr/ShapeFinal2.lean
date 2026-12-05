import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapePad2
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeSmith

/-!
# clrIn-univ, chain-built transfer (γ): the shape and Smith fields, two-slot padding

* **`exists_shape_of_limConj`** (PROVED): an explicit conjugation of the augmented source limit
  onto the limit of stage complexes `D` in support form (with a per-place change) gives the support
  shape, with the old blocks of the limit of `D`;
* **`exists_shape_smith2`** (PROVED, `PaddedHEIso2` as hypothesis): the clearing source's `bases`,
  `shape` and `smithData` fields from two-slot padded stage data (pads `K` in 1→2, `K'` in 2→3), the
  stage-HE glue's output (a named hypothesis) and `St0RankPattern`.

Kinds: PROVED.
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

variable {b : ℕ} {N0 : Type} [Fintype N0] [DecidableEq N0]
  {S : HomotopyFamilySource b (Fin 2 × N0)} {U : Ultrafilter ℕ}
  (hU : (U : Filter ℕ) ≤ cofinite)

/-- **The support shape from a limit conjugation.** PROVED. -/
theorem exists_shape_of_limConj {L : FrobeniusBlocks N0} {G : Set ℕ}
    (hG : ∀ᶠ i in (U : Filter ℕ), i ∈ G)
    (D0 : ∀ i, Matrix (IxA S) (Fin S.m0) (StageA i)) (D1 : ∀ i, Matrix (IxB S) (IxA S) (StageA i))
    (D2 : ∀ i, Matrix (Fin S.m2) (IxB S) (StageA i))
    (blk : ∀ i, N0 → Matrix (Fin 2) (Fin 2) (StageA i))
    (hB : ∀ i, i ∈ G → (D1 i).toBlocks₂₂ = Matrix.blockDiagonal (blk i))
    (hT : ∀ i, i ∈ G → (D1 i).toBlocks₂₁ = 0) (hY : ∀ i, i ∈ G → (D0 i).toRows₂ = 0)
    (w w' : N0 → Matrix (Fin 2) (Fin 2) Lam) (hw : ∀ v, w' v * w v = 1) (hw' : ∀ v, w v * w' v = 1)
    (hwA : ∀ v, w v * scalarMatLim (ulimA U hU) (fun i => blk i v) * w' v = L.A v)
    (Φ0 Ψ0 : Matrix (Fin S.m0) (Fin S.m0) Lam) (Φ1 Ψ1 : Matrix (IxA S) (IxA S) Lam)
    (Φ2 Ψ2 : Matrix (IxB S) (IxB S) Lam) (Φ3 Ψ3 : Matrix (Fin S.m2) (Fin S.m2) Lam)
    (i0 : Φ0 * Ψ0 = 1) (i0' : Ψ0 * Φ0 = 1) (i1 : Φ1 * Ψ1 = 1) (i1' : Ψ1 * Φ1 = 1)
    (i2 : Φ2 * Ψ2 = 1) (i2' : Ψ2 * Φ2 = 1) (i3 : Φ3 * Ψ3 = 1) (i3' : Ψ3 * Φ3 = 1)
    (c0 : Φ1 * scalarMatLim (ulimA U hU)
      (fun i => ((S.d0 i).map (augS b i) : Matrix (IxA S) (Fin S.m0) _)) * Ψ0 =
        scalarMatLim (ulimA U hU) D0)
    (c1 : Φ2 * scalarMatLim (ulimA U hU)
      (fun i => ((S.d1 i).map (augS b i) : Matrix (IxB S) (IxA S) _)) * Ψ1 =
        scalarMatLim (ulimA U hU) D1)
    (c2 : Φ3 * scalarMatLim (ulimA U hU)
      (fun i => ((S.d2 i).map (augS b i) : Matrix (Fin S.m2) (IxB S) _)) * Ψ2 =
        scalarMatLim (ulimA U hU) D2) :
    ∃ P : FullBases Lam S.m0 S.m1 S.m2 (Fin 2 × N0),
      SupportShape (conjLimR S (liftBases (b := b) P) U hU) (Equiv.refl _) L ∧
      (conjFull (augLim S U hU) P).c0 = (scalarMatLim (ulimA U hU) D0).toRows₁ ∧
      (conjFull (augLim S U hU) P).P = (scalarMatLim (ulimA U hU) D1).toBlocks₁₁ ∧
      (conjFull (augLim S U hU) P).U = (scalarMatLim (ulimA U hU) D2).toCols₁ := by
  set E0 := scalarMatLim (ulimA U hU) D0
  set E1 := scalarMatLim (ulimA U hU) D1
  set E2 := scalarMatLim (ulimA U hU) D2
  have q1 := placeQ_mul (Fin S.m0 ⊕ Unit ⊕ Fin S.m1) hw
  have q1' := placeQ_mul (Fin S.m0 ⊕ Unit ⊕ Fin S.m1) hw'
  have q2 := placeQ_mul (Fin S.m1 ⊕ Unit ⊕ Fin S.m2) hw
  have q2' := placeQ_mul (Fin S.m1 ⊕ Unit ⊕ Fin S.m2) hw'
  have hB₀ : E1.toBlocks₂₂ =
      Matrix.blockDiagonal fun v => scalarMatLim (ulimA U hU) fun i => blk i v := by
    rw [← slim_blockDiagonal hU]
    exact slim_congr hU (hG.mono fun i hi => hB i hi)
  have hT₀ : E1.toBlocks₂₁ = 0 :=
    (slim_congr hU (U := U) (B := fun _ => (0 : Matrix (Fin 2 × N0) (Fin S.m0 ⊕ Unit ⊕ Fin S.m1) _))
      (hG.mono hT)).trans (slim_zero hU)
  have hY₀ : E0.toRows₂ = 0 :=
    (slim_congr hU (U := U) (B := fun _ => (0 : Matrix (Fin 2 × N0) (Fin S.m0) _))
      (hG.mono hY)).trans (slim_zero hU)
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
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Ψ0, c0, Matrix.mul_one]
  have k1 : (placeQ _ w * Φ2) * scalarMatLim (ulimA U hU)
      (fun i => ((S.d1 i).map (augS b i) : Matrix (IxB S) (IxA S) _)) * (Ψ1 * placeQ _ w') =
      placeQ (Fin S.m1 ⊕ Unit ⊕ Fin S.m2) w * E1 * placeQ (Fin S.m0 ⊕ Unit ⊕ Fin S.m1) w' := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Ψ1 * _),
      ← Matrix.mul_assoc _ Ψ1, c1, ← Matrix.mul_assoc]
  have k2 : Φ3 * scalarMatLim (ulimA U hU)
      (fun i => ((S.d2 i).map (augS b i) : Matrix (Fin S.m2) (IxB S) _)) * (Ψ2 * placeQ _ w') =
      E2 * placeQ (Fin S.m1 ⊕ Unit ⊕ Fin S.m2) w' := by
    rw [← Matrix.mul_assoc, c2]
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

variable {Y0 Y1 Y2 Y3 K K' : Type} [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3]
  [Fintype K] [Fintype K'] [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3]
  [DecidableEq K] [DecidableEq K']

/-- **The shape and Smith fields from two-slot padded stage data.** PROVED. -/
theorem exists_shape_smith2 (hIso : PaddedHEIso2) {L : FrobeniusBlocks N0}
    {G : Set ℕ} (hG : ∀ᶠ i in (U : Filter ℕ), i ∈ G)
    (e0 : Fin S.m0 ≃ Y0) (e1 : IxA S ≃ Y1 ⊕ K) (e2 : IxB S ≃ (Y2 ⊕ K) ⊕ K')
    (e3 : Fin S.m2 ≃ Y3 ⊕ K')
    (a0 : ∀ i, Matrix Y1 Y0 (StageA i)) (a1 : ∀ i, Matrix Y2 Y1 (StageA i))
    (a2 : ∀ i, Matrix Y3 Y2 (StageA i))
    (hsrc0 : ∀ i, i ∈ G → ((S.d0 i).map (augS b i) : Matrix (IxA S) (Fin S.m0) _) =
      (padE0 (K := K) (a0 i)).submatrix e1 e0)
    (hsrc1 : ∀ i, i ∈ G → ((S.d1 i).map (augS b i) : Matrix (IxB S) (IxA S) _) =
      (padE1 (K := K) (K' := K') (a1 i)).submatrix e2 e1)
    (hsrc2 : ∀ i, i ∈ G → ((S.d2 i).map (augS b i) : Matrix (Fin S.m2) (IxB S) _) =
      (padE2 (K := K) (K' := K') (a2 i)).submatrix e3 e2)
    (ha10 : ∀ i, i ∈ G → a1 i * a0 i = 0) (ha21 : ∀ i, i ∈ G → a2 i * a1 i = 0)
    (hmin0 : ∀ i, i ∈ G → ∀ r c, a0 i r c ∈ Ideal.map (stageMap i) (maximalIdeal Lambda))
    (hmin1 : ∀ i, i ∈ G → ∀ r c, a1 i r c ∈ Ideal.map (stageMap i) (maximalIdeal Lambda))
    (hmin2 : ∀ i, i ∈ G → ∀ r c, a2 i r c ∈ Ideal.map (stageMap i) (maximalIdeal Lambda))
    (D0 : ∀ i, Matrix (IxA S) (Fin S.m0) (StageA i)) (D1 : ∀ i, Matrix (IxB S) (IxA S) (StageA i))
    (D2 : ∀ i, Matrix (Fin S.m2) (IxB S) (StageA i))
    (hD10 : ∀ i, i ∈ G → D1 i * D0 i = 0) (hD21 : ∀ i, i ∈ G → D2 i * D1 i = 0)
    (H : ∀ i, i ∈ G → Nonempty (HEqI ((padE0 (K := K) (a0 i)).submatrix e1 e0)
      ((padE1 (K := K) (K' := K') (a1 i)).submatrix e2 e1)
      ((padE2 (K := K) (K' := K') (a2 i)).submatrix e3 e2) (D0 i) (D1 i) (D2 i)))
    (blk : ∀ i, N0 → Matrix (Fin 2) (Fin 2) (StageA i))
    (hB : ∀ i, i ∈ G → (D1 i).toBlocks₂₂ = Matrix.blockDiagonal (blk i))
    (hT : ∀ i, i ∈ G → (D1 i).toBlocks₂₁ = 0) (hY : ∀ i, i ∈ G → (D0 i).toRows₂ = 0)
    (w w' : N0 → Matrix (Fin 2) (Fin 2) Lam) (hw : ∀ v, w' v * w v = 1) (hw' : ∀ v, w v * w' v = 1)
    (hwA : ∀ v, w v * scalarMatLim (ulimA U hU) (fun i => blk i v) * w' v = L.A v)
    (hR : St0RankPattern U hU D0 D1 D2) :
    ∃ (P : FullBases Lam S.m0 S.m1 S.m2 (Fin 2 × N0))
      (shape : SupportShape (conjLimR S (liftBases (b := b) P) U hU) (Equiv.refl _) L),
      Nonempty (ClrSmithData (familyLimit (rebaseSourceR S (liftBases (b := b) P)).models U hU)
        (supportBlocks_rebaseR (liftBases (b := b) P) shape).hY0
        (supportBlocks_rebaseR (liftBases (b := b) P) shape).hT0) := by
  have sq : ∀ {m n p : Type} [Fintype n] (A : ∀ i, Matrix n m (StageA i))
      (B : ∀ i, Matrix p n (StageA i)), (∀ i, i ∈ G → B i * A i = 0) →
      scalarMatLim (ulimA U hU) B * scalarMatLim (ulimA U hU) A = 0 := fun A B h => by
    rw [← scalarMatLim_mul, ← slim_zero hU]
    exact slim_congr hU (hG.mono h)
  have HL := (heqI_slim hU (fun i hi => (H i hi).some) hG).cast (slim_padE0 hU a0 e1 e0)
    (slim_padE1 hU a1 e2 e1) (slim_padE2 hU a2 e3 e2) rfl rfl rfl
  obtain ⟨Φ0, Ψ0, Φ1, Ψ1, Φ2, Ψ2, Φ3, Ψ3, i0, i0', i1, i1', i2, i2', i3, i3', c0, c1, c2⟩ :=
    hIso Lam Y0 Y1 Y2 Y3 K K' (Fin S.m0) (IxA S) (IxB S) (Fin S.m2) _ _ _ (sq a0 a1 ha10)
      (sq a1 a2 ha21) (slim_mem_maximalIdeal hU (hG.mono hmin0))
      (slim_mem_maximalIdeal hU (hG.mono hmin1)) (slim_mem_maximalIdeal hU (hG.mono hmin2))
      e0 e1 e2 e3 _ _ _ (sq D0 D1 hD10) (sq D1 D2 hD21) HL
  obtain ⟨P, hsh, h0, h1, h2⟩ := exists_shape_of_limConj hU hG D0 D1 D2 blk hB hT hY w w' hw hw'
    hwA Φ0 Ψ0 Φ1 Ψ1 Φ2 Ψ2 Φ3 Ψ3 i0 i0' i1 i1' i2 i2' i3 i3'
    (by rw [(slim_congr hU (hG.mono hsrc0)).trans (slim_padE0 hU a0 e1 e0)]; exact c0)
    (by rw [(slim_congr hU (hG.mono hsrc1)).trans (slim_padE1 hU a1 e2 e1)]; exact c1)
    (by rw [(slim_congr hU (hG.mono hsrc2)).trans (slim_padE2 hU a2 e3 e2)]; exact c2)
  exact ⟨P, hsh, nonempty_clrSmithData _ _ _ (rankPattern_of_st0 P h0 h1 h2 hR _ _)⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
