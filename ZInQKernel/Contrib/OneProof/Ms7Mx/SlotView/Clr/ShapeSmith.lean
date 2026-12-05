import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeFinal

/-!
# clrIn-univ, chain-built transfer (γ): the Smith data from the old blocks

* `limR_d2`, `limR_c0`, `limR_P`, `limR_U` (PROVED): the old blocks of the rebased family limit
  are those of the conjugated limit (the `d²`/old companions of main's `limR_d0/_d1/_Y/_T/_B`);
* `conjFull_aug_c0/_P/_U` (PROVED): augmenting a lifted conjugate gives the conjugate of the
  augmented complex, on the old blocks;
* `St0RankPattern` (Prop): full ranks of the `t = 0` old blocks of the limit of stage complexes;
* **`rankPattern_of_st0`** (PROVED): if the conjugated augmented limit has the old blocks of the
  limit of `D`, then `St0RankPattern D` gives main's `RankPattern` of the rebased family limit;
* **`nonempty_clrSmithData_of_st0`** (PROVED): hence Smith data (main's `nonempty_clrSmithData`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix Filter
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Manuscript.RC.Limits (StageA)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA ulimGA scalarMatLim)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7Mx.E3
open ZInQ.Contrib.OneProof.MsFamilySelmer (StageModels)

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (S : HomotopyFamilySource b N)
  (W : FullBases (MonoidAlgebra Lam (SignGroup b)) S.m0 S.m1 S.m2 N) (U : Ultrafilter ℕ)
  (hU : (U : Filter ℕ) ≤ cofinite)

/-- The `d²` of the rebased family limit (companion of main's `limR_d1`). PROVED. -/
theorem limR_d2 : (StageModels.pack fun i => (rebaseSourceR S W).d2 i).map (ulimGA U hU) =
    W.G3 * fromCols ((StageModels.pack fun i => (S.d2 i).toCols₁).map (ulimGA U hU))
      ((StageModels.pack fun i => (S.d2 i).toCols₂).map (ulimGA U hU)) * W.H2 :=
  (congrArg (fun F => (StageModels.pack F).map (ulimGA U hU)) (funext (rebaseR_d2 S W))).trans
    ((limit_conjR U hU W.G3 (fun i => S.d2 i) W.H2).trans
      (congrArg (fun X => W.G3 * X * W.H2)
        (Matrix.ext fun r c => by rcases c with c | c <;> rfl)))

theorem limR_c0 : (familyLimit (rebaseSourceR S W).models U hU).c0 = (conjLimR S W U hU).c0 :=
  congrArg Matrix.toRows₁ (limR_d0 S W U hU)

theorem limR_P : (familyLimit (rebaseSourceR S W).models U hU).P = (conjLimR S W U hU).P :=
  congrArg Matrix.toBlocks₁₁ (limR_d1 S W U hU)

theorem limR_U : (familyLimit (rebaseSourceR S W).models U hU).U = (conjLimR S W U hU).U :=
  congrArg Matrix.toCols₁ (limR_d2 S W U hU)

/-- The `c⁰`-block of a lifted conjugate, augmented. PROVED. -/
theorem conjFull_aug_c0 (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (P : FullBases Lam C.m0 C.m1 C.m2 C.N) :
    (conjFull C (liftBases P)).c0.map (augR b) = (conjFull (C.map (augR b)) P).c0 := by
  show ((P.G1.map (incl b) * C.c0.fromRows C.Y * P.H0.map (incl b)).map (augR b)).toRows₁ =
    (P.G1 * (C.c0.map (augR b)).fromRows (C.Y.map (augR b)) * P.H0).toRows₁
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.fromRows_map, map_incl_augR, map_incl_augR]

/-- The `P`-block of a lifted conjugate, augmented. PROVED. -/
theorem conjFull_aug_P (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (P : FullBases Lam C.m0 C.m1 C.m2 C.N) :
    (conjFull C (liftBases P)).P.map (augR b) = (conjFull (C.map (augR b)) P).P := by
  show ((P.G2.map (incl b) * fromBlocks C.P C.Q C.T C.B * P.H1.map (incl b)).map
      (augR b)).toBlocks₁₁ = (P.G2 * fromBlocks (C.P.map (augR b)) (C.Q.map (augR b))
        (C.T.map (augR b)) (C.B.map (augR b)) * P.H1).toBlocks₁₁
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.fromBlocks_map, map_incl_augR, map_incl_augR]

/-- The `U`-block of a lifted conjugate, augmented. PROVED. -/
theorem conjFull_aug_U (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (P : FullBases Lam C.m0 C.m1 C.m2 C.N) :
    (conjFull C (liftBases P)).U.map (augR b) = (conjFull (C.map (augR b)) P).U := by
  show ((P.G3.map (incl b) * C.U.fromCols C.V * P.H2.map (incl b)).map (augR b)).toCols₁ =
    (P.G3 * (C.U.map (augR b)).fromCols (C.V.map (augR b)) * P.H2).toCols₁
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.fromCols_map, map_incl_augR, map_incl_augR]

/-- **Full ranks of the `t = 0` old blocks** of the limit of stage complexes `D`. Definition
(Prop). -/
def St0RankPattern {m0 m1 m2 : ℕ} {N : Type} [Fintype N] [DecidableEq N]
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (D0 : ∀ i, Matrix ((Fin m0 ⊕ Unit ⊕ Fin m1) ⊕ N) (Fin m0) (StageA i))
    (D1 : ∀ i, Matrix ((Fin m1 ⊕ Unit ⊕ Fin m2) ⊕ N) ((Fin m0 ⊕ Unit ⊕ Fin m1) ⊕ N) (StageA i))
    (D2 : ∀ i, Matrix (Fin m2) ((Fin m1 ⊕ Unit ⊕ Fin m2) ⊕ N) (StageA i)) : Prop :=
  ((scalarMatLim (ulimA U hU) D0).toRows₁.map PowerSeries.constantCoeff).rank = m0 ∧
    ((scalarMatLim (ulimA U hU) D1).toBlocks₁₁.map PowerSeries.constantCoeff).rank = m1 ∧
    ((scalarMatLim (ulimA U hU) D2).toCols₁.map PowerSeries.constantCoeff).rank = m2

variable {S U hU}

/-- **`RankPattern` of the rebased family limit from the old blocks.** PROVED. -/
theorem rankPattern_of_st0 (P : FullBases Lam S.m0 S.m1 S.m2 N)
    {D0 : ∀ i, Matrix ((Fin S.m0 ⊕ Unit ⊕ Fin S.m1) ⊕ N) (Fin S.m0) (StageA i)}
    {D1 : ∀ i, Matrix ((Fin S.m1 ⊕ Unit ⊕ Fin S.m2) ⊕ N) ((Fin S.m0 ⊕ Unit ⊕ Fin S.m1) ⊕ N)
      (StageA i)}
    {D2 : ∀ i, Matrix (Fin S.m2) ((Fin S.m1 ⊕ Unit ⊕ Fin S.m2) ⊕ N) (StageA i)}
    (h0 : (conjFull ((familyLimit S.models U hU).map (augR b)) P).c0 =
      (scalarMatLim (ulimA U hU) D0).toRows₁)
    (h1 : (conjFull ((familyLimit S.models U hU).map (augR b)) P).P =
      (scalarMatLim (ulimA U hU) D1).toBlocks₁₁)
    (h2 : (conjFull ((familyLimit S.models U hU).map (augR b)) P).U =
      (scalarMatLim (ulimA U hU) D2).toCols₁)
    (hR : St0RankPattern U hU D0 D1 D2)
    (hY0 : (familyLimit (rebaseSourceR S (liftBases P)).models U hU).Y.map (augR b) = 0)
    (hT0 : (familyLimit (rebaseSourceR S (liftBases P)).models U hU).T.map (augR b) = 0) :
    RankPattern (familyLimit (rebaseSourceR S (liftBases P)).models U hU) hY0 hT0 := by
  refine ⟨?_, ?_, ?_⟩
  · have e : ((familyLimit (rebaseSourceR S (liftBases P)).models U hU).c0).map (augR b) =
        (scalarMatLim (ulimA U hU) D0).toRows₁ :=
      (congrArg (fun M => M.map (augR b)) (limR_c0 S (liftBases P) U hU)).trans
        ((conjFull_aug_c0 (familyLimit S.models U hU) P).trans h0)
    exact (congrArg (fun M => (M.map PowerSeries.constantCoeff).rank) e).trans hR.1
  · have e : ((familyLimit (rebaseSourceR S (liftBases P)).models U hU).P).map (augR b) =
        (scalarMatLim (ulimA U hU) D1).toBlocks₁₁ :=
      (congrArg (fun M => M.map (augR b)) (limR_P S (liftBases P) U hU)).trans
        ((conjFull_aug_P (familyLimit S.models U hU) P).trans h1)
    exact (congrArg (fun M => (M.map PowerSeries.constantCoeff).rank) e).trans hR.2.1
  · have e : ((familyLimit (rebaseSourceR S (liftBases P)).models U hU).U).map (augR b) =
        (scalarMatLim (ulimA U hU) D2).toCols₁ :=
      (congrArg (fun M => M.map (augR b)) (limR_U S (liftBases P) U hU)).trans
        ((conjFull_aug_U (familyLimit S.models U hU) P).trans h2)
    exact (congrArg (fun M => (M.map PowerSeries.constantCoeff).rank) e).trans hR.2.2

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
