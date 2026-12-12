import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.RebaseR

/-!
# (R3 · step 3, item 5a) Block-diagonal group-ring bases and the support form

Manuscript `diophantine_zq.tex`, Lemma 9.7 (tex 5394–5424): the graded isomorphism of the
augmented model is lifted to the group ring and the family differential is conjugated by it. Here
the lifted bases are the identity on the old summands and block diagonal by new place on the new
summands `Fin 2 × N₀` in degrees one and two. For a homotopy family source whose stage models
have `T = Y = 0` and a block-diagonal disk block, the conjugated limit has the exact augmented
support form `SupportShape` as soon as each conjugated limit block augments to the local block
`A_v`.

* `blockBases` (definition): the bases, from per-place matrices `g v`, `g' v` with
  `g v * g' v = 1 = g' v * g v`;
* **`supportShape_of_blockConj`** (PROVED): the support form of the conjugated limit.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open Matrix Filter
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Manuscript.RC.Limits (StageA)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf (FrobeniusBlocks)
open ZInQ.Contrib.OneProof.MsFamilySelmer (StageModels)
open ZInQ.Contrib.OneProof.Ms7E3 (HomotopyFamilySource familyLimit)
open ZInQ.Contrib.OneProof.Ms7Mx.E3 (FullBases conjFull conjLimR SupportShape)

namespace I5

variable {R : Type} [CommRing R] {N0 : Type} [Fintype N0] [DecidableEq N0]

/-- The identity on the old summands `D`, block diagonal `g` on the new summands. -/
def blkMat (D : Type) [Fintype D] [DecidableEq D] (g : N0 → Matrix (Fin 2) (Fin 2) R) :
    Matrix (D ⊕ (Fin 2 × N0)) (D ⊕ (Fin 2 × N0)) R :=
  fromBlocks 1 0 0 (blockDiagonal g)

variable {D : Type} [Fintype D] [DecidableEq D]

theorem blkMat_mul (g g' : N0 → Matrix (Fin 2) (Fin 2) R) :
    blkMat D g * blkMat D g' = blkMat D (fun v => g v * g' v) := by
  simp only [blkMat, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, blockDiagonal_mul]

theorem blkMat_inv (g g' : N0 → Matrix (Fin 2) (Fin 2) R) (h : ∀ v, g v * g' v = 1) :
    blkMat D g * blkMat D g' = 1 := by
  rw [blkMat_mul]
  have e : (fun v => g v * g' v) = (1 : N0 → Matrix (Fin 2) (Fin 2) R) := funext h
  rw [e, blkMat, blockDiagonal_one, fromBlocks_one]

theorem blkMat_conj {D' : Type} [Fintype D'] [DecidableEq D'] (g g' : N0 → Matrix (Fin 2) (Fin 2) R)
    (P : Matrix D' D R) (Q : Matrix D' (Fin 2 × N0) R) (T : Matrix (Fin 2 × N0) D R)
    (B : Matrix (Fin 2 × N0) (Fin 2 × N0) R) :
    blkMat D' g * fromBlocks P Q T B * blkMat D g' =
      fromBlocks P (Q * blockDiagonal g') (blockDiagonal g * T)
        (blockDiagonal g * B * blockDiagonal g') := by
  simp only [blkMat, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]

theorem blkMat_rows {m : Type} [Fintype m] [DecidableEq m] (g : N0 → Matrix (Fin 2) (Fin 2) R) (c : Matrix D m R)
    (Y : Matrix (Fin 2 × N0) m R) :
    (blkMat D g * fromRows c Y * (1 : Matrix m m R)).toRows₂ = blockDiagonal g * Y := by
  rw [Matrix.mul_one]
  ext i j
  simp [Matrix.toRows₂, blkMat, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
    Matrix.fromRows_apply_inr]

end I5

section BlockBases

variable {b : ℕ} {N0 : Type} [Fintype N0] [DecidableEq N0]

/-- **The block-diagonal group-ring bases** (tex 5394–5424): the identity in degrees zero and
three and on the old summands, `g v` / `g' v` on the two Tate coordinates of the new place `v` in
degrees one and two. Kind: definition. -/
def blockBases (m0 m1 m2 : ℕ) (g g' : N0 → Matrix (Fin 2) (Fin 2) (MonoidAlgebra Lam (SignGroup b)))
    (h1 : ∀ v, g v * g' v = 1) (h2 : ∀ v, g' v * g v = 1) :
    FullBases (MonoidAlgebra Lam (SignGroup b)) m0 m1 m2 (Fin 2 × N0) where
  G0 := 1
  H0 := 1
  G1 := I5.blkMat _ g
  H1 := I5.blkMat _ g'
  G2 := I5.blkMat _ g
  H2 := I5.blkMat _ g'
  G3 := 1
  H3 := 1
  e0 := Matrix.one_mul 1
  e0' := Matrix.one_mul 1
  e1 := I5.blkMat_inv g g' h1
  e1' := I5.blkMat_inv g' g h2
  e2 := I5.blkMat_inv g g' h1
  e2' := I5.blkMat_inv g' g h2
  e3 := Matrix.one_mul 1
  e3' := Matrix.one_mul 1

end BlockBases

section Shape

open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA ulim_eq_ulimA stageMap_liftA liftA
  coeff_ulimGA ext_coeff)

variable {b : ℕ} {N0 : Type} [Fintype N0] [DecidableEq N0]

namespace I5

theorem ulimA_congr {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) {a a' : ∀ i, StageA i}
    (h : ∀ᶠ i in (U : Filter ℕ), a i = a' i) : ulimA U hU a = ulimA U hU a' :=
  ulim_eq_ulimA hU (x := fun i => liftA i (a i)) (h.mono fun i hi => by rw [stageMap_liftA, hi])

theorem ulimGA_congr {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {a a' : ∀ i, MonoidAlgebra (StageA i) (SignGroup b)}
    (h : ∀ᶠ i in (U : Filter ℕ), a i = a' i) : ulimGA U hU a = ulimGA U hU a' :=
  ext_coeff fun g => by
    rw [coeff_ulimGA, coeff_ulimGA]
    exact ulimA_congr hU (h.mono fun i hi => by rw [hi])

variable (S : HomotopyFamilySource b (Fin 2 × N0)) (U : Ultrafilter ℕ)
  (hU : (U : Filter ℕ) ≤ cofinite)

theorem pack_zero {m n : Type} :
    StageModels.pack (R := fun i => MonoidAlgebra (StageA i) (SignGroup b))
      (fun _ => (0 : Matrix m n _)) = 0 :=
  Matrix.ext fun _ _ => funext fun _ => rfl

theorem lim_T (hT : ∀ s, S.models.T s = 0) : (familyLimit S.models U hU).T = 0 := by
  change (StageModels.pack S.models.T).map (ulimGA U hU) = 0
  rw [show S.models.T = fun _ => 0 from funext hT, pack_zero,
    Matrix.map_zero _ (map_zero (ulimGA U hU))]

theorem lim_Y (hY : ∀ s, S.models.Y s = 0) : (familyLimit S.models U hU).Y = 0 := by
  change (StageModels.pack S.models.Y).map (ulimGA U hU) = 0
  rw [show S.models.Y = fun _ => 0 from funext hY, pack_zero,
    Matrix.map_zero _ (map_zero (ulimGA U hU))]

theorem lim_B (blk : ∀ s, N0 → Matrix (Fin 2) (Fin 2) (MonoidAlgebra (StageA s) (SignGroup b)))
    (hB : ∀ s ∈ S.G, S.models.B s = Matrix.blockDiagonal (blk s))
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ S.G) :
    (familyLimit S.models U hU).B =
      blockDiagonal fun v => (StageModels.pack fun s => blk s v).map (ulimGA U hU) := by
  change (StageModels.pack S.models.B).map (ulimGA U hU) = _
  refine Matrix.ext fun ⟨i, v⟩ ⟨j, v'⟩ => ?_
  show ulimGA U hU (StageModels.pack S.models.B (i, v) (j, v')) = _
  rw [blockDiagonal_apply]
  have key : ulimGA U hU (StageModels.pack S.models.B (i, v) (j, v')) =
      ulimGA U hU (fun s => if v = v' then blk s v i j else 0) :=
    ulimGA_congr hU (hG.mono fun s hs => by
      change S.models.B s (i, v) (j, v') = _
      rw [hB s hs, blockDiagonal_apply])
  rw [key]
  by_cases hv : v = v'
  · subst hv
    simp only [ite_true]
    rfl
  · simp only [hv, ite_false]
    exact map_zero (ulimGA U hU)

end I5

/-- **The support form of the block-conjugated limit** (Lemma 9.7, tex 5394–5424): for a homotopy
family source with `T = Y = 0` at every stage and a block-diagonal disk block at the retained
stages, the conjugate of its limit by `blockBases g g'` has the exact augmented support form, as
soon as the conjugated limit block at every new place augments to the local block `A_v`.
Kind: PROVED. -/
theorem supportShape_of_blockConj (S : HomotopyFamilySource b (Fin 2 × N0)) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite)
    (blk : ∀ s, N0 → Matrix (Fin 2) (Fin 2) (MonoidAlgebra (StageA s) (SignGroup b)))
    (hB : ∀ s ∈ S.G, S.models.B s = Matrix.blockDiagonal (blk s))
    (hT : ∀ s, S.models.T s = 0) (hY : ∀ s, S.models.Y s = 0)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ S.G) (L : FrobeniusBlocks N0)
    (g g' : N0 → Matrix (Fin 2) (Fin 2) (MonoidAlgebra Lam (SignGroup b)))
    (h1 : ∀ v, g v * g' v = 1) (h2 : ∀ v, g' v * g v = 1)
    (hA : ∀ v, (g v * (StageModels.pack fun s => blk s v).map (ulimGA U hU) * g' v).map
      ZInQ.Manuscript.RC.Determinant.aug = L.A v) :
    SupportShape (conjLimR S (blockBases S.m0 S.m1 S.m2 g g' h1 h2) U hU) (Equiv.refl _) L := by
  set X := familyLimit S.models U hU with hX
  have eB : (conjLimR S (blockBases S.m0 S.m1 S.m2 g g' h1 h2) U hU).B =
      blockDiagonal g * blockDiagonal (fun v => (StageModels.pack fun s => blk s v).map
        (ulimGA U hU)) * blockDiagonal g' :=
    (congrArg Matrix.toBlocks₂₂ (I5.blkMat_conj g g' X.P X.Q X.T X.B)).trans
      ((toBlocks_fromBlocks₂₂ _ _ _ _).trans
        (congrArg (fun M : Matrix (Fin 2 × N0) (Fin 2 × N0) (MonoidAlgebra Lam (SignGroup b)) =>
          blockDiagonal g * M * blockDiagonal g') (I5.lim_B S U hU blk hB hG)))
  have eT : (conjLimR S (blockBases S.m0 S.m1 S.m2 g g' h1 h2) U hU).T = 0 :=
    (congrArg Matrix.toBlocks₂₁ (I5.blkMat_conj g g' X.P X.Q X.T X.B)).trans
      ((toBlocks_fromBlocks₂₁ _ _ _ _).trans
        ((congrArg (fun M : Matrix (Fin 2 × N0) (Fin S.m0 ⊕ Unit ⊕ Fin S.m1)
          (MonoidAlgebra Lam (SignGroup b)) => blockDiagonal g * M) (I5.lim_T S U hU hT)).trans
          (Matrix.mul_zero _)))
  have eY : (conjLimR S (blockBases S.m0 S.m1 S.m2 g g' h1 h2) U hU).Y = 0 :=
    (I5.blkMat_rows g X.c0 X.Y).trans
      ((congrArg (fun M : Matrix (Fin 2 × N0) (Fin S.m0) (MonoidAlgebra Lam (SignGroup b)) =>
        blockDiagonal g * M) (I5.lim_Y S U hU hY)).trans (Matrix.mul_zero _))
  refine ⟨?_, ?_, ?_⟩
  · have hBD : ((blockDiagonal g * blockDiagonal (fun v => (StageModels.pack fun s => blk s v).map
        (ulimGA U hU)) * blockDiagonal g').map ZInQ.Manuscript.RC.Determinant.aug) =
        blockDiagonal L.A := by
      rw [← blockDiagonal_mul, ← blockDiagonal_mul, blockDiagonal_map _ _ (map_zero _)]
      exact congrArg blockDiagonal (funext hA)
    rw [eB]
    exact hBD
  · rw [eT, Matrix.map_zero _ (map_zero _)]
  · rw [eY, Matrix.map_zero _ (map_zero _)]

end Shape

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
