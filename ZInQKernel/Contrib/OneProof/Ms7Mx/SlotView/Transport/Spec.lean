import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Gen

/-!
# The transport (T), generic part: the specialized source after a re-basing

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5394–5425, 5509–5530).

A group-ring re-basing `rebaseSourceR S W` keeps the complexes, cycles and functionals of `S` and
changes the finite bases. This file computes the effect on the stage class and functional
coordinates.

* `rebaseR_cycle`, `rebaseR_row` (PROVED): the stage class becomes `G₁ z`, the stage functional
  `λ H₂`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open Matrix Filter
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7Mx.E3
open ZInQ.Contrib.OneProof.Ms2Retained (famToStageA Ix1 Ix2)

section Stage

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (S : HomotopyFamilySource b N)
  (W : FullBases (MonoidAlgebra Lam (SignGroup b)) S.m0 S.m1 S.m2 N)

/-- **The stage class after a group-ring re-basing** is `G₁ z`. PROVED. -/
theorem rebaseR_cycle (i : ℕ) :
    (rebaseSourceR S W).cycle i = W.G1.map (ρA i b) *ᵥ S.cycle i := by
  by_cases h : i ∈ S.G
  · have e1 : (rebaseSourceR S W).cycle i =
        famToStageA i b ∘ homotopyZ ((rebaseSourceR S W).RM i h) ((rebaseSourceR S W).z i) :=
      dite_eq_left_of_eq_true (eq_true h)
    have e2 : S.cycle i = famToStageA i b ∘ homotopyZ (S.RM i h) (S.z i) :=
      dite_eq_left_of_eq_true (eq_true h)
    have key : homotopyZ ((rebaseSourceR S W).RM i h) ((rebaseSourceR S W).z i) =
        W.G1.map (ρF i b) *ᵥ homotopyZ (S.RM i h) (S.z i) := by
      change (rebaseFourR (S.RM i h).b W).e1 ((S.RM i h).R.p.f 1 1 rfl (S.z i)) = _
      unfold rebaseFourR
      rfl
    have fin : ∀ j : Ix1 S.m0 S.m1 N,
        famToStageA i b ((W.G1.map (ρF i b) *ᵥ homotopyZ (S.RM i h) (S.z i)) j) =
          (W.G1.map (ρA i b) *ᵥ (famToStageA i b ∘ homotopyZ (S.RM i h) (S.z i))) j := by
      intro j
      rw [RingHom.map_mulVec, map_famToStageA_ρF]
    rw [e1, e2, key]
    exact funext fin
  · have e1 : (rebaseSourceR S W).cycle i = 0 := dite_eq_right_of_eq_false (eq_false h)
    have e2 : S.cycle i = 0 := dite_eq_right_of_eq_false (eq_false h)
    rw [e1, e2, Matrix.mulVec_zero]
    rfl

/-- **The stage functional after a group-ring re-basing** is `λ H₂`. PROVED. -/
theorem rebaseR_row (i : ℕ) :
    (rebaseSourceR S W).row i = S.row i ᵥ* W.H2.map (ρA i b) := by
  by_cases h : i ∈ S.G
  · have e1 : (rebaseSourceR S W).row i =
        famToStageA i b ∘ homotopyRow ((rebaseSourceR S W).RM i h) ((rebaseSourceR S W).lam i) :=
      dite_eq_left_of_eq_true (eq_true h)
    have e2 : S.row i = famToStageA i b ∘ homotopyRow (S.RM i h) (S.lam i) :=
      dite_eq_left_of_eq_true (eq_true h)
    let L := S.lam i ∘ₗ ((S.RM i h).R.i.f 2 2 rfl) ∘ₗ (S.RM i h).b.e2.symm.toLinearMap
    have hrow : ∀ k : Ix2 S.m1 S.m2 N,
        homotopyRow (S.RM i h) (S.lam i) k = L (fun j => if k = j then 1 else 0) := by
      intro k
      change L (Pi.single k 1) = _
      congr 1
      funext j
      by_cases hkj : k = j
      · subst hkj
        simp
      · simp [hkj, Ne.symm hkj]
    have key : ∀ j : Ix2 S.m1 S.m2 N,
        homotopyRow ((rebaseSourceR S W).RM i h) ((rebaseSourceR S W).lam i) j =
          (homotopyRow (S.RM i h) (S.lam i) ᵥ* W.H2.map (ρF i b)) j := by
      intro j
      change S.lam i ((S.RM i h).R.i.f 2 2 rfl
          ((rebaseFourR (S.RM i h).b W).e2.symm (Pi.single j 1))) = _
      unfold rebaseFourR
      change L (Matrix.toLin' (W.H2.map (ρF i b)) (Pi.single j 1)) = _
      rw [Matrix.toLin'_apply, LinearMap.pi_apply_eq_sum_univ L]
      simp only [vecMul, dotProduct, hrow, Matrix.mulVec_single_one, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => by
        simp only [Matrix.col_apply]
        ring
    have fin : ∀ j : Ix2 S.m1 S.m2 N,
        famToStageA i b ((homotopyRow (S.RM i h) (S.lam i) ᵥ* W.H2.map (ρF i b)) j) =
          ((famToStageA i b ∘ homotopyRow (S.RM i h) (S.lam i)) ᵥ* W.H2.map (ρA i b)) j := by
      intro j
      rw [RingHom.map_vecMul, map_famToStageA_ρF]
    rw [e1, e2]
    funext j
    exact (congrArg (famToStageA i b) (key j)).trans (fin j)
  · have e1 : (rebaseSourceR S W).row i = 0 := dite_eq_right_of_eq_false (eq_false h)
    have e2 : S.row i = 0 := dite_eq_right_of_eq_false (eq_false h)
    rw [e1, e2, Matrix.zero_vecMul]
    rfl

end Stage

section AugConj

open ZInQ.Contrib.CloudB3RC53.Torsion

variable {K : Type*} [CommRing K] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

/-- A matrix between two blocks of one degree has degree zero. PROVED. -/
theorem hasDeg_const {m n : Type*} (X : Matrix m n K) (c : ℤ) :
    HasDeg X (fun _ => c) (fun _ => c) 0 := fun _ _ _ => (add_zero c).symm

/-- **The augmented based complex of a conjugated four-term complex** is the re-basing of the
original by the block-diagonal bases (identity on the two augmentation slots). PROVED. -/
theorem aug_toBased_conj (C C' : FourCx K ι0 ι1 ι2 ι3) (z z' : ι1 → K) (lam lam' : ι2 → K)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) (hz' : C'.d1 *ᵥ z' = 0)
    (hlam' : lam' ᵥ* C'.d1 = 0)
    (G0 H0 : Matrix ι0 ι0 K) (G1 H1 : Matrix ι1 ι1 K) (G2 H2 : Matrix ι2 ι2 K)
    (G3 H3 : Matrix ι3 ι3 K)
    (h0 : C'.d0 = G1 * C.d0 * H0) (h1 : C'.d1 = G2 * C.d1 * H1) (h2 : C'.d2 = G3 * C.d2 * H2)
    (hzz : z' = G1 *ᵥ z) (hll : lam' = lam ᵥ* H2)
    (P : GradedBasisChange (C.aug z lam hz hlam).toBased)
    (hPo : P.Po = fromBlocks G1 0 0 (fromBlocks G3 0 0 1))
    (hQe : P.Qe = fromBlocks (fromBlocks H0 0 0 1) 0 0 H2)
    (hPe : P.Pe = fromBlocks (fromBlocks G0 0 0 1) 0 0 G2)
    (hQo : P.Qo = fromBlocks H1 0 0 (fromBlocks H3 0 0 1)) :
    (C'.aug z' lam' hz' hlam').toBased = (C.aug z lam hz hlam).toBased.rebase P := by
  refine BasedCx.ext' (C := _) (C' := _) rfl rfl ?_ ?_
  · change fromBlocks (fromCols C'.d0 (replicateCol Unit z')) 0 0
        (fromRows C'.d2 (replicateRow Unit lam')) =
      P.Po * fromBlocks (fromCols C.d0 (replicateCol Unit z)) 0 0
        (fromRows C.d2 (replicateRow Unit lam)) * P.Qe
    rw [hPo, hQe, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [h0, hzz]
      ext i (j | j)
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, fromCols_apply_inl, fromBlocks]
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, fromCols_apply_inr, fromBlocks,
          Matrix.mulVec, dotProduct]
    · rw [h2, hll]
      ext (i | i) j
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, fromRows_apply_inl, fromBlocks]
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, fromRows_apply_inr, fromBlocks,
          Matrix.vecMul, dotProduct]
  · change fromBlocks 0 0 C'.d1 0 = P.Pe * fromBlocks 0 0 C.d1 0 * P.Qo
    rw [hPe, hQo, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h1]

end AugConj

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
