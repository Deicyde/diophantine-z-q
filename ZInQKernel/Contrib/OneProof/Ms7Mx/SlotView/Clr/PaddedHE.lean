import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeHE

/-!
# clrIn-univ (γ): padded homotopy-equivalent complexes are conjugate (`PaddedHEIso`)

Manuscript `diophantine_zq.tex`, tex 5357–5359 and 5394–5425 (minimal models are unique up to
isomorphism; the padded source carries its own unit disks). Over a local ring `R`, let `d` be a
minimal four-term complex `a` (entries in `𝔪`) plus `K` unit disks between degrees one and two, and
`D` any four-term complex on the same index types with a homotopy equivalence `f : d ⇄ D : g`.
The bases are explicit:

* in degrees `0` and `3`: `f₀`, `f₃` (invertible by Nakayama, `g f = 1 + h d` with `d ≡ 0`);
* in degree one: `[f₁ ι₁ | j]`, where `ι` is the inclusion of the minimal part and `j` lifts a basis
  of `ker(π₁ g₁ ⊗ k)` (`k` the residue field);
* in degree two: `[f₂ ι₂ | D¹ j]`.

Invertibility is checked over `k`: `π g f ι ≡ 1`, `f ι π g ≡ 1 + (…)·D¹` (the pads are contracted
by `s = diag(0, 1)`), and `D⁰ ≡ 0`.

* `HEqI.reindex` (definition): the transport of a homotopy equivalence along re-indexings;
* `paddedHEIso_core` (PROVED): the statement in the standard coordinates `Y ⊕ K`;
* **`paddedHEIso_proof : PaddedHEIso`** (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix IsLocalRing

/-! ### Transport along re-indexings -/

section Reindex

variable {R : Type} [CommRing R] {X0 X1 X2 X3 X0' X1' X2' X3' : Type} [Fintype X0] [Fintype X1]
  [Fintype X2] [Fintype X3] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [Fintype X0'] [Fintype X1'] [Fintype X2'] [Fintype X3'] [DecidableEq X0'] [DecidableEq X1']
  [DecidableEq X2'] [DecidableEq X3']

/-- Re-indexing `1 + M` along an equivalence. PROVED. -/
theorem sub_one_add {X X' : Type} [DecidableEq X] [DecidableEq X'] (e : X' ≃ X)
    (M : Matrix X X R) : (1 + M).submatrix e e = 1 + M.submatrix e e := by
  change (1 : Matrix X X R).submatrix e e + M.submatrix e e = _
  rw [submatrix_one_equiv]

/-- **A homotopy equivalence transported along re-indexings** `ε_n : X'_n ≃ X_n`.
Definition. -/
def HEqI.reindex {d0 : Matrix X1 X0 R} {d1 : Matrix X2 X1 R} {d2 : Matrix X3 X2 R}
    {E0 : Matrix X1 X0 R} {E1 : Matrix X2 X1 R} {E2 : Matrix X3 X2 R}
    (H : HEqI d0 d1 d2 E0 E1 E2) (ε0 : X0' ≃ X0) (ε1 : X1' ≃ X1) (ε2 : X2' ≃ X2)
    (ε3 : X3' ≃ X3) :
    HEqI (d0.submatrix ε1 ε0) (d1.submatrix ε2 ε1) (d2.submatrix ε3 ε2)
      (E0.submatrix ε1 ε0) (E1.submatrix ε2 ε1) (E2.submatrix ε3 ε2) where
  f0 := H.f0.submatrix ε0 ε0
  f1 := H.f1.submatrix ε1 ε1
  f2 := H.f2.submatrix ε2 ε2
  f3 := H.f3.submatrix ε3 ε3
  g0 := H.g0.submatrix ε0 ε0
  g1 := H.g1.submatrix ε1 ε1
  g2 := H.g2.submatrix ε2 ε2
  g3 := H.g3.submatrix ε3 ε3
  h1 := H.h1.submatrix ε0 ε1
  h2 := H.h2.submatrix ε1 ε2
  h3 := H.h3.submatrix ε2 ε3
  k1 := H.k1.submatrix ε0 ε1
  k2 := H.k2.submatrix ε1 ε2
  k3 := H.k3.submatrix ε2 ε3
  cf0 := by rw [submatrix_mul_equiv, submatrix_mul_equiv, H.cf0]
  cf1 := by rw [submatrix_mul_equiv, submatrix_mul_equiv, H.cf1]
  cf2 := by rw [submatrix_mul_equiv, submatrix_mul_equiv, H.cf2]
  cg0 := by rw [submatrix_mul_equiv, submatrix_mul_equiv, H.cg0]
  cg1 := by rw [submatrix_mul_equiv, submatrix_mul_equiv, H.cg1]
  cg2 := by rw [submatrix_mul_equiv, submatrix_mul_equiv, H.cg2]
  hgf0 := by rw [submatrix_mul_equiv, submatrix_mul_equiv, H.hgf0, sub_one_add]
  hgf1 := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, H.hgf1, sub_one_add]
    rfl
  hgf2 := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, H.hgf2, sub_one_add]
    rfl
  hgf3 := by rw [submatrix_mul_equiv, submatrix_mul_equiv, H.hgf3, sub_one_add]
  hfg0 := by rw [submatrix_mul_equiv, submatrix_mul_equiv, H.hfg0, sub_one_add]
  hfg1 := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, H.hfg1, sub_one_add]
    rfl
  hfg2 := by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, H.hfg2, sub_one_add]
    rfl
  hfg3 := by rw [submatrix_mul_equiv, submatrix_mul_equiv, H.hfg3, sub_one_add]

end Reindex

/-! ### The standard coordinates `Y ⊕ K` -/

section Blocks

variable {R : Type} [CommRing R]

/-- The inclusion of the minimal part. Definition. -/
abbrev inclY (R : Type) [CommRing R] (Y K : Type) [DecidableEq Y] : Matrix (Y ⊕ K) Y R :=
  Matrix.fromRows 1 0

/-- The projection onto the minimal part. Definition. -/
abbrev projY (R : Type) [CommRing R] (Y K : Type) [DecidableEq Y] : Matrix Y (Y ⊕ K) R :=
  Matrix.fromCols 1 0

/-- The contraction of the pads. Definition. -/
abbrev padS (R : Type) [CommRing R] (Y1 Y2 K : Type) [DecidableEq K] :
    Matrix (Y1 ⊕ K) (Y2 ⊕ K) R :=
  Matrix.fromBlocks 0 0 0 1

theorem inclY_mul {Y0 Y1 K : Type} [Fintype Y1] [DecidableEq Y1] (a0 : Matrix Y1 Y0 R) :
    inclY R Y1 K * a0 = padD0 (K := K) a0 := by
  rw [inclY, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]

theorem padD1_mul_inclY {Y1 Y2 K : Type} [Fintype Y1] [Fintype Y2] [Fintype K] [DecidableEq Y1]
    [DecidableEq Y2] [DecidableEq K] (a1 : Matrix Y2 Y1 R) :
    padD1 (K := K) a1 * inclY R Y1 K = inclY R Y2 K * a1 := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem padD2_mul_inclY {Y2 Y3 K : Type} [Fintype Y2] [Fintype K] [DecidableEq Y2]
    (a2 : Matrix Y3 Y2 R) : padD2 (K := K) a2 * inclY R Y2 K = a2 := by
  rw [padD2, inclY, Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]

theorem projY_mul_padD0 {Y0 Y1 K : Type} [Fintype Y1] [Fintype K] [DecidableEq Y1]
    (a0 : Matrix Y1 Y0 R) : projY R Y1 K * padD0 (K := K) a0 = a0 := by
  rw [projY, padD0, Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]

theorem projY_mul_padD1 {Y1 Y2 K : Type} [Fintype Y1] [Fintype Y2] [Fintype K] [DecidableEq Y1]
    [DecidableEq Y2] [DecidableEq K] (a1 : Matrix Y2 Y1 R) :
    projY R Y2 K * padD1 (K := K) a1 = a1 * projY R Y1 K := by
  refine Matrix.ext fun i j => ?_
  rcases j with j | j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem projY_mul_inclY {Y K : Type} [Fintype Y] [Fintype K] [DecidableEq Y] :
    projY R Y K * inclY R Y K = 1 := by
  rw [projY, inclY, Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]

theorem inclY_mul_projY {Y1 Y2 K : Type} [Fintype Y1] [Fintype Y2] [Fintype K] [DecidableEq Y1]
    [DecidableEq Y2] [DecidableEq K] (a1 : Matrix Y2 Y1 R) :
    inclY R Y1 K * projY R Y1 K = 1 - padS R Y1 Y2 K * padD1 (K := K) a1 := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem padD0_mem [IsLocalRing R] {Y0 Y1 K : Type} {a0 : Matrix Y1 Y0 R}
    (h : ∀ i j, a0 i j ∈ maximalIdeal R) : ∀ i j, padD0 (K := K) a0 i j ∈ maximalIdeal R := by
  rintro (i | i) j
  · exact h i j
  · exact Ideal.zero_mem _

theorem padD2_mem [IsLocalRing R] {Y2 Y3 K : Type} {a2 : Matrix Y3 Y2 R}
    (h : ∀ i j, a2 i j ∈ maximalIdeal R) : ∀ i j, padD2 (K := K) a2 i j ∈ maximalIdeal R := by
  rintro i (j | j)
  · exact h i j
  · exact Ideal.zero_mem _

theorem mapR_add [IsLocalRing R] {m n : Type} (M N : Matrix m n R) :
    (M + N).map (residue R) = M.map (residue R) + N.map (residue R) :=
  Matrix.ext fun i j => map_add (residue R) (M i j) (N i j)

theorem mapR_sub [IsLocalRing R] {m n : Type} (M N : Matrix m n R) :
    (M - N).map (residue R) = M.map (residue R) - N.map (residue R) :=
  Matrix.ext fun i j => map_sub (residue R) (M i j) (N i j)

theorem mapR_one [IsLocalRing R] {n : Type} [DecidableEq n] :
    (1 : Matrix n n R).map (residue R) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem map_residue_eq_zero [IsLocalRing R] {m n : Type} {M : Matrix m n R}
    (h : ∀ i j, M i j ∈ maximalIdeal R) : M.map (residue R) = 0 :=
  Matrix.ext fun i j => (residue_eq_zero_iff _).2 (h i j)

theorem map_fromCols [IsLocalRing R] {m n₁ n₂ : Type} (A : Matrix m n₁ R) (B : Matrix m n₂ R) :
    (Matrix.fromCols A B).map (residue R) =
      Matrix.fromCols (A.map (residue R)) (B.map (residue R)) := by
  refine Matrix.ext fun i j => ?_
  rcases j with j | j <;> rfl

/-- A square matrix whose residue matrix has trivial kernel has a unit determinant. PROVED. -/
theorem isUnit_det_of_residue_inj [IsLocalRing R] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (h : ∀ v, M.map (residue R) *ᵥ v = 0 → v = 0) : IsUnit M.det := by
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (h v hMv)

end Blocks

section Core

variable {R : Type} [CommRing R] [IsLocalRing R] {Y0 Y1 Y2 Y3 K : Type}
  [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3] [Fintype K]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq K]

variable (a0 : Matrix Y1 Y0 R) (a1 : Matrix Y2 Y1 R) (a2 : Matrix Y3 Y2 R)
  (hm0 : ∀ i j, a0 i j ∈ maximalIdeal R) (hm1 : ∀ i j, a1 i j ∈ maximalIdeal R)
  (hm2 : ∀ i j, a2 i j ∈ maximalIdeal R)
  (D0 : Matrix (Y1 ⊕ K) Y0 R) (D1 : Matrix (Y2 ⊕ K) (Y1 ⊕ K) R) (D2 : Matrix Y3 (Y2 ⊕ K) R)
  (hD21 : D2 * D1 = 0)
  (H : HEqI (padD0 (K := K) a0) (padD1 (K := K) a1) (padD2 (K := K) a2) D0 D1 D2)

include hm0 hm1 hm2 hD21 H in
/-- **The statement in the standard coordinates.** PROVED. -/
theorem paddedHEIso_core :
    ∃ (Φ0 : Matrix Y0 Y0 R) (Φ1 : Matrix (Y1 ⊕ K) (Y1 ⊕ K) R) (Φ2 : Matrix (Y2 ⊕ K) (Y2 ⊕ K) R)
      (Φ3 : Matrix Y3 Y3 R),
      IsUnit Φ0.det ∧ IsUnit Φ1.det ∧ IsUnit Φ2.det ∧ IsUnit Φ3.det ∧
      Φ1 * padD0 (K := K) a0 = D0 * Φ0 ∧ Φ2 * padD1 (K := K) a1 = D1 * Φ1 ∧
      Φ3 * padD2 (K := K) a2 = D2 * Φ2 := by
  classical
  -- the chain maps through the minimal part
  set F1 := H.f1 * inclY R Y1 K with hF1
  set F2 := H.f2 * inclY R Y2 K with hF2
  set G1 := projY R Y1 K * H.g1 with hG1
  set G2 := projY R Y2 K * H.g2 with hG2
  have hF1a : F1 * a0 = D0 * H.f0 := by rw [hF1, Matrix.mul_assoc, inclY_mul, H.cf0]
  have hDF1 : D1 * F1 = F2 * a1 := by
    rw [hF1, hF2, ← Matrix.mul_assoc, ← H.cf1, Matrix.mul_assoc, padD1_mul_inclY,
      Matrix.mul_assoc]
  have hDF2 : D2 * F2 = H.f3 * a2 := by
    rw [hF2, ← Matrix.mul_assoc, ← H.cf2, Matrix.mul_assoc, padD2_mul_inclY]
  have hG2D : G2 * D1 = a1 * G1 := by
    rw [hG1, hG2, Matrix.mul_assoc, H.cg1, ← Matrix.mul_assoc, projY_mul_padD1,
      Matrix.mul_assoc]
  have hGF1 : G1 * F1 = 1 + (projY R Y1 K * H.h2 * inclY R Y2 K * a1 +
      a0 * (H.h1 * inclY R Y1 K)) := by
    have e : G1 * F1 = projY R Y1 K * (H.g1 * H.f1) * inclY R Y1 K := by
      rw [hG1, hF1]; simp only [Matrix.mul_assoc]
    rw [e, H.hgf1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, projY_mul_inclY,
      Matrix.mul_add, Matrix.add_mul]
    congr 2
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, padD1_mul_inclY]
      simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, projY_mul_padD0, Matrix.mul_assoc]
  have hGF2 : G2 * F2 = 1 + (projY R Y2 K * H.h3 * a2 +
      a1 * (projY R Y1 K * H.h2 * inclY R Y2 K)) := by
    have e : G2 * F2 = projY R Y2 K * (H.g2 * H.f2) * inclY R Y2 K := by
      rw [hG2, hF2]; simp only [Matrix.mul_assoc]
    rw [e, H.hgf2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, projY_mul_inclY,
      Matrix.mul_add, Matrix.add_mul]
    congr 2
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, padD2_mul_inclY]
      exact (Matrix.mul_assoc _ _ _).symm
    · rw [← Matrix.mul_assoc (projY R Y2 K), projY_mul_padD1]
      simp only [Matrix.mul_assoc]
  have hFG1 : F1 * G1 =
      1 + (H.k2 * D1 + D0 * H.k1) - H.f1 * padS R Y1 Y2 K * H.g2 * D1 := by
    have e : F1 * G1 = H.f1 * (inclY R Y1 K * projY R Y1 K) * H.g1 := by
      rw [hF1, hG1]; simp only [Matrix.mul_assoc]
    rw [e, inclY_mul_projY a1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, H.hfg1]
    congr 1
    simp only [Matrix.mul_assoc, H.cg1]
  -- degrees zero and three
  have hf0 : IsUnit H.f0.det :=
    isUnit_det_of_mul_eq (mul_mem_right _ (padD0_mem hm0)) H.hgf0
  have hf3 : IsUnit H.f3.det :=
    isUnit_det_of_mul_eq (mul_mem_left (padD2_mem hm2) _) H.hgf3
  -- reduction modulo `𝔪`
  have ha1 : a1.map (residue R) = 0 := map_residue_eq_zero hm1
  have hD0 : D0.map (residue R) = 0 := by
    have : D0 = F1 * a0 * H.f0⁻¹ := by
      rw [hF1a, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hf0, Matrix.mul_one]
    rw [this]
    exact map_residue_eq_zero (mul_mem_left (mul_mem_right _ hm0) _)
  have hX1 : ∀ i j, (projY R Y1 K * H.h2 * inclY R Y2 K * a1 + a0 * (H.h1 * inclY R Y1 K)) i j ∈
      maximalIdeal R := fun i j => Ideal.add_mem _ (mul_mem_right _ hm1 i j) (mul_mem_left hm0 _ i j)
  have hX2 : ∀ i j, (projY R Y2 K * H.h3 * a2 + a1 * (projY R Y1 K * H.h2 * inclY R Y2 K)) i j ∈
      maximalIdeal R := fun i j => Ideal.add_mem _ (mul_mem_right _ hm2 i j) (mul_mem_left hm1 _ i j)
  have hGF1b : G1.map (residue R) * F1.map (residue R) = 1 := by
    rw [← Matrix.map_mul, hGF1, mapR_add, mapR_one, map_residue_eq_zero hX1, add_zero]
  have hGF2b : G2.map (residue R) * F2.map (residue R) = 1 := by
    rw [← Matrix.map_mul, hGF2, mapR_add, mapR_one, map_residue_eq_zero hX2, add_zero]
  have hG2Db : G2.map (residue R) * D1.map (residue R) = 0 := by
    rw [← Matrix.map_mul, hG2D, Matrix.map_mul, ha1, Matrix.zero_mul]
  have hM : F1.map (residue R) * G1.map (residue R) = 1 + (H.k2.map (residue R) *
      D1.map (residue R) + D0.map (residue R) * H.k1.map (residue R)) - H.f1.map (residue R) *
      (padS R Y1 Y2 K).map (residue R) * H.g2.map (residue R) * D1.map (residue R) := by
    rw [← Matrix.map_mul, hFG1]
    simp only [mapR_sub, mapR_add, mapR_one, Matrix.map_mul]
  have hFG1b : ∀ w, D1.map (residue R) *ᵥ w = 0 →
      F1.map (residue R) *ᵥ (G1.map (residue R) *ᵥ w) = w := by
    intro w hw
    have e1 : (H.k2.map (residue R) * D1.map (residue R)) *ᵥ w = 0 := by
      rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
    have e2 : (H.f1.map (residue R) * (padS R Y1 Y2 K).map (residue R) * H.g2.map (residue R) *
        D1.map (residue R)) *ᵥ w = 0 := by
      rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hM, hD0, Matrix.zero_mul, add_zero, Matrix.sub_mulVec,
      Matrix.add_mulVec, Matrix.one_mulVec, e1, e2, add_zero, sub_zero]
  -- a basis of the kernel of `π₁ g₁ ⊗ k`
  set L := Matrix.toLin' (G1.map (residue R))
  have hsurj : LinearMap.range L = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ⟨F1.map (residue R) *ᵥ y, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hGF1b, Matrix.one_mulVec]
  have hker : Module.finrank (ResidueField R) (LinearMap.ker L) = Fintype.card K := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
    omega
  let bK : Module.Basis K (ResidueField R) (LinearMap.ker L) :=
    (Module.finBasisOfFinrankEq _ _ hker).reindex (Fintype.equivFin K).symm
  let Jb : Matrix (Y1 ⊕ K) K (ResidueField R) := Matrix.of fun x c => (bK c : Y1 ⊕ K → _) x
  have hJ : ∀ z, Jb *ᵥ z = ((∑ c, z c • bK c : LinearMap.ker L) : Y1 ⊕ K → _) := by
    intro z
    funext x
    simp [Jb, Matrix.mulVec, dotProduct, mul_comm]
  have hJker : ∀ z, G1.map (residue R) *ᵥ (Jb *ᵥ z) = 0 := by
    intro z
    rw [hJ, ← Matrix.toLin'_apply]
    exact (∑ c, z c • bK c).2
  have hJinj : ∀ z, Jb *ᵥ z = 0 → z = 0 := by
    intro z hz
    rw [hJ] at hz
    have h0 : (∑ c, z c • bK c : LinearMap.ker L) = 0 := Subtype.ext hz
    funext c
    exact Fintype.linearIndependent_iff.1 bK.linearIndependent z h0 c
  -- the lift of the kernel basis
  let j1 : Matrix (Y1 ⊕ K) K R :=
    Matrix.of fun x c => Function.surjInv residue_surjective (Jb x c)
  have hj1 : j1.map (residue R) = Jb :=
    Matrix.ext fun x c => Function.surjInv_eq residue_surjective (Jb x c)
  have hinj1 : ∀ v, (Matrix.fromCols F1 j1).map (residue R) *ᵥ v = 0 → v = 0 := by
    intro v hv
    rw [map_fromCols, hj1, Matrix.fromCols_mulVec] at hv
    have hx : v ∘ Sum.inl = 0 := by
      have := congrArg (fun w => G1.map (residue R) *ᵥ w) hv
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hGF1b, Matrix.one_mulVec, hJker,
        add_zero, Matrix.mulVec_zero] at this
      exact this
    rw [hx, Matrix.mulVec_zero, zero_add] at hv
    have hz := hJinj _ hv
    funext i
    rcases i with i | i
    · exact congrFun hx i
    · exact congrFun hz i
  have hinj2 : ∀ v, (Matrix.fromCols F2 (D1 * j1)).map (residue R) *ᵥ v = 0 → v = 0 := by
    intro v hv
    rw [map_fromCols, Matrix.map_mul (L := D1) (M := j1), hj1, Matrix.fromCols_mulVec] at hv
    have hx : v ∘ Sum.inl = 0 := by
      have := congrArg (fun w => G2.map (residue R) *ᵥ w) hv
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hGF2b, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      rwa [← Matrix.mul_assoc, hG2Db, Matrix.zero_mul, Matrix.zero_mulVec, add_zero] at this
    rw [hx, Matrix.mulVec_zero, zero_add, ← Matrix.mulVec_mulVec] at hv
    have hw := hFG1b _ hv
    rw [hJker, Matrix.mulVec_zero] at hw
    have hz := hJinj _ hw.symm
    funext i
    rcases i with i | i
    · exact congrFun hx i
    · exact congrFun hz i
  refine ⟨H.f0, Matrix.fromCols F1 j1, Matrix.fromCols F2 (D1 * j1), H.f3, hf0,
    isUnit_det_of_residue_inj _ hinj1, isUnit_det_of_residue_inj _ hinj2, hf3, ?_, ?_, ?_⟩
  · show Matrix.fromCols F1 j1 * Matrix.fromRows a0 0 = D0 * H.f0
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero, hF1a]
  · rw [padD1, Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, hDF1]
    simp
  · show H.f3 * Matrix.fromCols a2 0 = D2 * Matrix.fromCols F2 (D1 * j1)
    rw [Matrix.mul_fromCols, Matrix.mul_fromCols, hDF2, ← Matrix.mul_assoc, hD21,
      Matrix.zero_mul, Matrix.mul_zero]

end Core

/-! ### The statement -/

/-- **Padded homotopy-equivalent complexes are conjugate by explicit invertible bases.**
PROVED. -/
theorem paddedHEIso_proof : PaddedHEIso := by
  intro R _ _ Y0 Y1 Y2 Y3 K X0 X1 X2 X3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 a1 a2 _ _ hm0 hm1
    hm2 e0 e1 e2 e3 D0 D1 D2 _ hD21 H
  have Hs := H.reindex e0.symm e1.symm e2.symm e3.symm
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at Hs
  have hD21s : D2.submatrix e3.symm e2.symm * D1.submatrix e2.symm e1.symm = 0 := by
    rw [submatrix_mul_equiv, hD21]
    rfl
  obtain ⟨Φ0, Φ1, Φ2, Φ3, u0, u1, u2, u3, c0, c1, c2⟩ :=
    paddedHEIso_core a0 a1 a2 hm0 hm1 hm2 _ _ _ hD21s Hs
  have back : ∀ {A B A' B' : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
      (eA : A' ≃ A) (eB : B' ≃ B) (Φ : Matrix A A R) (d : Matrix A B R) (D : Matrix A' B' R)
      (Φ' : Matrix B B R) (h : Φ * d = D.submatrix eA.symm eB.symm * Φ'),
      Φ.submatrix eA eA * d.submatrix eA eB = D * Φ'.submatrix eB eB := by
    intro A B A' B' _ _ _ _ _ _ _ _ eA eB Φ d D Φ' h
    rw [submatrix_mul_equiv, h, ← submatrix_mul_equiv (e₂ := eB)]
    simp [Matrix.submatrix_submatrix]
  have v0 : IsUnit (Φ0.submatrix e0 e0).det := by rw [Matrix.det_submatrix_equiv_self]; exact u0
  have v1 : IsUnit (Φ1.submatrix e1 e1).det := by rw [Matrix.det_submatrix_equiv_self]; exact u1
  have v2 : IsUnit (Φ2.submatrix e2 e2).det := by rw [Matrix.det_submatrix_equiv_self]; exact u2
  have v3 : IsUnit (Φ3.submatrix e3 e3).det := by rw [Matrix.det_submatrix_equiv_self]; exact u3
  refine ⟨Φ0.submatrix e0 e0, (Φ0.submatrix e0 e0)⁻¹, Φ1.submatrix e1 e1,
    (Φ1.submatrix e1 e1)⁻¹, Φ2.submatrix e2 e2, (Φ2.submatrix e2 e2)⁻¹, Φ3.submatrix e3 e3,
    (Φ3.submatrix e3 e3)⁻¹, Matrix.mul_nonsing_inv _ v0, Matrix.nonsing_inv_mul _ v0,
    Matrix.mul_nonsing_inv _ v1, Matrix.nonsing_inv_mul _ v1, Matrix.mul_nonsing_inv _ v2,
    Matrix.nonsing_inv_mul _ v2, Matrix.mul_nonsing_inv _ v3, Matrix.nonsing_inv_mul _ v3,
    ?_, ?_, ?_⟩
  · rw [back e1 e0 Φ1 _ D0 Φ0 c0, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ v0, Matrix.mul_one]
  · rw [back e2 e1 Φ2 _ D1 Φ1 c1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ v1, Matrix.mul_one]
  · rw [back e3 e2 Φ3 _ D2 Φ2 c2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ v2, Matrix.mul_one]

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
