import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.PaddedHE
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapePad2

/-!
# clrIn-univ (γ): padded homotopy-equivalent complexes with two pad slots (`PaddedHEIso2`)

Manuscript `diophantine_zq.tex`, tex 5394–5425 (decompose `D = D_min ⊕ E` and add to the minimal
source the same unit disks `E_R`, in every slot where `D` has them). As `PaddedHE`, now with `K` unit
disks between degrees one and two **and** `K'` unit disks between degrees two and three:
`d⁰ = [a⁰; 0]`, `d¹ = [[a¹, 0], [0, 1], [0, 0]]`, `d² = [[a², 0, 0], [0, 0, 1]]`.

The bases are explicit:

* `Φ₀ = f₀` (Nakayama);
* `Φ₁ = [f₁ ι₁ | j₁]`, `j₁` a lift of a basis of `ker(π₁ g₁ ⊗ k)`;
* `Φ₂ = [f₂ ι₂ | D¹ j₁ | N j₃]`;
* `Φ₃ = [f₃ ι₃ | D² N j₃]`.

Here `j₃` lifts a basis of `ker(π₃ g₃ ⊗ k)`, and `N = f₂ κ ρ g₃ − k₃` is the splitting of
`1 = F₃ G₃ + D² N` (from `f₃ g₃ = 1 + D² k₃` and the pad identity `f₃ κ₃ = D² f₂ κ₂`).

* `paddedHEIso2_core` (PROVED): the statement in the standard coordinates.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix IsLocalRing

section Blocks2

variable {R : Type} [CommRing R]

/-- The degree-two inclusion of the minimal part. Definition. -/
abbrev incl2 (R : Type) [CommRing R] (Y K K' : Type) [DecidableEq Y] :
    Matrix ((Y ⊕ K) ⊕ K') Y R :=
  Matrix.fromRows (inclY R Y K) 0

/-- The degree-two projection onto the minimal part. Definition. -/
abbrev proj2 (R : Type) [CommRing R] (Y K K' : Type) [DecidableEq Y] :
    Matrix Y ((Y ⊕ K) ⊕ K') R :=
  Matrix.fromCols (projY R Y K) 0

/-- The inclusion of the `K'` pads. Definition. -/
abbrev inclP (R : Type) [CommRing R] (Y K' : Type) [DecidableEq K'] : Matrix (Y ⊕ K') K' R :=
  Matrix.fromRows 0 1

/-- The projection onto the `K'` pads. Definition. -/
abbrev projP (R : Type) [CommRing R] (Y K' : Type) [DecidableEq K'] : Matrix K' (Y ⊕ K') R :=
  Matrix.fromCols 0 1

/-- The contraction of the `K` pads, from degree two. Definition. -/
abbrev padS2 (R : Type) [CommRing R] (Y1 Y2 K K' : Type) [DecidableEq K] :
    Matrix (Y1 ⊕ K) ((Y2 ⊕ K) ⊕ K') R :=
  Matrix.fromCols (padS R Y1 Y2 K) 0

variable {Y0 Y1 Y2 Y3 K K' : Type} [Fintype Y1] [Fintype Y2] [Fintype Y3] [Fintype K]
  [Fintype K'] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq K]
  [DecidableEq K']

omit [Fintype K'] [DecidableEq K'] in
theorem e1_mul_inclY (a1 : Matrix Y2 Y1 R) :
    (padE1 (K := K) (K' := K') a1) * inclY R Y1 K =
      incl2 R Y2 K K' * a1 := by
  refine Matrix.ext fun i j => ?_
  rcases i with (i | i) | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [DecidableEq K] in
theorem e2_mul_incl2 (a2 : Matrix Y3 Y2 R) :
    (padE2 (K := K) (K' := K') a2) * incl2 R Y2 K K' =
      inclY R Y3 K' * a2 := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [DecidableEq K'] in
theorem proj2_mul_e1 (a1 : Matrix Y2 Y1 R) :
    proj2 R Y2 K K' * (padE1 (K := K) (K' := K') a1) =
      a1 * projY R Y1 K := by
  refine Matrix.ext fun i j => ?_
  rcases j with j | j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [Fintype K] [DecidableEq K] in
theorem projY_mul_e2 (a2 : Matrix Y3 Y2 R) :
    projY R Y3 K' * (padE2 (K := K) (K' := K') a2) =
      a2 * proj2 R Y2 K K' := by
  refine Matrix.ext fun i j => ?_
  rcases j with (j | j) | j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [DecidableEq K] [DecidableEq K'] in
theorem proj2_mul_incl2 : proj2 R Y2 K K' * incl2 R Y2 K K' = 1 := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [DecidableEq Y2] [DecidableEq K'] in
theorem inclY_mul_projY2 (a1 : Matrix Y2 Y1 R) :
    inclY R Y1 K * projY R Y1 K = 1 - padS2 R Y1 Y2 K K' *
      (padE1 (K := K) (K' := K') a1) := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [Fintype Y3] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq K] in
theorem e2_mul_inclP (a2 : Matrix Y3 Y2 R) :
    (padE2 (K := K) (K' := K') a2) * inclP R (Y2 ⊕ K) K' =
      inclP R Y3 K' := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem inclY_projY_add_inclP_projP :
    inclY R Y3 K' * projY R Y3 K' + inclP R Y3 K' * projP R Y3 K' = 1 := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.one_apply]

end Blocks2

section KerLift

variable {R : Type} [CommRing R] [IsLocalRing R]

/-- **A lifted basis of the kernel of a split-surjective residue matrix** `G ⊗ k` (with
`G F ≡ 1`): the residue columns of the lift `j` lie in the kernel and are independent. PROVED. -/
theorem exists_kernel_lift {W P : Type} [Fintype W] [Fintype P] [DecidableEq W] [DecidableEq P]
    (Gb : Matrix W (W ⊕ P) (ResidueField R)) (Fb : Matrix (W ⊕ P) W (ResidueField R))
    (hGF : Gb * Fb = 1) :
    ∃ j : Matrix (W ⊕ P) P R, (∀ z, Gb *ᵥ (j.map (residue R) *ᵥ z) = 0) ∧
      ∀ z, j.map (residue R) *ᵥ z = 0 → z = 0 := by
  classical
  set L := Matrix.toLin' Gb
  have hsurj : LinearMap.range L = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ⟨Fb *ᵥ y, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hGF, Matrix.one_mulVec]
  have hker : Module.finrank (ResidueField R) (LinearMap.ker L) = Fintype.card P := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
    omega
  let bK : Module.Basis P (ResidueField R) (LinearMap.ker L) :=
    (Module.finBasisOfFinrankEq _ _ hker).reindex (Fintype.equivFin P).symm
  let Jb : Matrix (W ⊕ P) P (ResidueField R) := Matrix.of fun x c => (bK c : W ⊕ P → _) x
  have hJ : ∀ z, Jb *ᵥ z = ((∑ c, z c • bK c : LinearMap.ker L) : W ⊕ P → _) := by
    intro z
    funext x
    simp [Jb, Matrix.mulVec, dotProduct, mul_comm]
  let j : Matrix (W ⊕ P) P R :=
    Matrix.of fun x c => Function.surjInv residue_surjective (Jb x c)
  have hj : j.map (residue R) = Jb :=
    Matrix.ext fun x c => Function.surjInv_eq residue_surjective (Jb x c)
  refine ⟨j, fun z => ?_, fun z hz => ?_⟩
  · rw [hj, hJ, ← Matrix.toLin'_apply]
    exact (∑ c, z c • bK c).2
  · rw [hj, hJ] at hz
    have h0 : (∑ c, z c • bK c : LinearMap.ker L) = 0 := Subtype.ext hz
    funext c
    exact Fintype.linearIndependent_iff.1 bK.linearIndependent z h0 c

end KerLift

section Core2

variable {R : Type} [CommRing R] [IsLocalRing R] {Y0 Y1 Y2 Y3 K K' : Type}
  [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3] [Fintype K] [Fintype K']
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq K]
  [DecidableEq K']

variable (a0 : Matrix Y1 Y0 R) (a1 : Matrix Y2 Y1 R) (a2 : Matrix Y3 Y2 R)
  (hm0 : ∀ i j, a0 i j ∈ maximalIdeal R) (hm1 : ∀ i j, a1 i j ∈ maximalIdeal R)
  (hm2 : ∀ i j, a2 i j ∈ maximalIdeal R)
  (D0 : Matrix (Y1 ⊕ K) Y0 R) (D1 : Matrix ((Y2 ⊕ K) ⊕ K') (Y1 ⊕ K) R)
  (D2 : Matrix (Y3 ⊕ K') ((Y2 ⊕ K) ⊕ K') R) (hD21 : D2 * D1 = 0)
  (H : HEqI (padD0 (K := K) a0)
    (padE1 (K := K) (K' := K') a1)
    (padE2 (K := K) (K' := K') a2) D0 D1 D2)

include hm0 hm1 hm2 hD21 H in
/-- **The two-slot statement in the standard coordinates.** PROVED. -/
theorem paddedHEIso2_core :
    ∃ (Φ0 : Matrix Y0 Y0 R) (Φ1 : Matrix (Y1 ⊕ K) (Y1 ⊕ K) R)
      (Φ2 : Matrix ((Y2 ⊕ K) ⊕ K') ((Y2 ⊕ K) ⊕ K') R) (Φ3 : Matrix (Y3 ⊕ K') (Y3 ⊕ K') R),
      IsUnit Φ0.det ∧ IsUnit Φ1.det ∧ IsUnit Φ2.det ∧ IsUnit Φ3.det ∧
      Φ1 * padD0 (K := K) a0 = D0 * Φ0 ∧ Φ2 * padE1 (K := K) (K' := K') a1 = D1 * Φ1 ∧
      Φ3 * padE2 (K := K) (K' := K') a2 = D2 * Φ2 := by
  classical
  -- the chain maps through the minimal part
  set F1 := H.f1 * inclY R Y1 K with hF1
  set F2 := H.f2 * incl2 R Y2 K K' with hF2
  set F3 := H.f3 * inclY R Y3 K' with hF3
  set G1 := projY R Y1 K * H.g1 with hG1
  set G2 := proj2 R Y2 K K' * H.g2 with hG2
  set G3 := projY R Y3 K' * H.g3 with hG3
  have hF1a : F1 * a0 = D0 * H.f0 := by rw [hF1, Matrix.mul_assoc, inclY_mul, H.cf0]
  have hDF1 : D1 * F1 = F2 * a1 := by
    rw [hF1, hF2, ← Matrix.mul_assoc, ← H.cf1, Matrix.mul_assoc, e1_mul_inclY,
      Matrix.mul_assoc]
  have hDF2 : D2 * F2 = F3 * a2 := by
    rw [hF2, hF3, ← Matrix.mul_assoc, ← H.cf2, Matrix.mul_assoc, e2_mul_incl2,
      Matrix.mul_assoc]
  have hG2D : G2 * D1 = a1 * G1 := by
    rw [hG1, hG2, Matrix.mul_assoc, H.cg1, ← Matrix.mul_assoc, proj2_mul_e1,
      Matrix.mul_assoc]
  have hG3D : G3 * D2 = a2 * G2 := by
    rw [hG2, hG3, Matrix.mul_assoc, H.cg2, ← Matrix.mul_assoc, projY_mul_e2,
      Matrix.mul_assoc]
  have hGF1 : G1 * F1 = 1 + (projY R Y1 K * H.h2 * incl2 R Y2 K K' * a1 +
      a0 * (H.h1 * inclY R Y1 K)) := by
    have e : G1 * F1 = projY R Y1 K * (H.g1 * H.f1) * inclY R Y1 K := by
      rw [hG1, hF1]; simp only [Matrix.mul_assoc]
    rw [e, H.hgf1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, projY_mul_inclY,
      Matrix.mul_add, Matrix.add_mul]
    congr 2
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, e1_mul_inclY]
      simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, projY_mul_padD0, Matrix.mul_assoc]
  have hGF2 : G2 * F2 = 1 + (proj2 R Y2 K K' * H.h3 * inclY R Y3 K' * a2 +
      a1 * (projY R Y1 K * H.h2 * incl2 R Y2 K K')) := by
    have e : G2 * F2 = proj2 R Y2 K K' * (H.g2 * H.f2) * incl2 R Y2 K K' := by
      rw [hG2, hF2]; simp only [Matrix.mul_assoc]
    rw [e, H.hgf2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, proj2_mul_incl2,
      Matrix.mul_add, Matrix.add_mul]
    congr 2
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, e2_mul_incl2]
      simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc (proj2 R Y2 K K'), proj2_mul_e1]
      simp only [Matrix.mul_assoc]
  have hGF3 : G3 * F3 = 1 + a2 * (proj2 R Y2 K K' * H.h3 * inclY R Y3 K') := by
    have e : G3 * F3 = projY R Y3 K' * (H.g3 * H.f3) * inclY R Y3 K' := by
      rw [hG3, hF3]; simp only [Matrix.mul_assoc]
    rw [e, H.hgf3, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, projY_mul_inclY,
      ← Matrix.mul_assoc (projY R Y3 K'), projY_mul_e2]
    simp only [Matrix.mul_assoc]
  have hFG1 : F1 * G1 =
      1 + (H.k2 * D1 + D0 * H.k1) - H.f1 * padS2 R Y1 Y2 K K' * H.g2 * D1 := by
    have e : F1 * G1 = H.f1 * (inclY R Y1 K * projY R Y1 K) * H.g1 := by
      rw [hF1, hG1]; simp only [Matrix.mul_assoc]
    rw [e, inclY_mul_projY2 (K' := K') a1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      H.hfg1]
    congr 1
    simp only [Matrix.mul_assoc, H.cg1]
  -- the splitting in degree three
  set N := H.f2 * inclP R (Y2 ⊕ K) K' * projP R Y3 K' * H.g3 - H.k3 with hN
  have hk : D2 * (H.f2 * inclP R (Y2 ⊕ K) K') = H.f3 * inclP R Y3 K' := by
    rw [← Matrix.mul_assoc, ← H.cf2, Matrix.mul_assoc, e2_mul_inclP]
  have hsplit : F3 * G3 + D2 * N = 1 := by
    have e1 : F3 * G3 = H.f3 * (inclY R Y3 K' * projY R Y3 K') * H.g3 := by
      rw [hF3, hG3]; simp only [Matrix.mul_assoc]
    have e2 : D2 * N = H.f3 * (inclP R Y3 K' * projP R Y3 K') * H.g3 - D2 * H.k3 := by
      rw [hN, Matrix.mul_sub]
      congr 1
      rw [show H.f2 * inclP R (Y2 ⊕ K) K' * projP R Y3 K' * H.g3 =
        H.f2 * inclP R (Y2 ⊕ K) K' * (projP R Y3 K' * H.g3) from Matrix.mul_assoc _ _ _,
        ← Matrix.mul_assoc, hk]
      simp only [Matrix.mul_assoc]
    rw [e1, e2, add_sub_assoc', ← Matrix.add_mul, ← Matrix.mul_add,
      inclY_projY_add_inclP_projP, Matrix.mul_one, H.hfg3, add_sub_cancel_right]
  -- degree zero
  have hf0 : IsUnit H.f0.det :=
    isUnit_det_of_mul_eq (mul_mem_right _ (padD0_mem hm0)) H.hgf0
  -- reduction modulo `𝔪`
  have ha1 : a1.map (residue R) = 0 := map_residue_eq_zero hm1
  have ha2 : a2.map (residue R) = 0 := map_residue_eq_zero hm2
  have hD0 : D0.map (residue R) = 0 := by
    have : D0 = F1 * a0 * H.f0⁻¹ := by
      rw [hF1a, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hf0, Matrix.mul_one]
    rw [this]
    exact map_residue_eq_zero (mul_mem_left (mul_mem_right _ hm0) _)
  have hX1 : ∀ i j, (projY R Y1 K * H.h2 * incl2 R Y2 K K' * a1 +
      a0 * (H.h1 * inclY R Y1 K)) i j ∈ maximalIdeal R :=
    fun i j => Ideal.add_mem _ (mul_mem_right _ hm1 i j) (mul_mem_left hm0 _ i j)
  have hX2 : ∀ i j, (proj2 R Y2 K K' * H.h3 * inclY R Y3 K' * a2 +
      a1 * (projY R Y1 K * H.h2 * incl2 R Y2 K K')) i j ∈ maximalIdeal R :=
    fun i j => Ideal.add_mem _ (mul_mem_right _ hm2 i j) (mul_mem_left hm1 _ i j)
  have hGF1b : G1.map (residue R) * F1.map (residue R) = 1 := by
    rw [← Matrix.map_mul, hGF1, mapR_add, mapR_one, map_residue_eq_zero hX1, add_zero]
  have hGF2b : G2.map (residue R) * F2.map (residue R) = 1 := by
    rw [← Matrix.map_mul, hGF2, mapR_add, mapR_one, map_residue_eq_zero hX2, add_zero]
  have hGF3b : G3.map (residue R) * F3.map (residue R) = 1 := by
    rw [← Matrix.map_mul, hGF3, mapR_add, mapR_one,
      map_residue_eq_zero (mul_mem_left hm2 _), add_zero]
  have hG2Db : G2.map (residue R) * D1.map (residue R) = 0 := by
    rw [← Matrix.map_mul, hG2D, Matrix.map_mul, ha1, Matrix.zero_mul]
  have hG3Db : G3.map (residue R) * D2.map (residue R) = 0 := by
    rw [← Matrix.map_mul, hG3D, Matrix.map_mul, ha2, Matrix.zero_mul]
  have hD2F2b : D2.map (residue R) * F2.map (residue R) = 0 := by
    rw [← Matrix.map_mul, hDF2, Matrix.map_mul, ha2, Matrix.mul_zero]
  have hD21b : D2.map (residue R) * D1.map (residue R) = 0 := by
    rw [← Matrix.map_mul, hD21, Matrix.map_zero _ (map_zero _)]
  have hsplitb : F3.map (residue R) * G3.map (residue R) +
      D2.map (residue R) * N.map (residue R) = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← mapR_add, hsplit, mapR_one]
  have hM : F1.map (residue R) * G1.map (residue R) = 1 + (H.k2.map (residue R) *
      D1.map (residue R) + D0.map (residue R) * H.k1.map (residue R)) - H.f1.map (residue R) *
      (padS2 R Y1 Y2 K K').map (residue R) * H.g2.map (residue R) * D1.map (residue R) := by
    rw [← Matrix.map_mul, hFG1]
    simp only [mapR_sub, mapR_add, mapR_one, Matrix.map_mul]
  have hFG1b : ∀ w, D1.map (residue R) *ᵥ w = 0 →
      F1.map (residue R) *ᵥ (G1.map (residue R) *ᵥ w) = w := by
    intro w hw
    have e1 : (H.k2.map (residue R) * D1.map (residue R)) *ᵥ w = 0 := by
      rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
    have e2 : (H.f1.map (residue R) * (padS2 R Y1 Y2 K K').map (residue R) *
        H.g2.map (residue R) * D1.map (residue R)) *ᵥ w = 0 := by
      rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hM, hD0, Matrix.zero_mul, add_zero, Matrix.sub_mulVec,
      Matrix.add_mulVec, Matrix.one_mulVec, e1, e2, add_zero, sub_zero]
  -- lifted kernel bases in degrees one and three
  obtain ⟨j1, hJker1, hJinj1⟩ := exists_kernel_lift (G1.map (residue R)) (F1.map (residue R)) hGF1b
  obtain ⟨j3, hJker3, hJinj3⟩ := exists_kernel_lift (G3.map (residue R)) (F3.map (residue R)) hGF3b
  set j2 := N * j3 with hj2
  have hD2j2 : ∀ z, (D2 * j2).map (residue R) *ᵥ z = j3.map (residue R) *ᵥ z := by
    intro z
    have h := congrArg (fun M => M *ᵥ (j3.map (residue R) *ᵥ z)) hsplitb
    have hw0 := hJker3 z
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hw0, Matrix.mulVec_zero, zero_add] at h
    rw [hj2, Matrix.map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h
  have hinj1 : ∀ v, (Matrix.fromCols F1 j1).map (residue R) *ᵥ v = 0 → v = 0 := by
    intro v hv
    rw [map_fromCols, Matrix.fromCols_mulVec] at hv
    have hx : v ∘ Sum.inl = 0 := by
      have := congrArg (fun w => G1.map (residue R) *ᵥ w) hv
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hGF1b, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      rwa [← Matrix.mulVec_mulVec, hJker1, add_zero] at this
    rw [hx, Matrix.mulVec_zero, zero_add] at hv
    have hz := hJinj1 _ hv
    funext i
    rcases i with i | i
    · exact congrFun hx i
    · exact congrFun hz i
  have hinj3 : ∀ v, (Matrix.fromCols F3 (D2 * j2)).map (residue R) *ᵥ v = 0 → v = 0 := by
    intro v hv
    rw [map_fromCols, Matrix.fromCols_mulVec, hD2j2] at hv
    have hx : v ∘ Sum.inl = 0 := by
      have := congrArg (fun w => G3.map (residue R) *ᵥ w) hv
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hGF3b, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      rwa [← Matrix.mulVec_mulVec, hJker3, add_zero] at this
    rw [hx, Matrix.mulVec_zero, zero_add] at hv
    have hz := hJinj3 _ hv
    funext i
    rcases i with i | i
    · exact congrFun hx i
    · exact congrFun hz i
  have hinj2 : ∀ v, (Matrix.fromCols (Matrix.fromCols F2 (D1 * j1)) j2).map (residue R) *ᵥ v = 0 →
      v = 0 := by
    intro v hv
    rw [map_fromCols, map_fromCols, Matrix.fromCols_mulVec, Matrix.fromCols_mulVec] at hv
    -- the `K'` part, through `D²`
    have hz : v ∘ Sum.inr = 0 := by
      have := congrArg (fun w => D2.map (residue R) *ᵥ w) hv
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
      rw [hD2F2b, Matrix.map_mul (L := D1) (M := j1), ← Matrix.mul_assoc, hD21b,
        Matrix.zero_mul, Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add, zero_add,
        ← Matrix.map_mul, hD2j2] at this
      exact hJinj3 _ this
    rw [hz, Matrix.mulVec_zero, add_zero] at hv
    set u := v ∘ Sum.inl
    have hx : u ∘ Sum.inl = 0 := by
      have := congrArg (fun w => G2.map (residue R) *ᵥ w) hv
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hGF2b, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      rwa [Matrix.map_mul (L := D1) (M := j1), ← Matrix.mul_assoc, hG2Db, Matrix.zero_mul,
        Matrix.zero_mulVec, add_zero] at this
    rw [hx, Matrix.mulVec_zero, zero_add, Matrix.map_mul (L := D1) (M := j1),
      ← Matrix.mulVec_mulVec] at hv
    have hw := hFG1b _ hv
    rw [hJker1, Matrix.mulVec_zero] at hw
    have hy := hJinj1 _ hw.symm
    funext i
    rcases i with (i | i) | i
    · exact congrFun hx i
    · exact congrFun hy i
    · exact congrFun hz i
  refine ⟨H.f0, Matrix.fromCols F1 j1, Matrix.fromCols (Matrix.fromCols F2 (D1 * j1)) j2,
    Matrix.fromCols F3 (D2 * j2), hf0, isUnit_det_of_residue_inj _ hinj1,
    isUnit_det_of_residue_inj _ hinj2, isUnit_det_of_residue_inj _ hinj3, ?_, ?_, ?_⟩
  · show Matrix.fromCols F1 j1 * Matrix.fromRows a0 0 = D0 * H.f0
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero, hF1a]
  · rw [padE1, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero,
      Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, hDF1]
    simp
  · rw [padE2, Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, Matrix.mul_fromCols,
      Matrix.mul_fromCols, hDF2,
      show D2 * (D1 * j1) = 0 by rw [← Matrix.mul_assoc, hD21, Matrix.zero_mul]]
    simp

end Core2

/-! ### The statement -/

/-- **Two-slot padded homotopy-equivalent complexes are conjugate by explicit invertible bases.**
PROVED. -/
theorem paddedHEIso2_proof : PaddedHEIso2 := by
  intro R _ _ Y0 Y1 Y2 Y3 K K' X0 X1 X2 X3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 a1 a2 _ _
    hm0 hm1 hm2 e0 e1 e2 e3 D0 D1 D2 _ hD21 H
  have Hs := H.reindex e0.symm e1.symm e2.symm e3.symm
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at Hs
  have hD21s : D2.submatrix e3.symm e2.symm * D1.submatrix e2.symm e1.symm = 0 := by
    rw [submatrix_mul_equiv, hD21]
    rfl
  obtain ⟨Φ0, Φ1, Φ2, Φ3, u0, u1, u2, u3, c0, c1, c2⟩ :=
    paddedHEIso2_core a0 a1 a2 hm0 hm1 hm2 _ _ _ hD21s Hs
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
