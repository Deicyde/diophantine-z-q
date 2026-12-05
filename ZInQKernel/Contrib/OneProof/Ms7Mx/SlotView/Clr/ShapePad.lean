import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeIso

/-!
# clrIn-univ, chain-built transfer (γ): padded rigidity

A *padded* four-term complex is a minimal complex plus `K` unit disks between degrees one and two,
in explicit coordinates (`e0 … e3`):
`d⁰ = [a⁰; 0]`, `d¹ = [[a¹, 0], [0, 1]]`, `d² = [a², 0]`.

* `padD0/1/2`, `padF` (definitions) and their block products (PROVED);
* **`paddedIso`** (PROVED): if the minimal part `a` (entries in `𝔪`) has a chain map with a left
  homotopy inverse onto `n`, the padded complexes are conjugate by explicit invertible bases;
* **`absorb`** (PROVED): a complex whose degree-one differential has, in pad coordinates, the form
  `[[n¹, 0], [C, 1]]` (arbitrary pad-row couplings `C`) is conjugate, by a unitriangular change of
  the degree-one basis, to the padded complex of `(d⁰.toRows₁, n¹, d².toCols₁)`; the pad rows of
  `d⁰` and the pad columns of `d²` vanish by `d¹d⁰ = 0` and `d²d¹ = 0`. The non-pad rows of `d¹`
  are unchanged.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix IsLocalRing

section Pad

variable {R : Type} [CommRing R] {K : Type} [DecidableEq K]

/-- The padded `d⁰`. Definition. -/
abbrev padD0 {Y0 Y1 : Type} (a0 : Matrix Y1 Y0 R) : Matrix (Y1 ⊕ K) Y0 R :=
  Matrix.fromRows a0 0

/-- The padded `d¹`. Definition. -/
abbrev padD1 {Y1 Y2 : Type} (a1 : Matrix Y2 Y1 R) : Matrix (Y2 ⊕ K) (Y1 ⊕ K) R :=
  Matrix.fromBlocks a1 0 0 1

/-- The padded `d²`. Definition. -/
abbrev padD2 {Y2 Y3 : Type} (a2 : Matrix Y3 Y2 R) : Matrix Y3 (Y2 ⊕ K) R :=
  Matrix.fromCols a2 0

/-- The padded change of basis. Definition. -/
abbrev padF {Y : Type} [DecidableEq Y] (f : Matrix Y Y R) : Matrix (Y ⊕ K) (Y ⊕ K) R :=
  Matrix.fromBlocks f 0 0 1

variable [Fintype K]

theorem padF_mul {Y : Type} [Fintype Y] [DecidableEq Y] (f g : Matrix Y Y R) :
    (padF (K := K) f) * padF (K := K) g = padF (K := K) (f * g) := by
  rw [padF, padF, padF, Matrix.fromBlocks_multiply]
  simp

omit [Fintype K] in
theorem padF_one {Y : Type} [DecidableEq Y] : padF (K := K) (1 : Matrix Y Y R) = 1 :=
  Matrix.fromBlocks_one

theorem padF_mul_padD0 {Y0 Y1 : Type} [Fintype Y1] [DecidableEq Y1] (f1 : Matrix Y1 Y1 R)
    (a0 : Matrix Y1 Y0 R) :
    padF (K := K) f1 * padD0 (K := K) a0 = padD0 (K := K) (f1 * a0) := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

omit [Fintype K] [DecidableEq K] in
theorem padD0_mul {Y0 Y1 : Type} [Fintype Y0] (a0 : Matrix Y1 Y0 R) (g : Matrix Y0 Y0 R) :
    padD0 (K := K) a0 * g = padD0 (K := K) (a0 * g) := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> simp [Matrix.mul_apply]

theorem padF_mul_padD1 {Y1 Y2 : Type} [Fintype Y1] [Fintype Y2] [DecidableEq Y1]
    [DecidableEq Y2] (f2 : Matrix Y2 Y2 R) (a1 : Matrix Y2 Y1 R) (g1 : Matrix Y1 Y1 R) :
    padF (K := K) f2 * padD1 (K := K) a1 * padF (K := K) g1 = padD1 (K := K) (f2 * a1 * g1) := by
  rw [padF, padD1, padF, padD1, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

theorem mul_padD2_mul {Y2 Y3 : Type} [Fintype Y2] [Fintype Y3] [DecidableEq Y2]
    (f3 : Matrix Y3 Y3 R) (a2 : Matrix Y3 Y2 R) (g2 : Matrix Y2 Y2 R) :
    f3 * padD2 (K := K) a2 * padF (K := K) g2 = padD2 (K := K) (f3 * a2 * g2) := by
  refine Matrix.ext fun i j => ?_
  rcases j with j | j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_mul]

omit [Fintype K] [DecidableEq K] in
/-- Conjugating reindexed matrices by reindexed bases. PROVED. -/
theorem submatrix_conj {A B XA XB : Type} [Fintype A] [Fintype B] [Fintype XA] [Fintype XB]
    (eA eA' : XA ≃ A) (eB eB' : XB ≃ B)
    (F : Matrix A A R) (M : Matrix A B R) (G : Matrix B B R) :
    F.submatrix eA' eA * M.submatrix eA eB * G.submatrix eB eB' =
      (F * M * G).submatrix eA' eB' := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

omit [Fintype K] [DecidableEq K] in
/-- Reindexed inverse pairs. PROVED. -/
theorem submatrix_inv_pair {A XA : Type} [Fintype A] [DecidableEq A] [Fintype XA]
    [DecidableEq XA] (e e' : XA ≃ A) {F G : Matrix A A R} (h : F * G = 1) :
    F.submatrix e' e * G.submatrix e e' = 1 := by
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

end Pad

section Rigid

variable {R : Type} [CommRing R] [IsLocalRing R] {Y0 Y1 Y2 Y3 K : Type} [Fintype Y0] [Fintype Y1]
  [Fintype Y2] [Fintype Y3] [Fintype K] [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2]
  [DecidableEq Y3] [DecidableEq K]
  {X0 X1 X2 X3 : Type} [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3]
  [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]

/-- **Padded rigidity**: a minimal complex `a` with a chain map and left homotopy inverse onto
`n = (H.e0, H.e1, H.e2)`; its padded reindexed complex (coordinates `e`) is conjugate to the
padded reindexed `n` (coordinates `e'`) by explicit invertible bases `Φ` (inverse `Ψ`). PROVED. -/
theorem paddedIso {a0 : Matrix Y1 Y0 R} {a1 : Matrix Y2 Y1 R} {a2 : Matrix Y3 Y2 R}
    (h0 : ∀ i j, a0 i j ∈ maximalIdeal R) (h1 : ∀ i j, a1 i j ∈ maximalIdeal R)
    (h2 : ∀ i j, a2 i j ∈ maximalIdeal R) (H : LeftHEI a0 a1 a2)
    (e0 e0' : X0 ≃ Y0) (e1 e1' : X1 ≃ Y1 ⊕ K) (e2 e2' : X2 ≃ Y2 ⊕ K) (e3 e3' : X3 ≃ Y3) :
    ∃ (Φ0 Ψ0 : Matrix X0 X0 R) (Φ1 Ψ1 : Matrix X1 X1 R) (Φ2 Ψ2 : Matrix X2 X2 R)
      (Φ3 Ψ3 : Matrix X3 X3 R),
      Φ0 * Ψ0 = 1 ∧ Ψ0 * Φ0 = 1 ∧ Φ1 * Ψ1 = 1 ∧ Ψ1 * Φ1 = 1 ∧ Φ2 * Ψ2 = 1 ∧ Ψ2 * Φ2 = 1 ∧
      Φ3 * Ψ3 = 1 ∧ Ψ3 * Φ3 = 1 ∧
      Φ1 * (padD0 (K := K) a0).submatrix e1 e0 * Ψ0 = (padD0 (K := K) H.e0).submatrix e1' e0' ∧
      Φ2 * (padD1 (K := K) a1).submatrix e2 e1 * Ψ1 = (padD1 (K := K) H.e1).submatrix e2' e1' ∧
      Φ3 * (padD2 (K := K) a2).submatrix e3 e2 * Ψ2 = (padD2 (K := K) H.e2).submatrix e3' e2' := by
  obtain ⟨u0, u1, u2, u3⟩ := isUnit_det_of_homotopyI h0 h1 h2 H
  have i0 := Matrix.mul_nonsing_inv _ u0
  have i0' := Matrix.nonsing_inv_mul _ u0
  have i1 := Matrix.mul_nonsing_inv _ u1
  have i1' := Matrix.nonsing_inv_mul _ u1
  have i2 := Matrix.mul_nonsing_inv _ u2
  have i2' := Matrix.nonsing_inv_mul _ u2
  have i3 := Matrix.mul_nonsing_inv _ u3
  have i3' := Matrix.nonsing_inv_mul _ u3
  have p1 : padF (K := K) H.f1 * padF (K := K) H.f1⁻¹ = 1 := by rw [padF_mul, i1, padF_one]
  have p1' : padF (K := K) H.f1⁻¹ * padF (K := K) H.f1 = 1 := by rw [padF_mul, i1', padF_one]
  have p2 : padF (K := K) H.f2 * padF (K := K) H.f2⁻¹ = 1 := by rw [padF_mul, i2, padF_one]
  have p2' : padF (K := K) H.f2⁻¹ * padF (K := K) H.f2 = 1 := by rw [padF_mul, i2', padF_one]
  have c0 : H.f1 * a0 * H.f0⁻¹ = H.e0 := by
    rw [H.c0, Matrix.mul_assoc, i0, Matrix.mul_one]
  have c1 : H.f2 * a1 * H.f1⁻¹ = H.e1 := by
    rw [H.c1, Matrix.mul_assoc, i1, Matrix.mul_one]
  have c2 : H.f3 * a2 * H.f2⁻¹ = H.e2 := by
    rw [H.c2, Matrix.mul_assoc, i2, Matrix.mul_one]
  refine ⟨H.f0.submatrix e0' e0, H.f0⁻¹.submatrix e0 e0',
    (padF (K := K) H.f1).submatrix e1' e1, (padF (K := K) H.f1⁻¹).submatrix e1 e1',
    (padF (K := K) H.f2).submatrix e2' e2, (padF (K := K) H.f2⁻¹).submatrix e2 e2',
    H.f3.submatrix e3' e3, H.f3⁻¹.submatrix e3 e3',
    submatrix_inv_pair e0 e0' i0, submatrix_inv_pair e0' e0 i0',
    submatrix_inv_pair e1 e1' p1, submatrix_inv_pair e1' e1 p1',
    submatrix_inv_pair e2 e2' p2, submatrix_inv_pair e2' e2 p2',
    submatrix_inv_pair e3 e3' i3, submatrix_inv_pair e3' e3 i3', ?_, ?_, ?_⟩
  · rw [submatrix_conj, padF_mul_padD0, padD0_mul, c0]
  · rw [submatrix_conj, padF_mul_padD1, c1]
  · rw [submatrix_conj, mul_padD2_mul, c2]

end Rigid

section Absorb

variable {R : Type} [CommRing R] {Y0 Y1 Y2 Y3 K : Type} [Fintype Y1] [Fintype Y2]
  [Fintype K] [DecidableEq Y1] [DecidableEq K]

/-- The degree-one differential with pad-row couplings `C`. Definition. -/
abbrev couplD1 (n1 : Matrix Y2 Y1 R) (C : Matrix K Y1 R) : Matrix (Y2 ⊕ K) (Y1 ⊕ K) R :=
  Matrix.fromBlocks n1 0 C 1

/-- The unitriangular change of the degree-one basis. Definition. -/
abbrev absG (C : Matrix K Y1 R) : Matrix (Y1 ⊕ K) (Y1 ⊕ K) R := Matrix.fromBlocks 1 0 C 1

omit [Fintype Y2] in
/-- The unitriangular changes `absG C` and `absG (-C)` are inverse. PROVED. -/
theorem absG_mul (C : Matrix K Y1 R) : absG C * absG (-C) = 1 ∧ absG (-C) * absG C = 1 := by
  constructor
  · rw [absG, absG, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp
  · rw [absG, absG, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp

/-- **Absorbing the pad-row couplings.** PROVED. -/
theorem absorb {d0 : Matrix (Y1 ⊕ K) Y0 R} {n1 : Matrix Y2 Y1 R} {C : Matrix K Y1 R}
    {d2 : Matrix Y3 (Y2 ⊕ K) R} [Fintype Y0]
    (h10 : couplD1 n1 C * d0 = 0) (h21 : d2 * couplD1 n1 C = 0) :
    absG C * d0 = padD0 (K := K) d0.toRows₁ ∧ couplD1 n1 C * absG (-C) = padD1 (K := K) n1 ∧
      d2 = padD2 (K := K) d2.toCols₁ := by
  have hK : ∀ k j, (C * d0.toRows₁) k j + d0.toRows₂ k j = 0 := by
    intro k j
    have := congrFun (congrFun h10 (Sum.inr k)) j
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using this
  have hV : ∀ i k, d2 i (Sum.inr k) = 0 := by
    intro i k
    have := congrFun (congrFun h21 i) (Sum.inr k)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using this
  refine ⟨?_, ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_
    rcases i with i | k
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · have := hK k j
      simp only [Matrix.mul_apply, Matrix.toRows₁, Matrix.toRows₂, Matrix.of_apply] at this
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using this
  · rw [couplD1, absG, padD1, Matrix.fromBlocks_multiply]
    simp
  · refine Matrix.ext fun i j => ?_
    rcases j with j | k
    · rfl
    · simpa using hV i k

end Absorb

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
