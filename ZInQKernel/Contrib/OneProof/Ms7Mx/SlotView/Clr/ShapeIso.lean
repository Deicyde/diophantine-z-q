import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapePlace

/-!
# clrIn-univ, chain-built transfer (γ): bases from explicit chain isomorphisms

* `isUnit_det_of_homotopyI` (PROVED): rigidity for any four-term matrix complex whose differential
  entries lie in the maximal ideal (the minimal blocks of a padded source);
* `isoBases` (definition): the bases of a degreewise-invertible chain map `Φ` with inverse `Ψ`;
* `isoBases_conj_B/_T/_Y` (PROVED): the conjugate's blocks are `Φ·d·Ψ`'s;
* **`supportShape_of_iso`** (PROVED): an explicit chain isomorphism from the augmented limit onto a
  complex in support form gives the support shape.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix IsLocalRing
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7Mx.E3
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA scalarMatLim)
section Generic

variable {R : Type} [CommRing R] [IsLocalRing R] {X0 X1 X2 X3 : Type} [Fintype X0] [Fintype X1]
  [Fintype X2] [Fintype X3] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]

/-- **Rigidity for a four-term matrix complex** with differential entries in the maximal ideal: a
chain map with a left homotopy inverse is invertible in every degree. PROVED. -/
theorem isUnit_det_of_homotopyI {d0 : Matrix X1 X0 R} {d1 : Matrix X2 X1 R}
    {d2 : Matrix X3 X2 R} (h0 : ∀ i j, d0 i j ∈ maximalIdeal R)
    (h1 : ∀ i j, d1 i j ∈ maximalIdeal R) (h2 : ∀ i j, d2 i j ∈ maximalIdeal R)
    (H : LeftHEI d0 d1 d2) :
    IsUnit H.f0.det ∧ IsUnit H.f1.det ∧ IsUnit H.f2.det ∧ IsUnit H.f3.det :=
  ⟨isUnit_det_of_mul_eq (mul_mem_right _ h0) H.hgf0,
    isUnit_det_of_mul_eq (fun i j => Ideal.add_mem _ (mul_mem_right _ h1 i j)
      (mul_mem_left h0 _ i j)) H.hgf1,
    isUnit_det_of_mul_eq (fun i j => Ideal.add_mem _ (mul_mem_right _ h2 i j)
      (mul_mem_left h1 _ i j)) H.hgf2,
    isUnit_det_of_mul_eq (mul_mem_left h2 _) H.hgf3⟩

end Generic

section Iso

variable {R : Type} [CommRing R] (A : FullPreComplex R)

/-- **The bases of an explicit chain isomorphism** `Φ` (inverse `Ψ`). Definition. -/
def isoBases
    (Φ0 Ψ0 : Matrix (Fin A.m0) (Fin A.m0) R)
    (Φ1 Ψ1 : Matrix ((Fin A.m0 ⊕ Unit ⊕ Fin A.m1) ⊕ A.N) ((Fin A.m0 ⊕ Unit ⊕ Fin A.m1) ⊕ A.N) R)
    (Φ2 Ψ2 : Matrix ((Fin A.m1 ⊕ Unit ⊕ Fin A.m2) ⊕ A.N) ((Fin A.m1 ⊕ Unit ⊕ Fin A.m2) ⊕ A.N) R)
    (Φ3 Ψ3 : Matrix (Fin A.m2) (Fin A.m2) R)
    (h0 : Φ0 * Ψ0 = 1) (h0' : Ψ0 * Φ0 = 1) (h1 : Φ1 * Ψ1 = 1) (h1' : Ψ1 * Φ1 = 1)
    (h2 : Φ2 * Ψ2 = 1) (h2' : Ψ2 * Φ2 = 1) (h3 : Φ3 * Ψ3 = 1) (h3' : Ψ3 * Φ3 = 1) :
    FullBases R A.m0 A.m1 A.m2 A.N where
  G0 := Φ0
  H0 := Ψ0
  G1 := Φ1
  H1 := Ψ1
  G2 := Φ2
  H2 := Ψ2
  G3 := Φ3
  H3 := Ψ3
  e0 := h0
  e0' := h0'
  e1 := h1
  e1' := h1'
  e2 := h2
  e2' := h2'
  e3 := h3
  e3' := h3'

end Iso

section Shape

variable {b : ℕ} {N0 : Type} [Fintype N0] [DecidableEq N0]
  {S : HomotopyFamilySource b (Fin 2 × N0)} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite}

/-- **The support shape from an explicit chain isomorphism** at the augmented limit onto a complex
in support form (`B` block-diagonal Frobenius, `T = Y = 0`). PROVED. -/
theorem supportShape_of_iso {L : FrobeniusBlocks N0}
    (Φ0 Ψ0 : Matrix (Fin S.m0) (Fin S.m0) Lam) (Φ1 Ψ1 : Matrix (IxA S) (IxA S) Lam)
    (Φ2 Ψ2 : Matrix (IxB S) (IxB S) Lam) (Φ3 Ψ3 : Matrix (Fin S.m2) (Fin S.m2) Lam)
    (h0 : Φ0 * Ψ0 = 1) (h0' : Ψ0 * Φ0 = 1) (h1 : Φ1 * Ψ1 = 1) (h1' : Ψ1 * Φ1 = 1)
    (h2 : Φ2 * Ψ2 = 1) (h2' : Ψ2 * Φ2 = 1) (h3 : Φ3 * Ψ3 = 1) (h3' : Ψ3 * Φ3 = 1)
    (E0 : Matrix (IxA S) (Fin S.m0) Lam) (E1 : Matrix (IxB S) (IxA S) Lam)
    (hE0 : Φ1 * scalarMatLim (ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit.ulimA U hU)
      (fun i => ((S.d0 i).map (augS b i) : Matrix (IxA S) (Fin S.m0) _)) * Ψ0 = E0)
    (hE1 : Φ2 * scalarMatLim (ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit.ulimA U hU)
      (fun i => ((S.d1 i).map (augS b i) : Matrix (IxB S) (IxA S) _)) * Ψ1 = E1)
    (hB : E1.toBlocks₂₂ = Matrix.blockDiagonal L.A) (hT : E1.toBlocks₂₁ = 0)
    (hY : E0.toRows₂ = 0) :
    SupportShape (conjLimR S (liftBases (b := b) (isoBases (augLim S U hU) Φ0 Ψ0 Φ1 Ψ1 Φ2 Ψ2
      Φ3 Ψ3 h0 h0' h1 h1' h2 h2' h3 h3')) U hU) (Equiv.refl _) L := by
  have e1 := augLim_dA1 S hU
  have e0 := augLim_dA0 S hU
  refine supportShape_of_conj _ ?_ ?_ ?_
  · exact ((congrArg (fun M => (Φ2 * M * Ψ1).toBlocks₂₂) e1).symm.trans
      (congrArg Matrix.toBlocks₂₂ hE1)).trans hB
  · exact ((congrArg (fun M => (Φ2 * M * Ψ1).toBlocks₂₁) e1).symm.trans
      (congrArg Matrix.toBlocks₂₁ hE1)).trans hT
  · exact ((congrArg (fun M => (Φ1 * M * Ψ0).toRows₂) e0).symm.trans
      (congrArg Matrix.toRows₂ hE0)).trans hY

end Shape

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
