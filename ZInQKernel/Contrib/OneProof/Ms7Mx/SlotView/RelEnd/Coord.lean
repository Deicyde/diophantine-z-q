import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.StageHEGlue
import ZInQKernel.Contrib.CloudB3E1Torsion.KmLamUnit

/-!
# RelV-END (part C): the up-to-unit coordinate comparison

From a four-term matrix homotopy equivalence `E` over `Λ` (main's `HEMat`, exact at the limit),
the augmented torsions of its two sides over `Frac Λ` agree up to a `Λ`-unit (main's
`kmCoord_comparison_unit`). Transported along `iotaO : Frac Λ → Frac 𝒪`, this gives the clearing
coordinate of a family source at an address up to a `Λ`-unit times the END-based coordinate:

* **`torsion_aug_upToUnit`** (PROVED);
* **`specCoord_upToUnit`** (PROVED): `∃ ε : Λˣ, specCoord src.models U hU x =
  algebraMap Λ (Frac 𝒪) ε * iotaO (retainedEnd L)`, given that the model-based and END-based
  complexes are the `iotaO`-images of `E`'s two augmented sides (hypotheses `hS`, `hT`).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelEnd

open ZInQ.Contrib.CloudB3RC53.Torsion (BasedCx torsion kmCoord FourCx)
open ZInQ.Manuscript.RC.Wiring (HEMat)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Manuscript.RC.Rings (iotaO)

variable {A0 A1 A2 A3 B0 B1 B2 B3 : Type} [Fintype A0] [Fintype A1] [Fintype A2] [Fintype A3]
  [Fintype B0] [Fintype B1] [Fintype B2] [Fintype B3] [DecidableEq A0] [DecidableEq A1]
  [DecidableEq A2] [DecidableEq A3] [DecidableEq B0] [DecidableEq B1] [DecidableEq B2]
  [DecidableEq B3]

/-- **The augmented torsions of the two sides of a homotopy equivalence agree up to a `Λ`-unit.**
PROVED. -/
theorem torsion_aug_upToUnit (E : HEMat Lambda A0 A1 A2 A3 B0 B1 B2 B3) (hE : E.Holds ⊥)
    (hEF : (E.map (algebraMap Lambda (FractionRing Lambda))).Holds ⊥)
    (z : A1 → FractionRing Lambda) (lam : A2 → FractionRing Lambda)
    (hz : (E.map (algebraMap Lambda (FractionRing Lambda))).dA1.mulVec z = 0)
    (hlam : Matrix.vecMul lam (E.map (algebraMap Lambda (FractionRing Lambda))).dA1 = 0)
    (σA : (A0 ⊕ Unit) ⊕ A2 ≃ A1 ⊕ A3 ⊕ Unit) (σB : (B0 ⊕ Unit) ⊕ B2 ≃ B1 ⊕ B3 ⊕ Unit)
    (hz' : ((E.map (algebraMap Lambda (FractionRing Lambda))).cxB hEF).d1.mulVec
      ((E.map (algebraMap Lambda (FractionRing Lambda))).f1.mulVec z) = 0)
    (hl' : Matrix.vecMul (Matrix.vecMul lam (E.map (algebraMap Lambda (FractionRing Lambda))).g2)
      ((E.map (algebraMap Lambda (FractionRing Lambda))).cxB hEF).d1 = 0) :
    ∃ ε : Lambdaˣ,
      torsion (((E.map (algebraMap Lambda (FractionRing Lambda))).cxB hEF).aug
          ((E.map (algebraMap Lambda (FractionRing Lambda))).f1.mulVec z)
          (Matrix.vecMul lam (E.map (algebraMap Lambda (FractionRing Lambda))).g2) hz' hl').toBased σB =
        algebraMap Lambda (FractionRing Lambda) ε *
          torsion (((E.map (algebraMap Lambda (FractionRing Lambda))).cxA hEF).aug z lam hz hlam).toBased
            σA := by
  obtain ⟨ε, hε⟩ := ZInQ.Contrib.CloudB3E1Torsion.kmCoord_comparison_unit E hE hEF z lam hz hlam σA σB
  refine ⟨ε, ?_⟩
  have h2 : kmCoord ((E.map (algebraMap Lambda (FractionRing Lambda))).cxB hEF)
      ((E.map (algebraMap Lambda (FractionRing Lambda))).f1.mulVec z)
      (Matrix.vecMul lam (E.map (algebraMap Lambda (FractionRing Lambda))).g2) hz' hl' σB =
      algebraMap Lambda (FractionRing Lambda) ε *
        kmCoord ((E.map (algebraMap Lambda (FractionRing Lambda))).cxA hEF) z lam hz hlam σA := hε
  unfold kmCoord at h2
  rw [mul_neg] at h2
  exact neg_inj.mp h2

/-- `iotaO` on `Λ` is the structure map `Λ → Frac 𝒪`. PROVED. -/
theorem iotaO_algebraMap_eq (a : Lambda) :
    iotaO (algebraMap Lambda (FractionRing Lambda) a) = algebraMap Lambda (FractionRing OO) a := by
  rw [ZInQ.Manuscript.RC.Rings.iotaO_algebraMap, IsScalarTower.algebraMap_apply Lambda OO (FractionRing OO)]
  rfl

/-- **Up-to-unit torsion comparison over `Frac 𝒪`**: if two based complexes over `Frac 𝒪` are the
`iotaO`-images of the two augmented sides of `E`, their torsions agree up to a `Λ`-unit. PROVED. -/
theorem torsion_iotaO_upToUnit (E : HEMat Lambda A0 A1 A2 A3 B0 B1 B2 B3) (hE : E.Holds ⊥)
    (hEF : (E.map (algebraMap Lambda (FractionRing Lambda))).Holds ⊥)
    (z : A1 → FractionRing Lambda) (lam : A2 → FractionRing Lambda)
    (hz : (E.map (algebraMap Lambda (FractionRing Lambda))).dA1.mulVec z = 0)
    (hlam : Matrix.vecMul lam (E.map (algebraMap Lambda (FractionRing Lambda))).dA1 = 0)
    (σA : (A0 ⊕ Unit) ⊕ A2 ≃ A1 ⊕ A3 ⊕ Unit) (σB : (B0 ⊕ Unit) ⊕ B2 ≃ B1 ⊕ B3 ⊕ Unit)
    (hz' : ((E.map (algebraMap Lambda (FractionRing Lambda))).cxB hEF).d1.mulVec
      ((E.map (algebraMap Lambda (FractionRing Lambda))).f1.mulVec z) = 0)
    (hl' : Matrix.vecMul (Matrix.vecMul lam (E.map (algebraMap Lambda (FractionRing Lambda))).g2)
      ((E.map (algebraMap Lambda (FractionRing Lambda))).cxB hEF).d1 = 0)
    (Cs : BasedCx (FractionRing OO) ((A0 ⊕ Unit) ⊕ A2) (A1 ⊕ A3 ⊕ Unit))
    (Ct : BasedCx (FractionRing OO) ((B0 ⊕ Unit) ⊕ B2) (B1 ⊕ B3 ⊕ Unit))
    (hS : Cs = ZInQ.Contrib.OneProof.Ms7E3.Coordinate.basedMap
      (((E.map (algebraMap Lambda (FractionRing Lambda))).cxA hEF).aug z lam hz hlam).toBased iotaO)
    (hT : Ct = ZInQ.Contrib.OneProof.Ms7E3.Coordinate.basedMap
      (((E.map (algebraMap Lambda (FractionRing Lambda))).cxB hEF).aug
        ((E.map (algebraMap Lambda (FractionRing Lambda))).f1.mulVec z)
        (Matrix.vecMul lam (E.map (algebraMap Lambda (FractionRing Lambda))).g2) hz' hl').toBased
      iotaO) :
    ∃ ε : Lambdaˣ, torsion Cs σA = algebraMap Lambda (FractionRing OO) ε * torsion Ct σB := by
  obtain ⟨ε, hε⟩ := torsion_aug_upToUnit E hE hEF z lam hz hlam σA σB hz' hl'
  refine ⟨ε⁻¹, ?_⟩
  rw [hS, hT, ZInQ.Contrib.OneProof.Ms7E3.Coordinate.torsion_basedMap_field,
    ZInQ.Contrib.OneProof.Ms7E3.Coordinate.torsion_basedMap_field, hε, map_mul,
    iotaO_algebraMap_eq, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

section Spec

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.Ms7E3 (HomotopyFamilySource modelBased modelOrientation)
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate (endBased endOrientation retainedEnd basedMap)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite} {N : Type} [Fintype N] [DecidableEq N]

/-- **RelV-END, generic, up to a unit** (coordinate form): the clearing coordinate of a family
source at `x` is a `Λ`-unit times the END-based coordinate of `L`, given a four-term homotopy
equivalence `E` over `Λ`, exact at the limit, whose `iotaO`-images of its augmented sides are the
model-based and END-based complexes. PROVED. -/
theorem specCoord_upToUnit (src : HomotopyFamilySource F.b N)
    (L : CommonCoordinateLimitSTE C D F x U hU)
    (E : HEMat Lambda (Fin src.m0) ((Fin src.m0 ⊕ Unit ⊕ Fin src.m1) ⊕ N)
      ((Fin src.m1 ⊕ Unit ⊕ Fin src.m2) ⊕ N) (Fin src.m2) (Fin L.m0)
      (cD1 L.m0 L.m1 L.ps.length) (cD2 L.m1 L.m2 L.ps.length) (Fin L.m2))
    (hE : E.Holds ⊥) (hEF : (E.map (algebraMap Lambda (FractionRing Lambda))).Holds ⊥)
    (z : ((Fin src.m0 ⊕ Unit ⊕ Fin src.m1) ⊕ N) → FractionRing Lambda)
    (lam : ((Fin src.m1 ⊕ Unit ⊕ Fin src.m2) ⊕ N) → FractionRing Lambda)
    (hz : (E.map (algebraMap Lambda (FractionRing Lambda))).dA1.mulVec z = 0)
    (hlam : Matrix.vecMul lam (E.map (algebraMap Lambda (FractionRing Lambda))).dA1 = 0)
    (hz' : ((E.map (algebraMap Lambda (FractionRing Lambda))).cxB hEF).d1.mulVec
      ((E.map (algebraMap Lambda (FractionRing Lambda))).f1.mulVec z) = 0)
    (hl' : Matrix.vecMul (Matrix.vecMul lam (E.map (algebraMap Lambda (FractionRing Lambda))).g2)
      ((E.map (algebraMap Lambda (FractionRing Lambda))).cxB hEF).d1 = 0)
    (hS : modelBased src.models U hU x = basedMap
      (((E.map (algebraMap Lambda (FractionRing Lambda))).cxA hEF).aug z lam hz hlam).toBased iotaO)
    (hT : endBased L = basedMap
      (((E.map (algebraMap Lambda (FractionRing Lambda))).cxB hEF).aug
        ((E.map (algebraMap Lambda (FractionRing Lambda))).f1.mulVec z)
        (Matrix.vecMul lam (E.map (algebraMap Lambda (FractionRing Lambda))).g2) hz' hl').toBased
      iotaO) :
    ∃ ε : Lambdaˣ, ZInQ.Contrib.OneProof.MsRetarget.specCoord src.models U hU x =
      algebraMap Lambda (FractionRing OO) ε * iotaO (retainedEnd L) := by
  obtain ⟨ε, hε⟩ := torsion_iotaO_upToUnit E hE hEF z lam hz hlam (modelOrientation src.models)
    (endOrientation L) hz' hl' (modelBased src.models U hU x) (endBased L) hS hT
  refine ⟨ε, ?_⟩
  have h1 : ZInQ.Contrib.OneProof.MsRetarget.specCoord src.models U hU x =
      -torsion (modelBased src.models U hU x) (modelOrientation src.models) := rfl
  rw [h1, ZInQ.Contrib.OneProof.Ms7E3.Coordinate.endBased_torsion, mul_neg]
  exact congrArg Neg.neg hε

end Spec

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelEnd
