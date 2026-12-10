import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.E3S8

/-!
# The corrected coordinate from one family source

Specialize the same staged family models, cycle and closed functional at every sign
character. Their Knudsen–Mumford coordinate lies in `Frac Λ`. Multiplication by the
character value of the universal correction gives the corrected coordinate used by
Lemma 8.10 and Proposition 9.8 (`diophantine_zq.tex`, lines 4142–4231 and 5603–5627).

Base change to `Frac 𝒪` agrees with the coordinate computed by clearing, including
when the augmented complex is not contractible. The comparison of the specialized
family's classes, functionals and bases with the constituent models is a separate step.

The matrix argument for base change uses the augmented based-complex comparison
from `SlotView/RelEnd/Limit.lean` at 1bfc3cefd (Jack McCarthy, PR #535).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8.FamilyCoordinate

open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (Lam OO evK sgnChar)
open ZInQ.Manuscript.RC.Rings (iotaO iotaO_algebraMap)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf (etaOf)
open ZInQ.Contrib.OneProof.GenuineSelmer (vqG evK_etaOf_vqG)
open ZInQ.Contrib.OneProof.Ms5Final (etaF_eq_one_of_unusedAt_eq_empty)
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms7E3 (modelBased modelOrientation modelBased_coordinate)
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate (basedMap torsion_basedMap_field)

private theorem iotaO_lamToF (a : Lambda) :
    iotaO (lamToF a) = algebraMap Lambda (FractionRing OO) a :=
  (iotaO_algebraMap a).trans (IsScalarTower.algebraMap_apply Lambda OO (FractionRing OO) a).symm

section Fraction

variable {b : ℕ} (M : FamModels b) (U : Ultrafilter ℕ)
  (hU : (U : Filter ℕ) ≤ cofinite) (x : Addr b)

private def specializedBased {R : Type} [CommRing R] (φ : Lam →+* R) :
    BasedCx R
      ((Fin M.m0 ⊕ Unit) ⊕ ((Fin M.m1 ⊕ Unit ⊕ Fin M.m2) ⊕ M.N))
      (((Fin M.m0 ⊕ Unit ⊕ Fin M.m1) ⊕ M.N) ⊕ (Fin M.m2 ⊕ Unit)) :=
  let C := (specModels M x).limit (ulimA U hU)
  ((C.map φ).toFour.aug
    (φ ∘ (specModels M x).limitCycle (ulimA U hU))
    (φ ∘ (specModels M x).limitRow (ulimA U hU))
    (FullPreComplex.map_hz C φ ((specModels M x).limit_hz (ulimA U hU)))
    (FullPreComplex.map_hlam C φ ((specModels M x).limit_hlam (ulimA U hU)))).toBased

private theorem specializedBased_map {R S : Type} [CommRing R] [CommRing S]
    (φ : Lam →+* R) (ψ : R →+* S) :
    basedMap (specializedBased M U hU x φ) ψ =
      specializedBased M U hU x (ψ.comp φ) := by
  refine ZInQ.Contrib.CloudB3E1Torsion.BasedCx.ext' rfl rfl ?_ ?_
  · ext i j
    rcases i with i | i <;> rcases j with j | j
    · rcases i with i | i <;> rcases j with j | j <;> rfl
    · exact map_zero ψ
    · exact map_zero ψ
    · rcases i with i | i <;> rcases j with j | j <;> rfl
  · ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact map_zero ψ
    · exact map_zero ψ
    · rcases i with i | i <;> rcases j with j | j <;> rfl
    · exact map_zero ψ

/-- The relaxed coordinate at a sign character, computed from the original family model
with its specialized cycle and functional, in the ordinary fraction field. -/
def relaxedFraction : FractionRing Lambda :=
  -torsion (specializedBased M U hU x (algebraMap Lam (FractionRing Lambda)))
    (modelOrientation M)

/-- Extending scalars takes the relaxed fraction of the common source to the precise
coordinate that the clearing proof computes. -/
theorem iotaO_relaxedFraction : iotaO (relaxedFraction M U hU x) = specCoord M U hU x := by
  have hφ : iotaO.comp (algebraMap Lam (FractionRing Lambda)) = algebraMap Lam (FractionRing OO) :=
    RingHom.ext iotaO_lamToF
  have hB :
      basedMap (specializedBased M U hU x (algebraMap Lam (FractionRing Lambda))) iotaO =
        modelBased M U hU x := by
    have h := specializedBased_map M U hU x (algebraMap Lam (FractionRing Lambda)) iotaO
    rw [hφ] at h
    exact h
  rw [relaxedFraction, map_neg, ← torsion_basedMap_field, hB, modelBased_coordinate]

end Fraction

section Corrected

variable (ℓ : ℕ) (F : Family) (M : FamModels F.b) (U : Ultrafilter ℕ)
  (hU : (U : Filter ℕ) ≤ cofinite) (x : Addr F.b)

/-- The value of the corrected family coordinate. Only the product of the universal
correction and the relaxed coordinate will be expanded at `t = 0`. -/
def correctedFraction : FractionRing Lambda :=
  etaF ℓ F x * relaxedFraction M U hU x

/-- The corrected fraction uses the same universal correction and the same family
source as determinant clearing. -/
theorem iotaO_correctedFraction (hodd : ∀ q ∈ F.Q, Odd q) :
    iotaO (correctedFraction ℓ F M U hU x) =
      evK (sgnChar x) (etaOf F (vqG ℓ F)) * specCoord M U hU x := by
  rw [correctedFraction, map_mul, iotaO_relaxedFraction, evK_etaOf_vqG ℓ F hodd x]

/-- A determinant-basis comparison in `Frac 𝒪` transports the corrected coordinate
with the same `Λ`-unit. -/
theorem correctedFraction_eq_unit_mul_relaxed (rel : FractionRing Lambda) (ε : Lambdaˣ)
    (hrel : specCoord M U hU x =
      algebraMap Lambda (FractionRing OO) (ε : Lambda) * iotaO rel) :
    correctedFraction ℓ F M U hU x = lamToF (ε : Lambda) * (etaF ℓ F x * rel) := by
  have h : relaxedFraction M U hU x = lamToF (ε : Lambda) * rel := by
    apply iotaO.injective
    rw [iotaO_relaxedFraction, map_mul, iotaO_lamToF]
    exact hrel
  rw [correctedFraction, h]
  ring

/-- The constituent identity (4.7) transfers from the relaxed end to the family value.
Here `ε` is the determinant-basis unit from the family comparison and `δ` is the
unit from the unused-prime chain of the constituent. -/
theorem correctedFraction_eq_unit_mul_primitive (rel prim : FractionRing Lambda) (ε δ : Lambdaˣ)
    (hrel : specCoord M U hU x =
      algebraMap Lambda (FractionRing OO) (ε : Lambda) * iotaO rel)
    (hprim : etaF ℓ F x * rel = lamToF (δ : Lambda) * prim) :
    correctedFraction ℓ F M U hU x = lamToF (↑(ε * δ) : Lambda) * prim := by
  rw [correctedFraction_eq_unit_mul_relaxed ℓ F M U hU x rel ε hrel,
    hprim, Units.val_mul, map_mul, mul_assoc]

/-- At an address with an empty unused-prime chain the correction is the identity.
The exact comparison with the primitive model therefore gives the unit-one equality. -/
theorem correctedFraction_eq_primitive_of_unusedAt_eq_empty (prim : FractionRing Lambda)
    (h0 : unusedAt F x = ∅) (hrel : specCoord M U hU x = iotaO prim) :
    correctedFraction ℓ F M U hU x = prim := by
  have h := iotaO.injective ((iotaO_relaxedFraction M U hU x).trans hrel)
  rw [correctedFraction, h, etaF_eq_one_of_unusedAt_eq_empty h0, one_mul]

end Corrected

end ZInQ.Contrib.OneProof.Ms7Mx.S8.FamilyCoordinate

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8.StageSeedE3S8

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (evK sgnChar)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate
  (iotaO_representedFraction representedFraction_isTExpansion)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (GenuineSelmerPackageV2)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {pkg : GenuineSelmerPackageV2 W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}

/-- When the base datum takes its corrected expansions from the family source, those
expansions supply the determinant-clearing identity directly. The statement only uses
the expansion at characters where the Smith determinant is nonzero, since the two
sides of the cleared equation vanish elsewhere. -/
def toStageFixed_of_familyExpansion (X : StageSeedE3S8 pkg hF dK hK cE tK)
    (hp : ∀ x : Addr F.b, evK (sgnChar x) X.Δ ≠ 0 →
      IsTExpansion (FamilyCoordinate.correctedFraction ℓ F X.src.models
        (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU x) (W.toRCData.uTilde F x)) :
    StageFixedE3S8 pkg hF dK hK cE tK where
  toStageSeedE3S8 := X
  hco := by
    intro e g hrep x hΔ
    have hodd : ∀ q ∈ F.Q, Odd q := fun q hq => ms6_below_oddS8 pkg hF x ⟨q, hq⟩
    rw [← iotaO_representedFraction,
      (representedFraction_isTExpansion hrep x).unique_left (hp x hΔ)]
    exact FamilyCoordinate.iotaO_correctedFraction ℓ F X.src.models
      (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU x hodd

end ZInQ.Contrib.OneProof.Ms7Mx.S8.StageSeedE3S8
