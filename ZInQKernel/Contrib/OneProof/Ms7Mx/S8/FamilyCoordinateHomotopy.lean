import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.FamilyCoordinateViews
import ZInQKernel.Contrib.CloudB3E1Torsion.KmLamUnit
import ZInQKernel.Contrib.OneProof.RC.Wiring.KmCoordBilinear

/-!
# Compare the family model with the class-level chain

In Lemma 8.10 (`diophantine_zq.tex`, lines 4157–4194) the relaxed class and its
paired functional are transported on cohomology. The class can change by a
boundary and the functional by a coboundary. An integral homotopy equivalence
between the specialized family model and the class-level chain end therefore
gives the required comparison up to a `Λ`-unit.

For the arithmetic application, the stagewise complex comparison
`specFlatHomPx_bijective` (PR #549, ec68c6081) compares the underlying
cochains. The application here requires the induced homotopy equivalence
from the specialized retained family model to the full-support constituent
model. Its limit must identify the two displayed differentials. The forward
map in degree one must carry the retained norm class, and the backward map
in degree two must pull back the retained paired functional, in cohomology.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.ChainData

open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Manuscript.RC.Rings (iotaO iotaO_algebraMap)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.Torsion (kmCoord)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (FullPreComplex σBlock)
open ZInQ.Contrib.CloudB3E1Torsion (kmCoord_comparison_unit)
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms7E3 (modelOrientation)
open ZInQ.Contrib.OneProof.Ms7Mx.S8.FamilyCoordinate (relaxedFraction iotaO_relaxedFraction)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {F : Family}
  {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
  (V : ChainData C F x U hU) (M : FamModels F.b)

/-- Integral homotopy comparison, and agreement of the class and functional in
cohomology, give the relaxed comparison used to construct the chain view. -/
theorem relaxedComparison_of_homotopy
    (E : HEMat Lambda (Fin M.m0) ((Fin M.m0 ⊕ Unit ⊕ Fin M.m1) ⊕ M.N)
      ((Fin M.m1 ⊕ Unit ⊕ Fin M.m2) ⊕ M.N) (Fin M.m2)
      (Fin V.m0) (cD1 V.m0 V.m1 V.ps.length) (cD2 V.m1 V.m2 V.ps.length) (Fin V.m2))
    (hE : E.Holds ⊥) (hEF : (E.map lamToF).Holds ⊥)
    (hA : (E.map lamToF).cxA hEF = (((specModels M x).limit (ulimA U hU)).map lamToF).toFour)
    (hB : (E.map lamToF).cxB hEF = (V.chain.blockAt V.holds V.ps.length le_rfl).toFour)
    (w : Fin V.m0 → FractionRing Lambda) (μ : Fin V.m2 → FractionRing Lambda)
    (hz : V.chain.zP V.ps.length =
      (E.map lamToF).f1 *ᵥ (lamToF ∘ (specModels M x).limitCycle (ulimA U hU)) +
        (V.chain.blockAt V.holds V.ps.length le_rfl).toFour.d0 *ᵥ w)
    (hl : V.chain.lP V.ps.length =
      ((lamToF ∘ (specModels M x).limitRow (ulimA U hU)) ᵥ* (E.map lamToF).g2) +
        μ ᵥ* (V.chain.blockAt V.holds V.ps.length le_rfl).toFour.d2) :
    ∃ ε : Lambdaˣ, specCoord M U hU x =
      algebraMap Lambda (FractionRing OO) (ε : Lambda) * iotaO (V.vals V.ps.length) := by
  let EF := E.map lamToF
  let A := (specModels M x).limit (ulimA U hU)
  let zA := lamToF ∘ (specModels M x).limitCycle (ulimA U hU)
  let lA := lamToF ∘ (specModels M x).limitRow (ulimA U hU)
  let B := (V.chain.blockAt V.holds V.ps.length le_rfl).toFour
  let σB := σBlock V.m0 (V.m1 + 4 * V.ps.length) V.m2
  have hza := FullPreComplex.map_hz A lamToF ((specModels M x).limit_hz (ulimA U hU))
  have hla := FullPreComplex.map_hlam A lamToF ((specModels M x).limit_hlam (ulimA U hU))
  have hzA : EF.dA1 *ᵥ zA = 0 := by
    change (EF.cxA hEF).d1 *ᵥ zA = 0
    rw [hA]
    exact hza
  have hlA : lA ᵥ* EF.dA1 = 0 := by
    change lA ᵥ* (EF.cxA hEF).d1 = 0
    rw [hA]
    exact hla
  obtain ⟨ε, hε⟩ := kmCoord_comparison_unit E hE hEF zA lA hzA hlA (modelOrientation M) σB
  have hleft : kmCoord (EF.cxA hEF) zA lA hzA hlA (modelOrientation M) =
      relaxedFraction M U hU x :=
    kmCoord_congr_cx hA zA lA hzA hlA hza hla (modelOrientation M)
  have hright : EF.retainedKm hEF hzA hlA σB = V.vals V.ps.length := by
    have hzB : B.d1 *ᵥ (EF.f1 *ᵥ zA) = 0 := by
      rw [← hB]
      exact EF.transport_cycle hEF hzA
    have hlB : (lA ᵥ* EF.g2) ᵥ* B.d1 = 0 := by
      rw [← hB]
      exact EF.transport_closed hEF hlA
    have hvals := V.chain.vPrim_eq_chainV V.holds V.ps.length le_rfl
    rw [chainSign_eq_one, Units.val_one, Int.cast_one, one_mul] at hvals
    rw [V.vals_eq, ← hvals]
    unfold HEMat.retainedKm ChainMat.vPrim
    refine (kmCoord_congr_cx hB _ _ _ _ hzB hlB _).trans ?_
    symm
    exact (kmCoord_congr B _ (cycle_add_boundary B hzB w) _
      (closed_add_coboundary B hlB μ) hz hl σB).trans
      ((kmCoord_add_coboundary B (cycle_add_boundary B hzB w) hlB σB μ).trans
        (kmCoord_add_boundary B hzB hlB σB w))
  rw [hleft, hright] at hε
  refine ⟨ε⁻¹, ?_⟩
  calc
    specCoord M U hU x = iotaO (relaxedFraction M U hU x) :=
      (iotaO_relaxedFraction M U hU x).symm
    _ = iotaO (lamToF (↑(ε⁻¹) : Lambda) * V.vals V.ps.length) := by
      apply congrArg iotaO
      rw [hε, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    _ = _ := (iotaO.map_mul _ _).trans
      (congrArg (fun a => a * iotaO (V.vals V.ps.length))
        ((iotaO_algebraMap (↑(ε⁻¹) : Lambda)).trans
          (IsScalarTower.algebraMap_apply Lambda OO (FractionRing OO) _).symm))

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.ChainData
