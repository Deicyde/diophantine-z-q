import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.FamilyCoordinate
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CoreV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.UnitV

/-!
# The family coordinate at chain and empty-chain addresses

Lemma 8.10 (`diophantine_zq.tex`, lines 4142–4194) compares the corrected family
coordinate with the primitive one. At a chain address the constituent argument
incorporates the determinant-basis unit of the relaxed comparison. At an
empty-chain address the determinant models must agree in the chosen basis.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Manuscript.RC.Rings (iotaO)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms7Mx.S8.FamilyCoordinate

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}

namespace ChainData

variable (V : ChainData C F x U hU) (M : FamModels F.b)

/-- The determinant-basis comparison at the relaxed end and the constituent chain
give the unit identity of Lemma 8.10 for the specialized family coordinate. -/
theorem familyCoordinate_unit
    (hrel : ∃ ε : Lambdaˣ, specCoord M U hU x =
      algebraMap Lambda (FractionRing OO) (ε : Lambda) * iotaO (V.vals V.ps.length)) :
    ∃ ε : Lambdaˣ, correctedFraction ℓ F M U hU x = lamToF (ε : Lambda) * V.uPrim := by
  obtain ⟨ε, hε⟩ := hrel
  obtain ⟨δ, hδ⟩ := V.exists_unit_end
  exact ⟨ε * δ, correctedFraction_eq_unit_mul_primitive ℓ F M U hU x
    (V.vals V.ps.length) V.uPrim ε δ hε hδ⟩

/-- The expansion of the corrected family coordinate supplies the chain view's
corrected pin using the determinant-basis comparison at the relaxed end. -/
def toView_of_familyExpansion (hp : IsTExpansion V.uPrim (D.uPrim F x))
    (ht : IsTExpansion (correctedFraction ℓ F M U hU x) (D.uTilde F x))
    (hrel : ∃ ε : Lambdaˣ, specCoord M U hU x =
      algebraMap Lambda (FractionRing OO) (ε : Lambda) * iotaO (V.vals V.ps.length)) :
    ChainView C D F x U hU :=
  { V with
    hprim := hp
    htildeE := by
      obtain ⟨ε, hε⟩ := hrel
      exact ⟨ε, correctedFraction_eq_unit_mul_relaxed ℓ F M U hU x _ ε hε ▸ ht⟩ }

end ChainData

/-- For an empty-chain view the comparison uses the same primitive basis. The
correction is one, so the family expansion supplies the exact corrected pin. -/
def NoChainCoreV.toView_of_familyExpansion (N : NoChainCoreV C F x U hU) (M : FamModels F.b)
    (hp : IsTExpansion N.uP (D.uPrim F x))
    (ht : IsTExpansion (correctedFraction ℓ F M U hU x) (D.uTilde F x))
    (hrel : specCoord M U hU x = iotaO N.uP) : View C D F x U hU := by
  refine N.toView hp ?_
  rw [N.uT_eq_uP, ← correctedFraction_eq_primitive_of_unusedAt_eq_empty
    ℓ F M U hU x N.uP N.hU0 hrel]
  exact ht

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
