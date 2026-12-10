import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.FamilyCoordinate
import ZInQKernel.Contrib.OneProof.Ms4Final.Addr.TExp
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate5

/-!
# Expand the corrected family coordinate at the centre

Lemma 8.10 (`diophantine_zq.tex`, lines 4151–4156 and 4228–4231) specializes
the product of the family coordinate and the correction. Where the primitive
coordinate admits a `t`-expansion, the product's expansion is the primitive
expansion times the image of the same `Λ`-unit. This preserves the central
valuation and central vanishing.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8.FamilyCoordinate

open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms4Final (tExpOr tExpOr_eq)
open ZInQ.Contrib.OneProof.MsFamilySelmer (FamModels)

variable (ℓ : ℕ) (F : Family) (M : FamModels F.b) (U : Ultrafilter ℕ)
  (hU : (U : Filter ℕ) ≤ cofinite) (x : Addr F.b)

/-- The corrected expansion can be chosen from the family fraction as soon as
the primitive expansion and the constituent unit identity are available. -/
theorem correctedChoice_of_primitive {prim : FractionRing Lambda} {up : PowerSeries ℚ_[2]}
    (hp : IsTExpansion prim up) (ε : Lambdaˣ)
    (hu : correctedFraction ℓ F M U hU x = lamToF (ε : Lambda) * prim)
    (fallback : PowerSeries ℚ_[2]) :
    let u := correctedFraction ℓ F M U hU x
    let ut := tExpOr u fallback
    IsTExpansion u ut ∧ ut = lamIncl (ε : Lambda) * up ∧
      v2 (central ut) = v2 (central up) ∧ (central ut = 0 ↔ central up = 0) := by
  dsimp only
  have ht : IsTExpansion (correctedFraction ℓ F M U hU x) (lamIncl (ε : Lambda) * up) := by
    rw [hu]
    exact (isTExpansion_algebraMap (ε : Lambda)).mul hp
  rw [tExpOr_eq fallback ht]
  refine ⟨ht, rfl, v2_central_lamUnit_mul ⟨ε, rfl⟩, ?_⟩
  have hε : PowerSeries.constantCoeff (lamIncl (ε : Lambda)) ≠ 0 :=
    ((ε.isUnit.map lamIncl).map PowerSeries.constantCoeff).ne_zero
  simp only [central, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    mul_eq_zero, hε, false_or]

end ZInQ.Contrib.OneProof.Ms7Mx.S8.FamilyCoordinate
