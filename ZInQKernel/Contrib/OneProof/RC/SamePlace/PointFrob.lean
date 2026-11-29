import ZInQKernel.Contrib.OneProof.RC.SamePlace.PointForm
import ZInQKernel.Contrib.OneProof.RC.SamePlace.FrobeniusTwist
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric7.Y0Points

/-! # `point_frob` for the same-place point map (rc-same-place2, item 4, D3)

For `K` algebraically closed of characteristic `p` with `Algebra (ZMod p) K`, the point map
`SamePlace.point h₅ htame h₂ K` of rc-same-place1 intertwines the Frobenius twist
`frobTwistSS p` on supersingular pair classes with precomposition by `residueFrob p K`
(the `point_frob` field of `GoodRowWire.SamePlaceData`). Route (the lead's ruling R-E):

* `frobTwist_eq_pairClassesMap`: rc-same-place1's `frobTwist p` is rc-model-generic7's
  `ModelGeneric7.pairClassesMap (frobenius K p) N` (both send the class of `A` to the class of
  `(A.equation.map σ, A.subgroup.map (Point.mapAlong σ))`; `Quot.ind` and `rfl`);
* `point_frob`: `pointForm` is an equivalence; `pointForm_residueFrob` turns precomposition with
  `residueFrob` into postcomposition with `frobAlg p K`; then `Pinned.Y0LevelPoints` (an
  equivalence) and generic7's naturality `ModelGeneric7.Y0LevelPoints_comp` at `σ := frobAlg p K`,
  with `frobAlg_toRingHom`. The `LocalIntegers p`-structure of `K` is `SamePlace.resAlgebra p K`.

No GLUE or ELLIOT input. The `frobTwist`/`pairClassesMap` duplicate is accepted; this file proves
the identification.

Provenance: on the spot (c). The manuscript's printed reasons are the Frobenius sign of `λ_M` and
that the parametrization is defined over `ℚ` (tex 8476–8479, 8489–8490, 9347–9353); the naturality
of the moduli identification under field automorphisms is not printed (generic7 proves it). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open AlgebraicGeometry CategoryTheory
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels

namespace ZInQ.Manuscript.RC.SamePlace

open PMQuotient (residueSource residueFrob)

section Twist

variable {K : Type} [Field K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

/-- **The Frobenius twist is generic7's `pairClassesMap` along `frobenius K p`.** -/
theorem frobTwist_eq_pairClassesMap (N : ℕ) :
    (frobTwist p : PairClasses K N → PairClasses K N) =
      ModelGeneric7.pairClassesMap (frobenius K p) N := by
  funext x
  induction x using Quot.ind with
  | _ A => rfl

end Twist

variable {p N : ℕ} [Fact p.Prime] [NeZero N] (h₅ : 5 ≤ p) (htame : ¬ p ∣ N * N.totient)
  (h₂ : 2 ≤ N) {K : Type} [Field K] [Algebra (ZMod p) K] [CharP K p] [DecidableEq K]
  [IsAlgClosed K]

attribute [local instance] resAlgebra

/-- **`point_frob`**: `point (frobTwistSS p x) = residueFrob p K ≫ point x`. -/
theorem point_frob (x : ssPoint K p N) :
    point h₅ htame h₂ K (frobTwistSS p x) = residueFrob p K ≫ point h₅ htame h₂ K x := by
  apply (pointForm h₅ htame h₂ K).injective
  rw [pointForm_residueFrob, pointForm_point, pointForm_point]
  apply (Pinned.Y0LevelPoints h₅ htame h₂).injective
  rw [ModelGeneric7.Y0LevelPoints_comp h₅ htame h₂ (frobAlg p K), Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, frobAlg_toRingHom, frobTwistSS_val, frobTwist_eq_pairClassesMap]

end ZInQ.Manuscript.RC.SamePlace

#print axioms ZInQ.Manuscript.RC.SamePlace.frobTwist_eq_pairClassesMap
#print axioms ZInQ.Manuscript.RC.SamePlace.point_frob
