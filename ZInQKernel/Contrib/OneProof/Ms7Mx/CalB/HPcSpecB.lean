import ZInQKernel.Contrib.OneProof.RC.Skeleton.Setup
import ZInQKernel.Contrib.OneProof.RC.Wiring.Uniform
import ZInQKernel.Contrib.OneProof.RC.Wiring.Central

/-!
# The per-slot primitive valuation at `t = 0` (a named statement, hPc-B B1(ii))

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 4041–4080), the
valuation of the slot's constant term in the primitive form of the central calibration.

* `SlotPrimValAt uP j vL vm gA sA vN ω` (definition, `Prop`): every `t`-expansion `u` of the slot
  coordinate `uP` has `v₂ u(0) = primValuation j vL vm gA sA vN ω` (a finite value, so `u(0) ≠ 0`).

The B3 bridge composes it with the cal-side length gap and Kummer valuation to `CentralSpecValAt`;
this file imports only the definitions of `central`, `v₂`, `IsTExpansion` and `primValuation`.

Kind: definition.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalB.HPc

/-- **The per-slot primitive valuation at `t = 0`**: every `t`-expansion `u` of `uP` has
`v₂ u(0) = primValuation j vL vm gA sA vN ω`. Definition (Prop). -/
def SlotPrimValAt (uP : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda)
    (j vL vm gA sA vN ω : ℤ) : Prop :=
  ∀ u : PowerSeries ℚ_[2], ZInQ.Manuscript.RC.Wiring.IsTExpansion uP u →
    ZInQ.Manuscript.RC.v2 (ZInQ.Manuscript.RC.central u) =
      ((ZInQ.Manuscript.RC.Wiring.primValuation j vL vm gA sA vN ω : ℤ) : WithTop ℤ)

end ZInQ.Contrib.OneProof.Ms7Mx.CalB.HPc
