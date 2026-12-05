import ZInQKernel.Contrib.OneProof.RC.Skeleton.Setup

/-!
# The central specialization valuation at `t = 0` (a named statement)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 4041–4080).

* `CentralSpecValAt zK wK DW u` (definition, `Prop`): the constant term `u(0)` is nonzero and
  `v₂ det D_W(0) + v₂ u(0) = v₂ (z_K(0) · w_K(0))` in `WithTop ℤ`, for a one-term Kummer model
  `(z_K, w_K)` over `ℚ₂[[t]]`, a quotient block `D_W` and a `t`-expansion `u`.

With `u(0) ≠ 0` the identity is `v₂ u(0) = v₂ (z_K(0) w_K(0)) − v₂ det D_W(0)`. It is the
valuation form of the central model's scalar identity `det D_W(0) · u(0) = z_K(0) w_K(0)` (up to a
unit) for the Kummer differential `D_K = (0)`.

Kind: definition. This file imports only the definitions of `central` and `v₂`.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalB.HPc

/-- The central specialization valuation at `t = 0`: `u(0) ≠ 0` and
`v₂ det D_W(0) + v₂ u(0) = v₂ (z_K(0) · w_K(0))`. Definition (Prop). -/
def CentralSpecValAt {κ : Type} [Fintype κ] [DecidableEq κ]
    (zK wK : Fin 1 → PowerSeries ℚ_[2]) (DW : Matrix κ κ (PowerSeries ℚ_[2]))
    (u : PowerSeries ℚ_[2]) : Prop :=
  ZInQ.Manuscript.RC.central u ≠ 0 ∧
    ZInQ.Manuscript.RC.v2 (ZInQ.Manuscript.RC.central DW.det) +
        ZInQ.Manuscript.RC.v2 (ZInQ.Manuscript.RC.central u) =
      ZInQ.Manuscript.RC.v2 (ZInQ.Manuscript.RC.central (zK 0) * ZInQ.Manuscript.RC.central (wK 0))

end ZInQ.Contrib.OneProof.Ms7Mx.CalB.HPc
