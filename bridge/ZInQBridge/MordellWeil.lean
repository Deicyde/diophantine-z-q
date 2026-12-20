import Mathlib
import ZInQBridge.TauCetiMW.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

/-!
# The Mordell–Weil theorem over `ℚ`

`ZInQ.Bridge.fg_point_rat`: the group of rational points of an elliptic curve over `ℚ` is finitely
generated. This is Tau Ceti's `WeierstrassCurve.Affine.fg_point_of_numberField` at `F = ℚ`.
-/

namespace ZInQ.Bridge

/-- **Mordell's theorem**: `E(ℚ)` is finitely generated. -/
theorem fg_point_rat (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    AddGroup.FG E.toAffine.Point :=
  WeierstrassCurve.Affine.fg_point_of_numberField (W := E.toAffine)

end ZInQ.Bridge
