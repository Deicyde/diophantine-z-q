import ZInQKernel.Contrib.OneProof.Y3MilneDischarge.Rem84
import ZInQKernel.Contrib.OneProof.BuzzardFrameRepTorsor5.IotaInjective

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits

/-!
# Injectivity of the quaternionic action, with Milne's count proved

`Y3Buzzard.iota_injective_of_nonempty`: `Y3Buzzard.iota_injective` with its hypothesis
`MilneRem84` discharged by `Y3Buzzard.milneRem84_proof`.
-/

namespace Y3Buzzard

/-- Over a nonempty `Z[1/30]`-scheme the action `ι : O → End(A)` of a false elliptic curve is
injective (`iota_injective` with `milneRem84_proof`). -/
theorem iota_injective_of_nonempty (S : Over Z30Base) (A : FEC S.left) [Nonempty S.left] :
    Function.Injective A.iota :=
  iota_injective milneRem84_proof S A

end Y3Buzzard
