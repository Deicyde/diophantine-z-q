import ZInQKernel.Contrib.OneProof.BuzzardFrameRepTorsor5.Defs

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LeafQM LeafQM.AV
open scoped CategoryTheory.Obj

/-!
# A false elliptic curve over a field as an abelian variety

`Y3Buzzard.MilneDischarge.fecAbVar B` packages a false elliptic curve `B` over `Spec k` (the
structure `Y3Buzzard.FEC`) as a `PkgI3.AbVar k`: the underlying `k`-scheme is `B.F`, the group
law is `B.grp`, properness is `B.proper`, smoothness comes from `B.smooth` (smooth of relative
dimension 2), and geometric integrality from geometric connectedness and smoothness by the
compiled `SGRSplit.smoothGeomConnIntegral`. Nothing is assumed.
-/

namespace Y3Buzzard.MilneDischarge

attribute [local instance] FEC.grp

/-- The abelian variety underlying a false elliptic curve over a field (modelled on
`PkgI3.AbVar.baseChange`): `X := B.F` with the group law `B.grp`, `B.proper`, smoothness from
`B.smooth`, and geometric integrality by `SGRSplit.smoothGeomConnIntegral` from `B.geomConn`. -/
def fecAbVar {k : Type} [Field k] (B : FEC (Spec (CommRingCat.of k))) : PkgI3.AbVar k :=
  haveI := B.smooth
  haveI : Smooth B.F.hom := SmoothOfRelativeDimension.smooth 2 _
  haveI := B.proper
  haveI : GeometricallyIntegral B.F.hom :=
    SGRSplit.smoothGeomConnIntegral k _ B.F.hom (SmoothOfRelativeDimension.smooth 2 _) B.geomConn
  { X := B.F, grp := B.grp }

theorem fecAbVar_X {k : Type} [Field k] (B : FEC (Spec (CommRingCat.of k))) :
    (fecAbVar B).X = B.F := rfl

end Y3Buzzard.MilneDischarge
