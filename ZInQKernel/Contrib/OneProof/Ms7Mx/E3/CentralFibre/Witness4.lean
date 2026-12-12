import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeFromHE

/-!
# Central fibre lane: non-vacuity witness for `ConeHEquiv.ofHomotopyEquiv` (rule 7)

Over the stage-`0` ring `ZMod (2 ^ 0) = ZMod 1` (the `s = 0` slot of every stage stack), for any
block complex `B` and the zero chain map, all hypotheses of `ConeHEquiv.ofHomotopyEquiv` are
discharged with `Dc := mcone f`, `e := HomotopyEquiv.refl`, `Q := Unit`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)

/-- The zero chain map. -/
def zeroGHom {R : Type} [CommRing R] (A B : GCx R) : GHom A B where
  f _ _ _ := 0
  comm _ _ _ _ _ _ _ _ x := by simp

/-- **NV witness**: `ofHomotopyEquiv` fires (stage-`0` ring, zero map, `Dc` the cone itself). -/
def nv_ofHomotopyEquiv (B : BlockComplex (ZMod (2 ^ 0))) :
    ConeHEquiv (ZMod (2 ^ 0)) Unit B.d0 B.d1 B.d2 B.d0 B.d1 B.d2 :=
  haveI : Subsingleton (ZMod (2 ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
  haveI := Module.subsingleton (ZMod (2 ^ 0)) ((mcone (zeroGHom B.toGCx B.toGCx)).X 1)
  haveI := Module.subsingleton (ZMod (2 ^ 0)) ((mcone (zeroGHom B.toGCx B.toGCx)).X 2)
  haveI := Module.subsingleton (ZMod (2 ^ 0)) (Unit → ZMod (2 ^ 0))
  ConeHEquiv.ofHomotopyEquiv (zeroGHom B.toGCx B.toGCx) (qd := 0)
    (eD1 := LinearEquiv.ofSubsingleton _ _) (eD2 := LinearEquiv.ofSubsingleton _ _)
    (HomotopyEquiv.refl _)
    (Module.subsingleton (ZMod (2 ^ 0)) _) (Module.subsingleton (ZMod (2 ^ 0)) _)
    (fun _ => Subsingleton.elim _ _)

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
