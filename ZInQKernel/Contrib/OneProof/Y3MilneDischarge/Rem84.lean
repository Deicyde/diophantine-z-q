import ZInQKernel.Contrib.OneProof.Y3MilneDischarge.AbVarBridge

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LeafQM LeafQM.AV
open scoped CategoryTheory.Obj
open Y3Buzzard.MilneDischarge

/-!
# Milne's count of torsion points on a geometric fibre of a false elliptic curve

`Y3Buzzard.milneRem84_proof : Y3Buzzard.MilneRem84`. The geometric fibre `A.pullback s` is an
abelian variety of dimension 2 (`fecAbVar`, and the dimension of a smooth scheme of relative
dimension 2), so the compiled torsion count `ZInQ.Contrib.CloudB3W16Torsion.card_torsion` gives
`n ^ 4` points of order dividing `n`; the points of the fibre are the points of `A` over `s` by
the cartesian square of `FEC.pullback` (`fibreMap`).
-/

namespace Y3Buzzard

attribute [local instance] FEC.grp

/-- Milne, Remark 8.4 at `g = 2`, for the geometric fibres of a false elliptic curve over a
`Z[1/30]`-scheme: proved from `ZInQ.Contrib.CloudB3W16Torsion.card_torsion`. -/
theorem milneRem84_proof : MilneRem84 := by
  intro S A k _ _ s n hn
  let B : FEC (Spec (CommRingCat.of k)) := A.pullback s
  let G : Grp (Over (Spec (CommRingCat.of k))) := ObjBridge.toGrp (fecAbVar B)
  have hsm : SmoothOfRelativeDimension 2 B.F.hom := B.smooth
  haveI : Nonempty B.F.left :=
    ⟨((1 : PkgI2.Pts G k).left).base (IsLocalRing.closedPoint k)⟩
  have hdim : topologicalKrullDim G.X.left = ((2 : ℕ) : WithBot ℕ∞) :=
    ZInQ.Contrib.Dim.topologicalKrullDim_eq_of_smoothOfRelativeDimension B.F.hom 2
  have hcard := ZInQ.Contrib.CloudB3W16Torsion.card_torsion G 2 n hdim hn
  have ht : (PkgI2.specOver k k).hom ≫ s = s := by
    rw [ZInQ.Contrib.CloudB3W16Torsion.specOver_self_hom]; exact Category.id_comp s
  have hpb := A.pullback_isPullback s
  have hι := A.pullback_iota_fst s
  have hcard' : Nat.card {x : Over.mk (PkgI2.specOver k k).hom ⟶ B.F // x ^ n = 1} =
      n ^ (2 * 2) := hcard
  let e : (Over.mk (PkgI2.specOver k k).hom ⟶ B.F) ≃ (Over.mk s ⟶ A.F) :=
    Equiv.ofBijective (fibreMap hpb ht) (fibreMap_bijective hpb ht)
  have e' : {x : Over.mk (PkgI2.specOver k k).hom ⟶ B.F // x ^ n = 1} ≃
      {x : Over.mk s ⟶ A.F // x ^ n = 1} :=
    Equiv.subtypeEquiv e (fun a => by
      show a ^ n = 1 ↔ fibreMap hpb ht a ^ n = 1
      rw [← fibreMap_pow hpb hι ht, fibreMap_eq_one_iff hpb hι ht])
  rw [← Nat.card_congr e', hcard']

end Y3Buzzard
