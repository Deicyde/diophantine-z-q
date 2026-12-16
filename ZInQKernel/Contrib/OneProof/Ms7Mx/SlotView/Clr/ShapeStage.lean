import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeMin

/-!
# clrIn-univ, chain-built transfer (γ): stage homotopy equivalences across ring maps

* `HEqI.map` (definition): a matrix homotopy equivalence maps along a ring hom.

Kinds: definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix

/-- **A matrix homotopy equivalence along a ring hom.** Definition. -/
def HEqI.map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {X0 X1 X2 X3 : Type}
    [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [DecidableEq X0] [DecidableEq X1]
    [DecidableEq X2] [DecidableEq X3] {d0 e0 : Matrix X1 X0 R} {d1 e1 : Matrix X2 X1 R}
    {d2 e2 : Matrix X3 X2 R} (H : HEqI d0 d1 d2 e0 e1 e2) :
    HEqI (d0.map φ) (d1.map φ) (d2.map φ) (e0.map φ) (e1.map φ) (e2.map φ) where
  f0 := H.f0.map φ
  f1 := H.f1.map φ
  f2 := H.f2.map φ
  f3 := H.f3.map φ
  g0 := H.g0.map φ
  g1 := H.g1.map φ
  g2 := H.g2.map φ
  g3 := H.g3.map φ
  h1 := H.h1.map φ
  h2 := H.h2.map φ
  h3 := H.h3.map φ
  k1 := H.k1.map φ
  k2 := H.k2.map φ
  k3 := H.k3.map φ
  cf0 := by rw [← Matrix.map_mul, ← Matrix.map_mul, H.cf0]
  cf1 := by rw [← Matrix.map_mul, ← Matrix.map_mul, H.cf1]
  cf2 := by rw [← Matrix.map_mul, ← Matrix.map_mul, H.cf2]
  cg0 := by rw [← Matrix.map_mul, ← Matrix.map_mul, H.cg0]
  cg1 := by rw [← Matrix.map_mul, ← Matrix.map_mul, H.cg1]
  cg2 := by rw [← Matrix.map_mul, ← Matrix.map_mul, H.cg2]
  hgf0 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, H.hgf0, Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ)
      (map_one φ)]
  hgf1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, H.hgf1, Matrix.map_add _ (map_add φ),
      Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ) (map_one φ)]
  hgf2 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, H.hgf2, Matrix.map_add _ (map_add φ),
      Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ) (map_one φ)]
  hgf3 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, H.hgf3, Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ)
      (map_one φ)]
  hfg0 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, H.hfg0, Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ)
      (map_one φ)]
  hfg1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, H.hfg1, Matrix.map_add _ (map_add φ),
      Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ) (map_one φ)]
  hfg2 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, H.hfg2, Matrix.map_add _ (map_add φ),
      Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ) (map_one φ)]
  hfg3 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, H.hfg3, Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ)
      (map_one φ)]

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
