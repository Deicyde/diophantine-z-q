import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapePad

/-!
# clrIn-univ, chain-built transfer (γ): the padded homotopy-equivalence iso statement

* `HEqI` (data): a homotopy equivalence between two four-term matrix complexes `d` and `e` on the
  same index types (chain maps `f`, `g`; homotopies `h` on the `d` side, `k` on the `e` side);
* **`PaddedHEIso`** (Prop, the standalone target): over a local ring, if `d` is a minimal complex
  `a` plus `K` unit disks in explicit coordinates and `e` is any complex homotopy equivalent to it on
  the same index types, then `d` and `e` are conjugate by explicit invertible bases.
* `nv_heqI_refl` (definition): the identity homotopy equivalence (non-vacuity of `HEqI`).

Kinds: definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix IsLocalRing

/-- **A homotopy equivalence** between the four-term complexes `d` and `e` on the same index
types. Definition (data). -/
structure HEqI {R : Type} [CommRing R] {X0 X1 X2 X3 : Type} [Fintype X0] [Fintype X1]
    [Fintype X2] [Fintype X3] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    (d0 : Matrix X1 X0 R) (d1 : Matrix X2 X1 R) (d2 : Matrix X3 X2 R)
    (e0 : Matrix X1 X0 R) (e1 : Matrix X2 X1 R) (e2 : Matrix X3 X2 R) where
  f0 : Matrix X0 X0 R
  f1 : Matrix X1 X1 R
  f2 : Matrix X2 X2 R
  f3 : Matrix X3 X3 R
  g0 : Matrix X0 X0 R
  g1 : Matrix X1 X1 R
  g2 : Matrix X2 X2 R
  g3 : Matrix X3 X3 R
  h1 : Matrix X0 X1 R
  h2 : Matrix X1 X2 R
  h3 : Matrix X2 X3 R
  k1 : Matrix X0 X1 R
  k2 : Matrix X1 X2 R
  k3 : Matrix X2 X3 R
  /-- `f : d → e` is a chain map -/
  cf0 : f1 * d0 = e0 * f0
  cf1 : f2 * d1 = e1 * f1
  cf2 : f3 * d2 = e2 * f2
  /-- `g : e → d` is a chain map -/
  cg0 : g1 * e0 = d0 * g0
  cg1 : g2 * e1 = d1 * g1
  cg2 : g3 * e2 = d2 * g2
  /-- `g ∘ f ≃ 1` -/
  hgf0 : g0 * f0 = 1 + h1 * d0
  hgf1 : g1 * f1 = 1 + (h2 * d1 + d0 * h1)
  hgf2 : g2 * f2 = 1 + (h3 * d2 + d1 * h2)
  hgf3 : g3 * f3 = 1 + d2 * h3
  /-- `f ∘ g ≃ 1` -/
  hfg0 : f0 * g0 = 1 + k1 * e0
  hfg1 : f1 * g1 = 1 + (k2 * e1 + e0 * k1)
  hfg2 : f2 * g2 = 1 + (k3 * e2 + e1 * k2)
  hfg3 : f3 * g3 = 1 + e2 * k3

/-- **The standalone target: padded homotopy-equivalent complexes are conjugate.** Over a local
ring `R`: let `a = (a0, a1, a2)` be a minimal four-term complex (all entries in `𝔪`), padded by `K`
unit disks between degrees one and two and reindexed by explicit equivalences `e0 … e3`; let
`D = (D0, D1, D2)` be any four-term complex on the same index types that is homotopy equivalent to
it. Then there are invertible `Φ_i` (inverse `Ψ_i`) with `Φ_{i+1} · d_i · Ψ_i = D_i`.
Definition (Prop). -/
def PaddedHEIso : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (Y0 Y1 Y2 Y3 K X0 X1 X2 X3 : Type)
    [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3] [Fintype K]
    [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq K]
    [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3]
    [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    (a0 : Matrix Y1 Y0 R) (a1 : Matrix Y2 Y1 R) (a2 : Matrix Y3 Y2 R),
    a1 * a0 = 0 → a2 * a1 = 0 →
    (∀ i j, a0 i j ∈ maximalIdeal R) → (∀ i j, a1 i j ∈ maximalIdeal R) →
    (∀ i j, a2 i j ∈ maximalIdeal R) →
    ∀ (e0 : X0 ≃ Y0) (e1 : X1 ≃ Y1 ⊕ K) (e2 : X2 ≃ Y2 ⊕ K) (e3 : X3 ≃ Y3)
      (D0 : Matrix X1 X0 R) (D1 : Matrix X2 X1 R) (D2 : Matrix X3 X2 R),
      D1 * D0 = 0 → D2 * D1 = 0 →
      HEqI ((padD0 (K := K) a0).submatrix e1 e0) ((padD1 (K := K) a1).submatrix e2 e1)
        ((padD2 (K := K) a2).submatrix e3 e2) D0 D1 D2 →
      ∃ (Φ0 Ψ0 : Matrix X0 X0 R) (Φ1 Ψ1 : Matrix X1 X1 R) (Φ2 Ψ2 : Matrix X2 X2 R)
        (Φ3 Ψ3 : Matrix X3 X3 R),
        Φ0 * Ψ0 = 1 ∧ Ψ0 * Φ0 = 1 ∧ Φ1 * Ψ1 = 1 ∧ Ψ1 * Φ1 = 1 ∧ Φ2 * Ψ2 = 1 ∧ Ψ2 * Φ2 = 1 ∧
        Φ3 * Ψ3 = 1 ∧ Ψ3 * Φ3 = 1 ∧
        Φ1 * (padD0 (K := K) a0).submatrix e1 e0 * Ψ0 = D0 ∧
        Φ2 * (padD1 (K := K) a1).submatrix e2 e1 * Ψ1 = D1 ∧
        Φ3 * (padD2 (K := K) a2).submatrix e3 e2 * Ψ2 = D2

/-- **NV**: the identity homotopy equivalence of any complex with itself. Definition. -/
def nv_heqI_refl {R : Type} [CommRing R] {X0 X1 X2 X3 : Type} [Fintype X0] [Fintype X1]
    [Fintype X2] [Fintype X3] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    (d0 : Matrix X1 X0 R) (d1 : Matrix X2 X1 R) (d2 : Matrix X3 X2 R) :
    HEqI d0 d1 d2 d0 d1 d2 where
  f0 := 1
  f1 := 1
  f2 := 1
  f3 := 1
  g0 := 1
  g1 := 1
  g2 := 1
  g3 := 1
  h1 := 0
  h2 := 0
  h3 := 0
  k1 := 0
  k2 := 0
  k3 := 0
  cf0 := by rw [Matrix.one_mul, Matrix.mul_one]
  cf1 := by rw [Matrix.one_mul, Matrix.mul_one]
  cf2 := by rw [Matrix.one_mul, Matrix.mul_one]
  cg0 := by rw [Matrix.one_mul, Matrix.mul_one]
  cg1 := by rw [Matrix.one_mul, Matrix.mul_one]
  cg2 := by rw [Matrix.one_mul, Matrix.mul_one]
  hgf0 := by simp
  hgf1 := by simp
  hgf2 := by simp
  hgf3 := by simp
  hfg0 := by simp
  hfg1 := by simp
  hfg2 := by simp
  hfg3 := by simp

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
