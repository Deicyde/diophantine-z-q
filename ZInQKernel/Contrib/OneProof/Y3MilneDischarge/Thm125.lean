import ZInQKernel.Contrib.OneProof.Y3MilneDischarge.AbVarBridge
import ZInQKernel.Contrib.OneProof.SerreRigidityZ30.Leaves
import ZInQKernel.Contrib.OneProof.SZThm33.AbelianTorsionDominance

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LeafQM LeafQM.AV
open scoped CategoryTheory.Obj
open Y3Buzzard.MilneDischarge

/-!
# Endomorphisms agreeing on prime-power torsion are equal

`Y3Buzzard.milneThm125Pts_proof : Y3Buzzard.MilneThm125Pts`. The route replaces Milne's
Thm 12.5 by the density of prime-power torsion proved in the tree
(`SZRaynaud.surjective_closedGroup_of_primary_torsion`): for homomorphisms `f, g` of an abelian
variety `B` over an algebraically closed field that agree on the `l`-power torsion points, the
kernel of `h = f * g⁻¹` (`AVGlue.kerOver h`, a closed subgroup of `B`) contains every `l`-power
torsion point, so it is surjective; a surjective closed immersion into the reduced `B.X` is an
isomorphism, so `h = 1` and `f = g`. A false elliptic curve over `Spec k` is an abelian variety
by `fecAbVar`.
-/

namespace Y3Buzzard.MilneDischarge

set_option backward.isDefEq.respectTransparency false in
/-- Homomorphisms of an abelian variety over an algebraically closed field that agree on every
point of `l`-power order (`l` a prime invertible in `k`) are equal. -/
theorem eq_of_eq_on_primary_torsion {k : Type} [Field k] [IsAlgClosed k] (B : PkgI3.AbVar k)
    {l : ℕ} (hl : l.Prime) (hlk : (l : k) ≠ 0) (f g : B.X ⟶ B.X) [IsMonHom f] [IsMonHom g]
    (hfg : ∀ (n : ℕ) (x : ZInQ.HeightSplit.algPt k k ⟶ B.X), x ^ (l ^ n) = 1 → x ≫ f = x ≫ g) :
    f = g := by
  haveI : Fact l.Prime := ⟨hl⟩
  haveI : IsMonHom g⁻¹ := by infer_instance
  haveI hh : IsMonHom (f * g⁻¹) := by
    change IsMonHom (lift f g⁻¹ ≫ μ[B.X])
    infer_instance
  obtain ⟨b, hb⟩ := PkgI3.AbVar.dim_finite B
  have hker : ∀ (n : ℕ) (x : ZInQ.HeightSplit.algPt k k ⟶ B.X), x ^ l ^ n = 1 →
      x ≫ (f * g⁻¹) = 1 := by
    intro n x hx
    rw [MonObj.comp_mul, GrpObj.comp_inv, hfg n x hx, mul_inv_cancel]
  have ht : ∀ (n : ℕ) (x : ZInQ.HeightSplit.algPt k k ⟶ B.X), x ^ l ^ n = 1 →
      x ∈ (SZRaynaud.mapGroupPoint (P := ZInQ.HeightSplit.algPt k k)
        (AVGlue.kerι (f * g⁻¹))).range :=
    fun n x hx => ⟨AVGlue.kerLift (f * g⁻¹) x (hker n x hx),
      AVGlue.kerLift_ι (f * g⁻¹) x (hker n x hx)⟩
  have hsurj : Function.Surjective (AVGlue.kerι (f * g⁻¹)).left :=
    SZRaynaud.surjective_closedGroup_of_primary_torsion (ℓ := l) B b hb hlk
      (AVGlue.kerOver (f * g⁻¹)) (AVGlue.kerι (f * g⁻¹)) ht
  haveI : Surjective (AVGlue.kerι (f * g⁻¹)).left := ⟨hsurj⟩
  haveI : AlgebraicGeometry.IsReduced B.X.left := LeafQM.AV.R1UnivRigid.isReduced_of_smooth B.X.hom
  haveI : IsIso (AVGlue.kerι (f * g⁻¹)).left := isIso_of_isClosedImmersion_of_surjective _
  haveI : IsIso ((Over.forget _).map (AVGlue.kerι (f * g⁻¹))) :=
    (inferInstance : IsIso (AVGlue.kerι (f * g⁻¹)).left)
  haveI : IsIso (AVGlue.kerι (f * g⁻¹)) := isIso_of_reflects_iso _ (Over.forget _)
  have h1 : f * g⁻¹ = 1 := by
    calc f * g⁻¹ = inv (AVGlue.kerι (f * g⁻¹)) ≫ (AVGlue.kerι (f * g⁻¹) ≫ (f * g⁻¹)) := by simp
      _ = 1 := by rw [AVGlue.kerι_comp, MonObj.comp_one]
  exact mul_inv_eq_one.mp h1

-- Adapted from the private algPtUnitIso of
-- ZInQKernel/Contrib/OneProof/SZThm33/AbelianTorsionDominance.lean:103-104 at
-- fbe27312ab9a4788800e9ddc36a3277b05570e61, with Over.mk (𝟙 (Spec (CommRingCat.of k))) in place
-- of 𝟙_ (Over (Spec (CommRingCat.of k))).
/-- The `k`-point object `algPt k k` is `Spec k` over itself by the identity. -/
def algPtSelfIso (k : Type) [Field k] :
    ZInQ.HeightSplit.algPt k k ≅ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
  Over.isoMk (Iso.refl _) (by simp [ZInQ.HeightSplit.algPt])

end Y3Buzzard.MilneDischarge

namespace Y3Buzzard

attribute [local instance] FEC.grp

/-- `MilneThm125Pts` holds: endomorphisms of a false elliptic curve over an algebraically closed
field that agree on the `l`-power torsion points are equal, proved from the density of
prime-power torsion (`MilneDischarge.eq_of_eq_on_primary_torsion` applied to `fecAbVar A`). -/
theorem milneThm125Pts_proof : MilneThm125Pts := by
  intro k _ _ A l hl hlk f g hf hg hfg
  let B := fecAbVar A
  refine @eq_of_eq_on_primary_torsion k _ _ B l hl hlk f g hf hg (fun n x hx => ?_)
  let e := algPtSelfIso k
  have hy : (e.inv ≫ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.F) ^ (l ^ n) = 1 := by
    have h : e.inv ≫ x ^ (l ^ n) = e.inv ≫ (1 : ZInQ.HeightSplit.algPt k k ⟶ B.X) := by rw [hx]
    rw [MonObj.comp_pow, MonObj.comp_one] at h
    exact h
  have h2 : e.inv ≫ (x ≫ f) = e.inv ≫ (x ≫ g) := by
    have h3 := hfg n (e.inv ≫ x) hy
    exact (Category.assoc _ _ _).symm.trans (h3.trans (Category.assoc _ _ _))
  exact (cancel_epi e.inv).mp h2

end Y3Buzzard
