import ZInQKernel.Contrib.OneProof.Y3MilneDischarge.ZeroHomRed
import ZInQKernel.Contrib.OneProof.SerreRigidityZ30.Rigidity

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LeafQM LeafQM.AV
open scoped CategoryTheory.Obj
open Y3Buzzard.MilneDischarge

/-!
# Rigidity at level three on geometric fibres, from the reduced form of the row

`Y3Buzzard.MilneDischarge.serreRigidityFibreZ30_of_leaves_red` repeats
`Y3Buzzard.serreRigidityFibreZ30_of_leaves` with `hZ : ZeroPreservingIsHomLNRed` in place of
`hZ : ZeroPreservingIsHomLN`: its one use of `hZ` is over `Spec k`, `k` an algebraically closed
field, which is reduced and locally noetherian.
-/

namespace Y3Buzzard.MilneDischarge

attribute [local instance] FEC.grp

-- Adapted from ZInQKernel/Contrib/OneProof/SerreRigidityZ30/Rigidity.lean:141-196 at
-- fbe27312ab9a4788800e9ddc36a3277b05570e61, with hZ : ZeroPreservingIsHomLNRed in place of
-- hZ : ZeroPreservingIsHomLN (and the reducedness instance of Spec k stated before its use).
/-- `Y3Buzzard.serreRigidityFibreZ30_of_leaves` with `hZ : ZeroPreservingIsHomLNRed` in place of
`hZ : ZeroPreservingIsHomLN`. -/
theorem serreRigidityFibreZ30_of_leaves_red (hthree : ThreeAdicStmt) (hBz : BuzzardLemma22Full5)
    (hMl : MilneThm125Pts) (hR : MilneRem84) (hZ : ZeroPreservingIsHomLNRed) :
    SerreRigidityFibreZ30 := by
  intro k _ _ φ A θ hθι P hP hPθ
  have h30 : (30 : k) ≠ 0 := by
    have hu : IsUnit ((ringHomOfSpec φ).hom (30 : Y3RouteA.Z30)) := isUnit_thirty.map _
    rw [map_ofNat] at hu
    exact hu.ne_zero
  have h3 : ((3 : ℕ) : k) ≠ 0 := by
    intro h0
    apply h30
    rw [show (30 : k) = ((3 : ℕ) : k) * 10 by norm_num, h0, zero_mul]
  have hne : Nonempty (Spec (CommRingCat.of k)) := inferInstance
  haveI : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of k)) := inferInstance
  have hmon : IsMonHom θ.hom :=
    hZ (Spec (CommRingCat.of k)) A A θ.hom (SR30.one_comp_of_comm_zero A θ.hom (hθι 0))
  have hinj : Function.Injective A.iota := @iota_injective hR (Over.mk φ) A hne
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.F) →*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.F), ∀ y, ψ y = y ≫ θ.hom :=
    ⟨IsMonHom.monoidHom θ.hom _, fun _ => rfl⟩
  have hψinj : Function.Injective ψ := fun y z h => by
    rw [hψ, hψ] at h
    exact (cancel_mono θ.hom).1 h
  obtain ⟨P5, hP5⟩ : ∃ P5 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.F,
      IsGenAt 5 A (𝟙 _) P5 :=
    geomFree5_of_card (geomCard5_of_rem84 hR) (Over.mk φ) A k (𝟙 (Spec (CommRingCat.of k)))
  have hP5t : P5 ^ 5 = 1 :=
    (comp_iotaHom_natCast A P5 5).symm.trans ((hP5.1 ((5 : ℕ) : O)).2 ⟨1, (_root_.mul_one _).symm⟩)
  have hcard5 : Nat.card {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.F // y ^ 5 = 1} = 625 :=
    geomCard5_of_rem84 hR (Over.mk φ) A k (𝟙 (Spec (CommRingCat.of k)))
  have : Finite {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.F // y ^ 5 = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hcard5]; norm_num)
  obtain ⟨m, hm, hmP⟩ := SR30.exists_iterate_eq (fun y => y ^ 5 = 1) ψ hψinj
    (fun y hy => by rw [← map_pow, hy, map_one]) P5 hP5t
  have hθm : (SR30.isoPow θ m).hom = 𝟙 A.F :=
    hBz k h30 A hinj (SR30.isoPow θ m) (SR30.isoPow_isMonHom θ m) (SR30.isoPow_comm A θ hθι m)
      P5 hP5 ((SR30.comp_isoPow θ ψ hψ P5 m).trans hmP)
  have hiter : ∀ y, (ψ^[m]) y = y := fun y =>
    (SR30.comp_isoPow θ ψ hψ y m).symm.trans (by rw [hθm, Category.comp_id])
  have hfix3 : ∀ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.F, y ^ 3 = 1 → ψ y = y := by
    intro y hy
    obtain ⟨a, rfl⟩ := hP.2 y hy
    rw [hψ, Category.assoc, SR30.homMk_iota_comm A θ.hom a (hθι a), ← Category.assoc, hPθ]
  have hcard : ∀ j : ℕ, Nat.card {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.F //
      y ^ (3 ^ j) = 1} = 3 ^ (4 * j) := by
    intro j
    have h3j : ((3 ^ j : ℕ) : k) ≠ 0 := by
      rw [Nat.cast_pow]
      exact pow_ne_zero j h3
    exact (hR (Over.mk φ) A k (𝟙 (Spec (CommRingCat.of k))) (3 ^ j) h3j).trans
      (by rw [← pow_mul, mul_comm])
  have hthree' := @hthree _ (SR30.ptsCommGroup A _) ψ m hm hiter hfix3 4 hcard
  have hθ : θ.hom = 𝟙 A.F :=
    hMl k A 3 Nat.prime_three h3 θ.hom (𝟙 A.F) hmon inferInstance
      (fun n y hy => by rw [← hψ, Category.comp_id]; exact hthree' n y hy)
  intro x
  rw [hθ, Category.comp_id]

/-- The original theorem follows from the variant: `serreRigidityFibreZ30_of_leaves`, with exactly
its hypotheses, from `serreRigidityFibreZ30_of_leaves_red` and `zeroPreservingIsHomLNRed_of`. -/
theorem serreRigidityFibreZ30_of_leaves_of_red (hthree : ThreeAdicStmt)
    (hBz : BuzzardLemma22Full5) (hMl : MilneThm125Pts) (hR : MilneRem84)
    (hZ : ZeroPreservingIsHomLN) : SerreRigidityFibreZ30 :=
  serreRigidityFibreZ30_of_leaves_red hthree hBz hMl hR (zeroPreservingIsHomLNRed_of hZ)

end Y3Buzzard.MilneDischarge
