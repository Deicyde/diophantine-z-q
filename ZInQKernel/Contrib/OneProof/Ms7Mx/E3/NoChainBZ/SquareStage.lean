import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ConeStage

/-!
# Rank 10, Phase 2: the stage cone package from a switch SQUARE (β in the wrong direction)

si factors the stage map as `ι = b′ ∘ σ′ ∘ a` with `σ′ = D2's dpSw : selCx movDp → selCx movDpFull`,
which is only a chain map, while D2's retract lives on the switch `movSw : movCx ∅ ⊂ movCx {()}`, and
D2's `movSquare` reads `σ′ ∘ β = β_full ∘ movSw.i` with `β = movBridge` a quasi-isomorphism and
`β_full = fullBridge` an isomorphism. d1's `coneHEquiv_of_switch_twoSing` needs the factorisation
through the switch itself; here it is extended through the square:
* `cone_iso_of_square`: `Q(cone σ) ≅ Q(cone i)` for `β ≫ σ = i ≫ β'` with `β, β'` quasi-isos;
* **`homotopyEquiv_cone_of_square`**: `f = a ≫ σ ≫ b` (a, b QIs) + square + `GRetract E.quotientCx D`
  ⇒ `HomotopyEquiv (mappingCone f) D` (K-injective cone and disk);
* **`coneHEquiv_of_square_twoSing`**: the matrix package `ConeHEquiv R (Fin 2 ⊕ Fin 2) Bx.d0 … By.d2`
  with `qd = twoPlaceBlock F q z zi`.

Uses `Clr.cone_iso_of_factor`, `cone_iso_of_shortExact`, `homotopyEquiv_of_Q_iso`,
`splitSC_shortExact`, `toCC_isKInjective_of_free`, `mappingCone_isKInjective`, `blockComplex_*`,
`twoSingCx_*` and `CentralFibre.ConeHEquiv.ofHomotopyEquiv`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open CategoryTheory CategoryTheory.Limits CochainComplex Matrix
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
  ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Local
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (ConeHEquiv ConeHEquiv.ofHomotopyEquiv
  ConeHEquiv.ofHomotopyEquiv_qd)

section Derived

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- **Cones through a square of quasi-isomorphisms.** -/
theorem cone_iso_of_square {A B A' B' : CochainComplex C ℤ} (σ : A ⟶ B) (i : A' ⟶ B')
    (β : A' ⟶ A) (β' : B' ⟶ B) (h : β ≫ σ = i ≫ β') [QuasiIso β] [QuasiIso β'] :
    Nonempty (DerivedCategory.Q.obj (mappingCone σ) ≅ DerivedCategory.Q.obj (mappingCone i)) := by
  obtain ⟨e1⟩ := cone_iso_of_factor (β ≫ σ) β σ (𝟙 B) (by rw [Category.comp_id])
  obtain ⟨e2⟩ := cone_iso_of_factor (β ≫ σ) (𝟙 A') i β' (by rw [h, Category.id_comp])
  exact ⟨e1.symm ≪≫ e2⟩

end Derived

section Stage

variable {R : Type} [CommRing R] [Module.Injective R R]

omit [Module.Injective R R] in
/-- **The exact cone through a switch square, as a homotopy equivalence.** -/
theorem homotopyEquiv_cone_of_square {X Y D : GCx R} (f : GHom X Y) {CP' CR' : GCx R}
    (a : X.toCC ⟶ CP'.toCC) (σ : CP'.toCC ⟶ CR'.toCC) (b : CR'.toCC ⟶ Y.toCC)
    (hf : GHom.toCC f = a ≫ σ ≫ b) [QuasiIso a] [QuasiIso b] {CP CR : GCx R}
    (E : SplitInclusion CP CR) (β : CP.toCC ⟶ CP'.toCC) (β' : CR.toCC ⟶ CR'.toCC)
    (hsq : β ≫ σ = GHom.toCC E.i ≫ β') [QuasiIso β] [QuasiIso β'] (Rt : GRetract E.quotientCx D)
    [(mappingCone (GHom.toCC f)).IsKInjective] [D.toCC.IsKInjective] :
    Nonempty (HomotopyEquiv (mappingCone (GHom.toCC f)) D.toCC) := by
  let _h : HasDerivedCategory (ModuleCat R) := HasDerivedCategory.standard _
  obtain ⟨e1⟩ := cone_iso_of_factor (GHom.toCC f) a σ b hf
  obtain ⟨e2⟩ := cone_iso_of_square σ (GHom.toCC E.i) β β' hsq
  obtain ⟨e3⟩ := cone_iso_of_shortExact (splitSC_shortExact E)
  have : QuasiIso (show (splitSC E).X₃ ⟶ D.toCC from GHom.toCC Rt.p) := Rt.quasiIso_p
  have hp : IsIso (DerivedCategory.Q.map (show (splitSC E).X₃ ⟶ D.toCC from GHom.toCC Rt.p)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  exact homotopyEquiv_of_Q_iso (e1 ≪≫ e2 ≪≫ e3 ≪≫
    asIso (DerivedCategory.Q.map (show (splitSC E).X₃ ⟶ D.toCC from GHom.toCC Rt.p)))

/-- **The stage cone package through a switch square** (general disk; as d1's
`coneHEquiv_of_switch`). -/
theorem coneHEquiv_of_square {Bx By : BlockComplex R} (f : GHom Bx.toGCx By.toGCx)
    {CP' CR' : GCx R} (a : Bx.toGCx.toCC ⟶ CP'.toCC) (σ : CP'.toCC ⟶ CR'.toCC)
    (b : CR'.toCC ⟶ By.toGCx.toCC) (hf : GHom.toCC f = a ≫ σ ≫ b) [QuasiIso a] [QuasiIso b]
    {CP CR : GCx R} (E : SplitInclusion CP CR) (β : CP.toCC ⟶ CP'.toCC) (β' : CR.toCC ⟶ CR'.toCC)
    (hsq : β ≫ σ = GHom.toCC E.i ≫ β') [QuasiIso β] [QuasiIso β']
    {D : GCx R} (Rt : GRetract E.quotientCx D) [D.toCC.IsKInjective]
    {Q : Type} [Fintype Q] [DecidableEq Q] (qd : Matrix Q Q R)
    (eD1 : D.toCC.X 1 ≃ₗ[R] (Q → R)) (eD2 : D.toCC.X 2 ≃ₗ[R] (Q → R))
    (hD0 : Subsingleton (D.toCC.X 0)) (hD3 : Subsingleton (D.toCC.X 3))
    (hqd : ∀ x, eD2 ((D.toCC.d 1 2).hom x) = qd *ᵥ eD1 x) :
    ∃ P : ConeHEquiv R Q Bx.d0 Bx.d1 Bx.d2 By.d0 By.d1 By.d2, P.qd = qd ∧
      P.f1 = ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre.fM1 f := by
  have : ∀ n, Injective (Bx.toGCx.toCC.X n) := blockComplex_injective Bx
  have : ∀ n, Injective (By.toGCx.toCC.X n) := blockComplex_injective By
  have := blockComplex_isStrictlyGE Bx
  have := blockComplex_isStrictlyGE By
  have : (mappingCone (GHom.toCC f)).IsKInjective := mappingCone_isKInjective (GHom.toCC f) 0
  obtain ⟨e⟩ := homotopyEquiv_cone_of_square f a σ b hf E β β' hsq Rt
  exact ⟨ConeHEquiv.ofHomotopyEquiv f e hD0 hD3 hqd,
    ConeHEquiv.ofHomotopyEquiv_qd f e hD0 hD3 hqd, rfl⟩

/-- **The stage cone package with the two-place disk, through a switch square.** -/
theorem coneHEquiv_of_square_twoSing {Bx By : BlockComplex R} (f : GHom Bx.toGCx By.toGCx)
    {CP' CR' : GCx R} (a : Bx.toGCx.toCC ⟶ CP'.toCC) (σ : CP'.toCC ⟶ CR'.toCC)
    (b : CR'.toCC ⟶ By.toGCx.toCC) (hf : GHom.toCC f = a ≫ σ ≫ b) [QuasiIso a] [QuasiIso b]
    {CP CR : GCx R} (E : SplitInclusion CP CR) (β : CP.toCC ⟶ CP'.toCC) (β' : CR.toCC ⟶ CR'.toCC)
    (hsq : β ≫ σ = GHom.toCC E.i ≫ β') [QuasiIso β] [QuasiIso β']
    (F : Matrix (Fin 2) (Fin 2) R) (q : ℕ) (z zi : R)
    (Rt : GRetract E.quotientCx (twoSingCx F q z zi)) :
    ∃ P : ConeHEquiv R (Fin 2 ⊕ Fin 2) Bx.d0 Bx.d1 Bx.d2 By.d0 By.d1 By.d2,
      P.qd = ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock F (q : R) z zi ∧
        P.f1 = ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre.fM1 f := by
  have hfree := twoSingCx_free F q z zi
  have : ∀ n, Module.Free R ((twoSingCx F q z zi).X n) := fun n => (hfree n).1
  have : ∀ n, Module.Finite R ((twoSingCx F q z zi).X n) := fun n => (hfree n).2
  have := twoSingCx_isStrictlyGE F q z zi
  have : (twoSingCx F q z zi).toCC.IsKInjective := toCC_isKInjective_of_free _ 0
  exact coneHEquiv_of_square f a σ b hf E β β' hsq Rt _ (twoPlaceCoord (A := R)).symm
    (twoPlaceCoord (A := R)).symm (inferInstanceAs (Subsingleton (PUnit × PUnit)))
    (inferInstanceAs (Subsingleton (PUnit × PUnit))) (fun x => by
      have h := twoSingCx_d12 F q z zi ((twoPlaceCoord (A := R)).symm x)
      exact (congrArg (fun y => (twoPlaceCoord (A := R)).symm
        (((twoSingCx F q z zi).toCC.d 1 2).hom y))
        (LinearEquiv.apply_symm_apply (twoPlaceCoord (A := R)) x).symm).trans h)

end Stage

section Square

variable {R : Type} [CommRing R]

/-- **A componentwise square of `GHom`s commutes on `toCC`** (to feed D2's componentwise
`movSquare` to `coneHEquiv_of_square_twoSing`). -/
theorem toCC_square {A A' B B' : GCx R} (σ : GHom A B) (β : GHom A' A) (β' : GHom B' B)
    (i : GHom A' B') (h : ∀ n x, σ.f n n rfl (β.f n n rfl x) = β'.f n n rfl (i.f n n rfl x)) :
    GHom.toCC β ≫ GHom.toCC σ = GHom.toCC i ≫ GHom.toCC β' := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact h n x

/-- An isomorphism of cochain complexes (e.g. D2's `fullBridge_isIso`) is a quasi-isomorphism. -/
theorem quasiIso_of_isIso {K L : CochainComplex (ModuleCat R) ℤ} (φ : K ⟶ L) [IsIso φ] :
    QuasiIso φ := inferInstance

end Square

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
