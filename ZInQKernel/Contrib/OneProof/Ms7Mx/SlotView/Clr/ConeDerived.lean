import ZInQKernel.Contrib.OneProof.Ms78Final.FitN6EREFR

/-!
# (R5-A) Cones in the derived category: the exact moving-prime cone, generically

Manuscript `diophantine_zq.tex`, (5.7c) (the cone of the comparison at the moving prime is the
two-place singular disk). Generic homological algebra in an abelian category `C` with a derived
category, used for the fixed-size cone of `C_K ⊗ R_s → (stage central complex)`:

* `cone_iso_of_factor` (PROVED): if `f = a ≫ σ ≫ b` with `a`, `b` quasi-isomorphisms, the cones of
  `f` and `σ` are isomorphic in `D(C)` (the mapping-cone triangles are distinguished; an arrow iso
  extends to a triangle iso);
* `cone_iso_of_shortExact` (PROVED): for a short exact sequence `0 → A → B → Q → 0`, the cone of
  `A → B` is isomorphic to `Q` in `D(C)` (Mathlib's `quasiIso_descShortComplex`);
* `homotopyEquiv_of_Q_iso` (PROVED): an isomorphism in `D(C)` between K-injective complexes comes
  from a homotopy equivalence (Mathlib's `IsKInjective.Qh_map_bijective`);
* **`homotopyEquiv_cone_of_factor`** (PROVED): assembling the three — if `f = a ≫ S.f ≫ b`
  (`a`, `b` quasi-isomorphisms, `S` short exact) and `p : S.X₃ ⟶ D` is a quasi-isomorphism, with
  `mappingCone f` and `D` K-injective, then `mappingCone f` is homotopy equivalent to `D`;
* `homologyIso_cone_of_factor` (PROVED): the same data give `H^n(mappingCone f) ≅ H^n(D)` (for si).

No project input; provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open CategoryTheory Limits Pretriangulated CochainComplex

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- **Cones of a factorisation through quasi-isomorphisms are isomorphic in `D(C)`.** PROVED. -/
theorem cone_iso_of_factor {X A B Y : CochainComplex C ℤ} (f : X ⟶ Y) (a : X ⟶ A) (σ : A ⟶ B)
    (b : B ⟶ Y) (hf : f = a ≫ σ ≫ b) [QuasiIso a] [QuasiIso b] :
    Nonempty (DerivedCategory.Q.obj (mappingCone f) ≅ DerivedCategory.Q.obj (mappingCone σ)) := by
  have ha : IsIso (DerivedCategory.Q.map a) := (DerivedCategory.isIso_Q_map_iff_quasiIso C a).2 inferInstance
  have hb : IsIso (DerivedCategory.Q.map b) := (DerivedCategory.isIso_Q_map_iff_quasiIso C b).2 inferInstance
  let e : Arrow.mk (DerivedCategory.Q.map f) ≅ Arrow.mk (DerivedCategory.Q.map σ) :=
    Arrow.isoMk (asIso (DerivedCategory.Q.map a)) (asIso (DerivedCategory.Q.map b)).symm (by
      simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, asIso_hom, Iso.symm_hom, asIso_inv]
      rw [hf, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id])
  obtain ⟨e', -, -⟩ := exists_iso_of_arrow_iso _ _
    (DerivedCategory.mappingCone_triangle_distinguished f)
    (DerivedCategory.mappingCone_triangle_distinguished σ) e
  exact ⟨(Triangle.π₃).mapIso e'⟩

/-- **The cone of a monomorphism in a short exact sequence is its cokernel in `D(C)`.** PROVED. -/
theorem cone_iso_of_shortExact {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) :
    Nonempty (DerivedCategory.Q.obj (mappingCone S.f) ≅ DerivedCategory.Q.obj S.X₃) := by
  have : QuasiIso (mappingCone.descShortComplex S) := mappingCone.quasiIso_descShortComplex hS
  have h : IsIso (DerivedCategory.Q.map (mappingCone.descShortComplex S)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso C _).2 this
  exact ⟨asIso (DerivedCategory.Q.map (mappingCone.descShortComplex S))⟩

/-- **An isomorphism in `D(C)` between K-injective complexes is a homotopy equivalence.** PROVED
(Mathlib's `IsKInjective.Qh_map_bijective`). -/
theorem homotopyEquiv_of_Q_iso {K L : CochainComplex C ℤ} [K.IsKInjective] [L.IsKInjective]
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) : Nonempty (HomotopyEquiv K L) := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let e' : DerivedCategory.Qh.obj (q.obj K) ≅ DerivedCategory.Qh.obj (q.obj L) :=
    (DerivedCategory.quotientCompQhIso C).app K ≪≫ e ≪≫
      ((DerivedCategory.quotientCompQhIso C).app L).symm
  have hL := CochainComplex.IsKInjective.Qh_map_bijective (q.obj K) L
  have hK := CochainComplex.IsKInjective.Qh_map_bijective (q.obj L) K
  have hKK := CochainComplex.IsKInjective.Qh_map_bijective (q.obj K) K
  have hLL := CochainComplex.IsKInjective.Qh_map_bijective (q.obj L) L
  obtain ⟨φ, hφ⟩ := hL.2 e'.hom
  obtain ⟨ψ, hψ⟩ := hK.2 e'.inv
  have h1 : φ ≫ ψ = 𝟙 _ := hKK.1 (by
    rw [CategoryTheory.Functor.map_comp, hφ, hψ, Iso.hom_inv_id, CategoryTheory.Functor.map_id])
  have h2 : ψ ≫ φ = 𝟙 _ := hLL.1 (by
    rw [CategoryTheory.Functor.map_comp, hφ, hψ, Iso.inv_hom_id, CategoryTheory.Functor.map_id])
  exact ⟨HomotopyCategory.homotopyEquivOfIso ⟨φ, ψ, h1, h2⟩⟩

/-- **The exact cone, as a homotopy equivalence.** If `f = a ≫ S.f ≫ b` with `a`, `b`
quasi-isomorphisms and `S` short exact, and `p : S.X₃ ⟶ D` is a quasi-isomorphism, with
`mappingCone f` and `D` K-injective, then `mappingCone f ≃ D` up to homotopy. PROVED. -/
theorem homotopyEquiv_cone_of_factor {X Y D : CochainComplex C ℤ}
    {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (f : X ⟶ Y) (a : X ⟶ S.X₁)
    (b : S.X₂ ⟶ Y) (hf : f = a ≫ S.f ≫ b) [QuasiIso a] [QuasiIso b] (p : S.X₃ ⟶ D) [QuasiIso p]
    [(mappingCone f).IsKInjective] [D.IsKInjective] :
    Nonempty (HomotopyEquiv (mappingCone f) D) := by
  obtain ⟨e₁⟩ := cone_iso_of_factor f a S.f b hf
  obtain ⟨e₂⟩ := cone_iso_of_shortExact hS
  have hp : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso C p).2 inferInstance
  exact homotopyEquiv_of_Q_iso (e₁ ≪≫ e₂ ≪≫ asIso (DerivedCategory.Q.map p))

/-- **The exact cone on cohomology** (for si's `GLamQI` step): with the same factorisation,
`H^n(mappingCone f) ≅ H^n(D)` in every degree (no K-injectivity needed). PROVED. -/
theorem homologyIso_cone_of_factor {X Y D : CochainComplex C ℤ}
    {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (f : X ⟶ Y) (a : X ⟶ S.X₁)
    (b : S.X₂ ⟶ Y) (hf : f = a ≫ S.f ≫ b) [QuasiIso a] [QuasiIso b] (p : S.X₃ ⟶ D) [QuasiIso p]
    (n : ℤ) : Nonempty ((mappingCone f).homology n ≅ D.homology n) := by
  obtain ⟨e₁⟩ := cone_iso_of_factor f a S.f b hf
  obtain ⟨e₂⟩ := cone_iso_of_shortExact hS
  have hp : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso C p).2 inferInstance
  let e := e₁ ≪≫ e₂ ≪≫ asIso (DerivedCategory.Q.map p)
  exact ⟨((DerivedCategory.homologyFunctorFactors C n).app (mappingCone f)).symm ≪≫
    (DerivedCategory.homologyFunctor C n).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors C n).app D⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
