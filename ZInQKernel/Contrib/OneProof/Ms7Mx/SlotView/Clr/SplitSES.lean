import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ConeDerived

/-!
# (R5-A) A split inclusion of complexes as a short exact sequence

For main's `SplitInclusion E : CP → CR` (graded complement `Qc`), the sequence
`0 → CP → CR → E.quotientCx → 0` (main's `E.i`, `E.toQuotient`) is a short exact sequence of
cochain complexes of modules (`splitSC`, `splitSC_shortExact`, PROVED). With
`cone_iso_of_shortExact` (ConeDerived) this identifies the cone of a switch with its quotient in
the derived category. No project input; provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
  ZInQ.Manuscript.RC.Limits

variable {S : Type} [CommRing S] {CP CR : GCx S} (E : SplitInclusion CP CR)

/-- The short complex `CP → CR → E.quotientCx` of cochain complexes. -/
def splitSC : ShortComplex (CochainComplex (ModuleCat S) ℤ) :=
  ShortComplex.mk (GHom.toCC E.i) (GHom.toCC E.toQuotient) (by
    apply HomologicalComplex.hom_ext
    intro n
    ext x
    exact E.coordQ_i n x)

/-- **The split inclusion is a short exact sequence of complexes.** PROVED. -/
theorem splitSC_shortExact : (splitSC E).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    refine ⟨E.coordP n x, ?_⟩
    have hx' : E.coordQ n x = 0 := hx
    have h := E.decompose n x
    rw [hx'] at h
    change E.i.f n n rfl (E.coordP n x) = x
    simpa using h
  · rw [ModuleCat.mono_iff_injective]
    exact E.inj n
  · rw [ModuleCat.epi_iff_surjective]
    intro q
    exact ⟨(((show E.Qc n from q) : E.Qc n) : CR.X n), E.coordQ_Q n q⟩

/-- **The exact cone of a switch, on cohomology** (for si and R5-A): if `f = a ≫ E.i ≫ b` on
`toCC` with `a`, `b` quasi-isomorphisms, and the quotient of the switch retracts onto `D`
(main's `GRetract`, e.g. D2's retract onto `twoSingCx`), then
`H^n(mappingCone f) ≅ H^n(D)` in every degree. PROVED. -/
theorem homologyIso_cone_of_switch {X Y D : GCx S}
    (f : GHom X Y) (a : X.toCC ⟶ CP.toCC) (b : CR.toCC ⟶ Y.toCC)
    (hf : GHom.toCC f = a ≫ GHom.toCC E.i ≫ b) [QuasiIso a] [QuasiIso b]
    (R : GRetract E.quotientCx D) (n : ℤ) :
    Nonempty ((CochainComplex.mappingCone (GHom.toCC f)).homology n ≅ D.toCC.homology n) := by
  let _h : HasDerivedCategory (ModuleCat S) := HasDerivedCategory.standard _
  have : QuasiIso (show (splitSC E).X₃ ⟶ D.toCC from GHom.toCC R.p) := R.quasiIso_p
  have : QuasiIso (show X.toCC ⟶ (splitSC E).X₁ from a) := ‹QuasiIso a›
  have : QuasiIso (show (splitSC E).X₂ ⟶ Y.toCC from b) := ‹QuasiIso b›
  exact homologyIso_cone_of_factor (splitSC_shortExact E) (GHom.toCC f) a b hf (GHom.toCC R.p) n

/-- **The exact cone of a switch, as a homotopy equivalence** (for the fixed-size `ConeHEquiv`):
the same data, with `mappingCone f` and `D` K-injective. PROVED. -/
theorem homotopyEquiv_cone_of_switch {X Y D : GCx S}
    (f : GHom X Y) (a : X.toCC ⟶ CP.toCC) (b : CR.toCC ⟶ Y.toCC)
    (hf : GHom.toCC f = a ≫ GHom.toCC E.i ≫ b) [QuasiIso a] [QuasiIso b]
    (R : GRetract E.quotientCx D) [(CochainComplex.mappingCone (GHom.toCC f)).IsKInjective]
    [D.toCC.IsKInjective] :
    Nonempty (HomotopyEquiv (CochainComplex.mappingCone (GHom.toCC f)) D.toCC) := by
  let _h : HasDerivedCategory (ModuleCat S) := HasDerivedCategory.standard _
  have : QuasiIso (show (splitSC E).X₃ ⟶ D.toCC from GHom.toCC R.p) := R.quasiIso_p
  have : QuasiIso (show X.toCC ⟶ (splitSC E).X₁ from a) := ‹QuasiIso a›
  have : QuasiIso (show (splitSC E).X₂ ⟶ Y.toCC from b) := ‹QuasiIso b›
  exact homotopyEquiv_cone_of_factor (splitSC_shortExact E) (GHom.toCC f) a b hf (GHom.toCC R.p)

omit [CommRing S] in
/-- **Finite free bounded-below complexes over a self-injective ring are K-injective** (each term
is a finite power of the ring, hence injective). PROVED. -/
theorem toCC_isKInjective_of_free {S : Type} [CommRing S] [Module.Injective S S] (X : GCx S)
    (a : ℤ) [X.toCC.IsStrictlyGE a] [∀ n, Module.Free S (X.X n)] [∀ n, Module.Finite S (X.X n)] :
    X.toCC.IsKInjective := by
  have hinj : ∀ n, Injective (X.toCC.X n) := fun n => by
    let b := Module.Free.chooseBasis S (X.X n)
    have : Module.Injective S (Module.Free.ChooseBasisIndex S (X.X n) → S) :=
      Module.Injective.pi S (fun _ => S)
    have hI : Injective (ModuleCat.of S (Module.Free.ChooseBasisIndex S (X.X n) → S)) :=
      Module.injective_object_of_injective_module S _
    exact Injective.of_iso b.equivFun.symm.toModuleIso hI
  exact CochainComplex.isKInjective_of_injective X.toCC a

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
