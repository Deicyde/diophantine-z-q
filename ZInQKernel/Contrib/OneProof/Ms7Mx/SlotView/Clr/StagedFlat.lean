import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.SelReindex

/-!
# (clrIn-univ, comparison C-chain) The old-full form of a staged support complex

Manuscript `diophantine_zq.tex`, tex 3433–3436, 4142–4194: at the full support (every index of the
chain relaxed) the chain complex `C_T` of a staged presentation is the Selmer complex with the
SAME module and Galois group in which every place of `S s = S₀ s ∪ {chain places}` is an old place:
the old conditions on `S₀ s`, the full condition at the chain places.

* `flatCond`, `stagedFullConds` (definitions): the conditions on `Places (S s)`: literally
  `famConds P s s` on `S₀ s`, `localCx` with the identity off it;
* `stagedFlat P s` (definition): `suppCxS` with support `S s` in both slots and an empty chain
  (`ι := Empty`, all chain maps `fun j => j.1.elim`, as RelaxedUniv's `famCxR`);
* `flatPlaces` (definition): `Places (S₀ s) ⊕ (ι × Bool) ≃ Places (S s) ⊕ (Empty × Bool)` for an
  injective place map;
* **`stagedFlatHom`, `stagedFlatHom_bijective`** (definition, PROVED): the comparison
  `stagedFlat P s → stagedCx P s T` at a support `T` containing every index, bijective in each
  degree (`selReindex`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

open scoped PowerSeries.WithPiTopology

/-! ### Transport along an equality of condition pairs -/

section SigHom

variable {k : Type} [CommRing k] {L : GCx k}

/-- The identification of the complexes of two equal condition pairs. Kind: definition. -/
def sigHom {a b : Σ U : GCx k, GHom U L} (p : a = b) : GHom a.1 b.1 :=
  p ▸ ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom a.1

theorem sigHom_bijective {a b : Σ U : GCx k, GHom U L} (p : a = b) (n : ℤ) :
    Function.Bijective ((sigHom p).f n n rfl) := by
  subst p
  exact Function.bijective_id

theorem sigHom_comm {a b : Σ U : GCx k, GHom U L} (p : a = b) (i : ℤ) (u : a.1.X i) :
    b.2.f i i rfl ((sigHom p).f i i rfl u) = a.2.f i i rfl u := by
  subst p
  rfl

end SigHom

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) (s : ℕ)

/-- The local complex at a place of `S s`. Kind: definition. -/
abbrev flatLoc (v : Places C.K (P.S s)) : GCx (StageRing s) :=
  localCx (StageRing s) (GKS C.K (P.S s)) (fun v : Places C.K (P.S s) => Gloc C.K v.1)
    (fun v => locMap C.K (P.S s) v.1) (famM P s s) v

/-- **The condition pair at a place of `S s`**: the old condition `famConds P s s` on `S₀ s`, the
full condition (the identity of the local complex) off it. Kind: definition. -/
def flatCond (v : Places C.K (P.S s)) : Σ U : GCx (StageRing s), GHom U (flatLoc P s v) :=
  @dite _ (v.1 ∈ P.S₀ s) (Classical.propDecidable _)
    (fun h => ⟨(famConds P s s).U ⟨v.1, h⟩, (famConds P s s).i ⟨v.1, h⟩⟩)
    (fun _ => ⟨flatLoc P s v, ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom _⟩)

theorem flatCond_old (v : Places C.K (P.S s)) (h : v.1 ∈ P.S₀ s) :
    flatCond P s v = ⟨(famConds P s s).U ⟨v.1, h⟩, (famConds P s s).i ⟨v.1, h⟩⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

theorem flatCond_new (j : P.ι × Bool) :
    flatCond P s (P.place s j) =
      ⟨flatLoc P s (P.place s j), ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom _⟩ :=
  dite_eq_right_of_eq_false (eq_false (P.hw s j))

/-- **The old-full conditions on `S s`** (tex 3433–3436). Kind: definition. -/
def stagedFullConds : LocalConditions (StageRing s) (GKS C.K (P.S s))
    (fun v : Places C.K (P.S s) => Gloc C.K v.1) (fun v => locMap C.K (P.S s) v.1)
    (famM P s s) where
  U v := (flatCond P s v).1
  i v := (flatCond P s v).2

/-- **The old-full complex of the stage** (tex 3433–3436): support `S s` in both slots, the
old-full conditions, an empty chain. Kind: definition. -/
abbrev stagedFlat : GCx (StageRing s) :=
  suppCxS C.K (P.S s) (P.S s) (StageRing s) (famM P s s) (stagedFullConds P s) (ι := Empty)
    (fun j => j.1.elim) (fun j => j.1.elim) (fun j => j.1.elim) ∅

/-- **The places of `S s` as old places plus chain places** (an injective place map).
Kind: definition. -/
def flatPlaces (hpl : Function.Injective P.pl) :
    Places C.K (P.S₀ s) ⊕ (P.ι × Bool) ≃ Places C.K (P.S s) ⊕ (Empty × Bool) where
  toFun
    | .inl w => .inl ⟨w.1, Or.inl w.2⟩
    | .inr j => .inl (P.place s j)
  invFun
    | .inl v => @dite _ (v.1 ∈ P.S₀ s) (Classical.propDecidable _) (fun h => .inl ⟨v.1, h⟩)
        (fun h => .inr (Classical.choose (v.2.resolve_left h)))
    | .inr j => j.1.elim
  left_inv := by
    rintro (w | j)
    · exact dite_eq_left_of_eq_true (eq_true w.2)
    · refine (dite_eq_right_of_eq_false (eq_false (P.hw s j))).trans ?_
      exact congrArg Sum.inr (hpl (Classical.choose_spec
        ((P.place s j).2.resolve_left (P.hw s j))))
  right_inv := by
    rintro (v | j)
    · dsimp only
      split_ifs with h
      · rfl
      · exact congrArg Sum.inl (Subtype.ext (Classical.choose_spec (v.2.resolve_left h)))
    · exact j.1.elim

variable (T : Finset P.ι) (hT : ∀ i, i ∈ T) (hpl : Function.Injective P.pl)

/-- The condition pair of `stagedCx` at a chain place. Kind: definition. -/
abbrev chainPair (j : P.ι × Bool) (b : Bool) :
    Σ U : GCx (StageRing s), GHom U (flatLoc P s (P.place s j)) :=
  ⟨condCxS C.K (P.S s) (StageRing s) (famM P s s) (P.place s) (famX P s s) j b,
    condιS C.K (P.S s) (StageRing s) (famM P s s) (P.place s) (famX P s s) (famEU P s s) j b⟩

include hT in
theorem chainPair_eq (j : P.ι × Bool) :
    flatCond P s (P.place s j) = chainPair P s j (decide (j.1 ∈ T)) :=
  (flatCond_new P s j).trans
    (congrArg (chainPair P s j) (decide_eq_true (hT j.1))).symm

/-- The conditions of `stagedFlat`. Kind: definition. -/
abbrev flatΔ :=
  presCondS C.K (P.S s) (P.S s) (StageRing s) (famM P s s) (stagedFullConds P s) (ι := Empty)
    (fun j => j.1.elim) (fun j => j.1.elim) (fun j => j.1.elim) ∅

/-- The conditions of `stagedCx P s T`. Kind: definition. -/
abbrev chainΔ :=
  presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s) (P.place s)
    (famX P s s) (famEU P s s) T

/-- The per-place maps of the conditions. Kind: definition. -/
def flatψU : ∀ v', GHom ((flatΔ P s).U (flatPlaces P s hpl v')) ((chainΔ P s T).U v')
  | .inl w => sigHom (flatCond_old P s ⟨w.1, Or.inl w.2⟩ w.2)
  | .inr j => sigHom (chainPair_eq P s T hT j)

/-- The local complexes of `stagedFlat` (decomposition groups and restrictions). -/
abbrev flatGv := presGv C.K (P.S s) (P.S s) (fun j : Empty × Bool => j.1.elim)

abbrev flatLocMap := presLoc C.K (P.S s) (P.S s) (fun j : Empty × Bool => j.1.elim)

/-- The per-place maps of the local complexes (identities). Kind: definition. -/
def flatψL : ∀ v', GHom
    (localCx (StageRing s) (GKS C.K (P.S s)) (flatGv P s) (flatLocMap P s) (famM P s s)
      (flatPlaces P s hpl v'))
    (localCx (StageRing s) (GKS C.K (P.S s)) (presGv C.K (P.S₀ s) (P.S s) (P.place s))
      (presLoc C.K (P.S₀ s) (P.S s) (P.place s)) (famM P s s) v')
  | .inl _ => ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom _
  | .inr _ => ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom _

omit [(Ecurve ℓ).IsElliptic] in
theorem flatψL_bijective (v') (n : ℤ) :
    Function.Bijective ((flatψL P s hpl v').f n n rfl) := by
  rcases v' with w | j
  · exact Function.bijective_id
  · exact Function.bijective_id

theorem flatψU_bijective (v') (n : ℤ) :
    Function.Bijective ((flatψU P s T hT hpl v').f n n rfl) := by
  rcases v' with w | j
  · exact sigHom_bijective _ n
  · exact sigHom_bijective _ n

omit [(Ecurve ℓ).IsElliptic] in
theorem flat_hres (v') (i j : ℤ) (h : i = j)
    (a : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X i) :
    (flatψL P s hpl v').f j j rfl
        ((natHom (resCochains (k := StageRing s) (M := famM P s s)
          (flatLocMap P s (flatPlaces P s hpl v')))).f i j h a) =
      (natHom (resCochains (k := StageRing s) (M := famM P s s)
        (presLoc C.K (P.S₀ s) (P.S s) (P.place s) v'))).f i j h a := by
  rcases v' with w | j
  · rfl
  · rfl

theorem flat_hι (v') (i j : ℤ) (h : i = j)
    (u : ((flatΔ P s).U (flatPlaces P s hpl v')).X i) :
    (flatψL P s hpl v').f j j rfl (((flatΔ P s).i (flatPlaces P s hpl v')).f i j h u) =
      ((chainΔ P s T).i v').f i j h ((flatψU P s T hT hpl v').f i i rfl u) := by
  subst h
  rcases v' with w | j
  · exact (sigHom_comm (flatCond_old P s ⟨w.1, Or.inl w.2⟩ w.2) i u).symm
  · exact (sigHom_comm (chainPair_eq P s T hT j) i u).symm

/-- **The comparison of the old-full complex with the chain complex at a full support**
(tex 3433–3436, 4142–4194). Kind: definition. -/
def stagedFlatHom : GHom (stagedFlat P s) (stagedCx P s T) :=
  selReindex (GS := GKS C.K (P.S s)) (e := flatPlaces P s hpl) (Gv := flatGv P s)
    (loc := flatLocMap P s) (Gv' := presGv C.K (P.S₀ s) (P.S s) (P.place s))
    (loc' := presLoc C.K (P.S₀ s) (P.S s) (P.place s)) (M := famM P s s) (Δ := flatΔ P s)
    (Δ' := chainΔ P s T) (ψU := flatψU P s T hT hpl) (ψL := flatψL P s hpl)
    (hres := flat_hres P s hpl) (hι := flat_hι P s T hT hpl)

/-- **The comparison is bijective in each degree** (PROVED). -/
theorem stagedFlatHom_bijective (n : ℤ) :
    Function.Bijective ((stagedFlatHom P s T hT hpl).f n n rfl) :=
  selReindex_bijective (GS := GKS C.K (P.S s)) (e := flatPlaces P s hpl) (Gv := flatGv P s)
    (loc := flatLocMap P s) (Gv' := presGv C.K (P.S₀ s) (P.S s) (P.place s))
    (loc' := presLoc C.K (P.S₀ s) (P.S s) (P.place s)) (M := famM P s s) (Δ := flatΔ P s)
    (Δ' := chainΔ P s T) (ψU := flatψU P s T hT hpl) (ψL := flatψL P s hpl)
    (hres := flat_hres P s hpl) (hι := flat_hι P s T hT hpl)
    (flatψU_bijective P s T hT hpl) (flatψL_bijective P s hpl) n

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
