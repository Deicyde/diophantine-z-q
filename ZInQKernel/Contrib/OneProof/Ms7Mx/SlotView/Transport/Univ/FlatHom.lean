import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.Flat

/-!
# clrIn-univ, Pk/S₀ transport (6): `specCx U x s ≅ flatD P s`

See `Univ/Flat.lean`. Hypotheses: `hS : P.S s = U.S₀ s` (the presentation's support is the
universal one); `hα` (the address character is the inflation of `P.alphaF s s`, from
`alphaAt_eq_inflate`); `hW₀` (full `2^s`-torsion over `K_{P.S₀ s}`); `hPkS : U.Pk ⊆ P.S₀ s`,
`hPkP : P.Pk = U.Pk`; and `kum`, the comparison of the base Kummer condition with `P`'s at every
Kummer place (`Univ/Kummer.lean`).

* `famMap`, `famMap_smul`, `famMap_bijective`; `famMapLoc`, `ψLv` (local cochain maps);
* `pm` (per-place pair maps: `kum` at `Pk`, the full conditions elsewhere);
* **`specFlatHom`**, **`specFlatHom_bijective`** (PROVED).

Kinds: definitions and PROVED. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ

open NumberField IsDedekindDomain TensorProduct CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Determinant (SignGroup sgnChar)
open ZInQ.Contrib.CloudB3RC53.Duality (baseChangeAct)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (selCxMap selCxMap_bijective)
open ZInQ.Manuscript.RC.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] RelaxedUnivPres.instFintype RelaxedUnivPres.instDecEq
  RelaxedUnivPres.fullInst RelaxedUnivPres.isOpenKer_alphaR RelaxedUnivPres.isOpenKer_alphaShapR
  RelaxedUnivPres.mcoefModuleR RelaxedUnivPres.mcoefSMulCommR
  RelaxedUnivPres.mcoefContinuousConstSMulR RelaxedUnivPres.isOpenKer_famCharR
attribute [local instance] isOpenKer_alphaAt mcoefModuleX mcoefSMulCommX mcoefContinuousConstSMulX

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} {x : Addr F.b}
  (U : RelaxedUnivPres C D F Ψ) (s : ℕ)
  (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ) [IsOpenKer αG] (hloc : U.Loc2NHypR s αG)
  (P : StagedPresentation C D F x Ψ) (hS : P.S s = U.S₀ s)
  (hW₀ : FullTorsion C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) (2 ^ s))

omit [(Ecurve ℓ).IsElliptic] in
include hS in
theorem hPS : P.S₀ s ⊆ U.S₀ s := (P.hS s).trans hS.le

/-! ### The coefficient map -/

/-- **The coefficient map** `famMX U x s αG → famM P s s` (`tensInfl`). Kind: definition. -/
def famMap : famMX U x s αG →ₗ[StageRing s] famM P s s where
  toFun m := tensInfl (hPS U s P hS) ((Ecurve ℓ).baseChange C.K) s hW₀ (HasFullTwoTorsion.full s)
    (show Acoef s ⊗[ℤ] TorsS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ) from m)
  map_add' _ _ := map_add _ _ _
  map_smul' r m := tensInfl_smul (hPS U s P hS) _ s hW₀ _ (Limits.stageEquiv s r) m

omit [IsOpenKer αG] in
theorem famMap_bijective : Function.Bijective (famMap U s αG P hS hW₀ (x := x)) :=
  (tensInfl (hPS U s P hS) ((Ecurve ℓ).baseChange C.K) s hW₀ (HasFullTwoTorsion.full s)).bijective

omit [IsOpenKer αG] in
/-- **The coefficient map is equivariant along the restriction** `G_{K,P.S s} → G_{K,U.S₀ s}`.
Kind: PROVED. -/
theorem famMap_smul
    (hα : alphaAt U x s αG = (P.alphaF s s).comp (inflMap C.K (hPS U s P hS)).toMonoidHom)
    (σ : GKS C.K (P.S s)) (m : famMX U x s αG) :
    famMap U s αG P hS hW₀ (inflMap C.K hS.ge σ • m) = σ • famMap U s αG P hS hW₀ m := by
  set τ := inflMap C.K (U.hS s) (inflMap C.K hS.ge σ)
  have hτ : inflMap C.K (hPS U s P hS) τ = inflMap C.K (P.hS s) σ := by
    simp only [τ, inflMap_comp]
  have hch : ((alphaAt U x s αG τ : (Acoef s)ˣ) : Acoef s) =
      ((P.alphaF s s (inflMap C.K (P.hS s) σ) : (Acoef s)ˣ) : Acoef s) := by
    rw [hα, ← hτ]
    rfl
  change tensInfl (hPS U s P hS) _ s hW₀ _ (((alphaAt U x s αG τ : (Acoef s)ˣ) : Acoef s) •
      baseChangeAct (Acoef s) _ τ
        (show Acoef s ⊗[ℤ] TorsS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)
          from m)) =
    ((P.alphaF s s (inflMap C.K (P.hS s) σ) : (Acoef s)ˣ) : Acoef s) • baseChangeAct (Acoef s) _
      (inflMap C.K (P.hS s) σ) (tensInfl (hPS U s P hS) _ s hW₀ _ m)
  rw [tensInfl_smul, tensInfl_baseChange, hτ, hch]

variable (hα : alphaAt U x s αG = (P.alphaF s s).comp (inflMap C.K (hPS U s P hS)).toMonoidHom)

/-! ### The local cochain maps -/

/-- The coefficient map on a decomposition group. Kind: definition. -/
def famMapLoc (v : Places C.K (P.S s)) :
    ResMod (locMap C.K (U.S₀ s) v.1) (famMX U x s αG) →ₗ[StageRing s]
      ResMod (locMap C.K (P.S s) v.1) (famM P s s) where
  toFun m := famMap U s αG P hS hW₀ m
  map_add' m m' := map_add (famMap U s αG P hS hW₀) m m'
  map_smul' r m := LinearMap.map_smul (famMap U s αG P hS hW₀) r m

omit [IsOpenKer αG] in
include hα in
theorem famMapLoc_smul (v : Places C.K (P.S s)) (g : Gloc C.K v.1)
    (m : ResMod (locMap C.K (U.S₀ s) v.1) (famMX U x s αG)) :
    famMapLoc U s αG P hS hW₀ v (ContinuousMonoidHom.id _ g • m) =
      g • famMapLoc U s αG P hS hW₀ v m := by
  change famMap U s αG P hS hW₀ (locMap C.K (U.S₀ s) v.1 g • (show famMX U x s αG from m)) =
    locMap C.K (P.S s) v.1 g • famMap U s αG P hS hW₀ (show famMX U x s αG from m)
  rw [← locMap_compat C.K hS.ge v.1 g]
  exact famMap_smul U s αG P hS hW₀ hα _ m

/-- **The local cochain map at a place.** Kind: definition. -/
def ψLv (v : Places C.K (P.S s)) :
    GHom (natCx (contCochains (StageRing s) (Gloc C.K v.1)
        (ResMod (locMap C.K (U.S₀ s) v.1) (famMX U x s αG))))
      (natCx (contCochains (StageRing s) (Gloc C.K v.1)
        (ResMod (locMap C.K (P.S s) v.1) (famM P s s)))) :=
  cochMapφ (ContinuousMonoidHom.id _) (famMapLoc U s αG P hS hW₀ v)
    (famMapLoc_smul U s αG P hS hW₀ hα v)

theorem ψLv_bijective (v : Places C.K (P.S s)) (n : ℤ) :
    Function.Bijective ((ψLv U s αG P hS hW₀ hα v).f n n rfl) :=
  cochMapφ_bijective (ContinuousMonoidHom.id _) (ContinuousMonoidHom.id _) (fun _ => rfl)
    (fun _ => rfl) (famMapLoc U s αG P hS hW₀ v) (famMapLoc_smul U s αG P hS hW₀ hα v)
    (by exact famMap_bijective U s αG P hS hW₀) n

/-! ### The per-place pair maps -/

/-- The place of `U.S₀ s` under a place of `P.S s`. Kind: definition. -/
abbrev plU (v : Places C.K (P.S s)) : Places C.K (U.S₀ s) := ⟨v.1, hS.le v.2⟩

/-- The address condition pair at the place. Kind: definition. -/
abbrev srcPair (v : Places C.K (P.S s)) :
    Σ V : GCx (StageRing s), GHom V (locAt C.K (U.S₀ s) (StageRing s) (famMX U x s αG)
      (plU U s P hS v)) :=
  ⟨(condAtX U x s αG hloc (plU U s P hS v)).U, (condAtX U x s αG hloc (plU U s P hS v)).i⟩

theorem srcPair_pos (v : Places C.K (P.S s)) (hk : v.1 ∈ U.Pk) :
    srcPair U s αG hloc P hS v = ⟨(U.condsR s s).U (plU U s P hS v),
      ghomComp (trLoc U x s αG hloc (plU U s P hS v) hk) ((U.condsR s s).i (plU U s P hS v))⟩ :=
  congrArg (fun c : CondAt C.K (U.S₀ s) (StageRing s) (famMX U x s αG) (plU U s P hS v) =>
    (⟨c.U, c.i⟩ : Σ V : GCx (StageRing s), GHom V _))
    (dite_eq_left_of_eq_true (eq_true hk) : condAtX U x s αG hloc (plU U s P hS v) = _)

theorem srcPair_neg (v : Places C.K (P.S s)) (hk : v.1 ∉ U.Pk) :
    srcPair U s αG hloc P hS v = ⟨locAt C.K (U.S₀ s) (StageRing s) (famMX U x s αG)
      (plU U s P hS v), idGHom _⟩ :=
  congrArg (fun c : CondAt C.K (U.S₀ s) (StageRing s) (famMX U x s αG) (plU U s P hS v) =>
    (⟨c.U, c.i⟩ : Σ V : GCx (StageRing s), GHom V _))
    (dite_eq_right_of_eq_false (eq_false hk) : condAtX U x s αG hloc (plU U s P hS v) = _)

theorem flatCondD_pos (v : Places C.K (P.S s)) (h : v.1 ∈ P.S₀ s) :
    flatCondD P s v = ⟨(famConds P s s).U ⟨v.1, h⟩, (famConds P s s).i ⟨v.1, h⟩⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

theorem flatCondD_neg (v : Places C.K (P.S s)) (h : v.1 ∉ P.S₀ s) :
    flatCondD P s v = ⟨flatLocD P s v, idGHom _⟩ :=
  dite_eq_right_of_eq_false (eq_false h)

theorem flatCondD_full (v : Places C.K (P.S s)) (h : v.1 ∈ P.S₀ s) (hk : v.1 ∉ P.Pk) :
    flatCondD P s v = ⟨flatLocD P s v, idGHom _⟩ :=
  (flatCondD_pos (P := P) (s := s) v h).trans
    (congrArg (fun c : CondAt C.K (P.S s) (StageRing s) (famM P s s) ⟨v.1, P.hS s h⟩ =>
      (⟨c.U, c.i⟩ : Σ V : GCx (StageRing s), GHom V _)) (famConds_full P s ⟨v.1, h⟩ hk))

/-- **The Kummer comparison at the Kummer places** (the input of `Univ/Kummer.lean`).
Kind: definition (Type). -/
abbrev KumMatches : Type :=
  ∀ (v : Places C.K (P.S s)) (hk : v.1 ∈ U.Pk) (h : v.1 ∈ P.S₀ s),
    PairMap (ψLv U s αG P hS hW₀ hα v)
      ⟨(U.condsR s s).U (plU U s P hS v),
        ghomComp (trLoc U x s αG hloc (plU U s P hS v) hk) ((U.condsR s s).i (plU U s P hS v))⟩
      ⟨(famConds P s s).U ⟨v.1, h⟩, (famConds P s s).i ⟨v.1, h⟩⟩

variable (hPkS : U.Pk ⊆ P.S₀ s) (hPkP : P.Pk = U.Pk)
  (kum : KumMatches U s αG hloc P hS hW₀ hα)

/-- **The per-place pair map**: `kum` at the Kummer places, the local cochain map elsewhere.
Kind: definition. -/
def pm (v : Places C.K (P.S s)) :
    PairMap (ψLv U s αG P hS hW₀ hα v) (srcPair U s αG hloc P hS v) (flatCondD P s v) :=
  @dite _ (v.1 ∈ U.Pk) (Classical.propDecidable _)
    (fun hk => PairMap.transport _ (srcPair_pos U s αG hloc P hS v hk)
      (flatCondD_pos (P := P) (s := s) v (hPkS hk)) (kum v hk (hPkS hk)))
    (fun hk => @dite _ (v.1 ∈ P.S₀ s) (Classical.propDecidable _)
      (fun h0 => PairMap.transport _ (srcPair_neg U s αG hloc P hS v hk)
        (flatCondD_full (P := P) (s := s) v h0 (hPkP ▸ hk))
        (PairMap.full _ (ψLv_bijective U s αG P hS hW₀ hα v)))
      (fun h0 => PairMap.transport _ (srcPair_neg U s αG hloc P hS v hk)
        (flatCondD_neg (P := P) (s := s) v h0)
        (PairMap.full _ (ψLv_bijective U s αG P hS hW₀ hα v))))

/-! ### The assembly -/

/-- The places of `P.S s` as places of `U.S₀ s` (with the empty chain). Kind: definition. -/
def placesEqv : Places C.K (P.S s) ⊕ (Empty × Bool) ≃ Places C.K (U.S₀ s) ⊕ (Empty × Bool) where
  toFun
    | .inl v => .inl ⟨v.1, hS.le v.2⟩
    | .inr j => j.1.elim
  invFun
    | .inl w => .inl ⟨w.1, hS.ge w.2⟩
    | .inr j => j.1.elim
  left_inv := by
    rintro (v | j)
    · rfl
    · exact j.1.elim
  right_inv := by
    rintro (w | j)
    · rfl
    · exact j.1.elim

/-- The source Selmer data (the address complex). Kind: definition. -/
abbrev srcData :=
  suppDataS C.K (U.S₀ s) (U.S₀ s) (StageRing s) (famMX U x s αG) (condsX U x s αG hloc)
    (ι := Empty) (pl0 (U.S₀ s)) (fun j => j.1.elim) (fun j => j.1.elim) ∅

/-- The target Selmer data (the old-full complex of `P`). Kind: definition. -/
abbrev tgtData :=
  suppDataS C.K (P.S s) (P.S s) (StageRing s) (famM P s s) (flatCondsD P s) (ι := Empty)
    (fun j => j.1.elim) (fun j => j.1.elim) (fun j => j.1.elim) ∅

/-- The map of global cochains. Kind: definition. -/
abbrev φG : GHom (srcData U s αG hloc (x := x)).G (tgtData (P := P) (s := s)).G :=
  cochMapφ (inflMap C.K hS.ge) (famMap U s αG P hS hW₀)
    (famMap_smul U s αG P hS hW₀ hα)

/-- The per-place condition maps. Kind: definition. -/
def ψUF (v' : Places C.K (P.S s) ⊕ (Empty × Bool)) :
    GHom ((presCondS C.K (U.S₀ s) (U.S₀ s) (StageRing s) (famMX U x s αG) (condsX U x s αG hloc)
        (ι := Empty) (pl0 (U.S₀ s)) (fun j => j.1.elim) (fun j => j.1.elim) ∅).U
          (placesEqv U s P hS v'))
      ((presCondS C.K (P.S s) (P.S s) (StageRing s) (famM P s s) (flatCondsD P s) (ι := Empty)
        (fun j => j.1.elim) (fun j => j.1.elim) (fun j => j.1.elim) ∅).U v') :=
  match v' with
  | .inl v => (pm U s αG hloc P hS hW₀ hα hPkS hPkP kum v).1
  | .inr j => j.1.elim

/-- The per-place local cochain maps. Kind: definition. -/
def ψLF (v' : Places C.K (P.S s) ⊕ (Empty × Bool)) :
    GHom (localCx (StageRing s) (GKS C.K (U.S₀ s)) (presGv C.K (U.S₀ s) (U.S₀ s) (pl0 (U.S₀ s)))
        (presLoc C.K (U.S₀ s) (U.S₀ s) (pl0 (U.S₀ s))) (famMX U x s αG) (placesEqv U s P hS v'))
      (localCx (StageRing s) (GKS C.K (P.S s))
        (presGv C.K (P.S s) (P.S s) (fun j : Empty × Bool => j.1.elim))
        (presLoc C.K (P.S s) (P.S s) (fun j : Empty × Bool => j.1.elim)) (famM P s s) v') :=
  match v' with
  | .inl v => ψLv U s αG P hS hW₀ hα v
  | .inr j => j.1.elim

/-- The map of local conditions. Kind: definition. -/
abbrev φU : GHom (srcData U s αG hloc (x := x)).U (tgtData (P := P) (s := s)).U :=
  piRe (placesEqv U s P hS) (ψUF U s αG hloc P hS hW₀ hα hPkS hPkP kum)

/-- The map of local cochains. Kind: definition. -/
abbrev φL : GHom (srcData U s αG hloc (x := x)).L (tgtData (P := P) (s := s)).L :=
  piRe (placesEqv U s P hS) (ψLF U s αG P hS hW₀ hα)

theorem hresF (i j : ℤ) (h : i = j) (a : (srcData U s αG hloc (x := x)).G.X i) :
    (φL U s αG hloc P hS hW₀ hα).f j j rfl ((srcData U s αG hloc (x := x)).res.f i j h a) =
      (tgtData (P := P) (s := s)).res.f i j h ((φG U s αG hloc P hS hW₀ hα).f i i rfl a) := by
  subst h
  funext v'
  rcases v' with v | j
  · rcases i with n | n
    · exact Subtype.ext (funext fun g => congrArg (fun y => famMap U s αG P hS hW₀ (a.1 y))
        (funext fun k => (locMap_compat C.K hS.ge v.1 (g k)).symm))
    · rfl
  · exact j.1.elim

theorem hιF (i j : ℤ) (h : i = j) (u : (srcData U s αG hloc (x := x)).U.X i) :
    (φL U s αG hloc P hS hW₀ hα).f j j rfl ((srcData U s αG hloc (x := x)).ι.f i j h u) =
      (tgtData (P := P) (s := s)).ι.f i j h
        ((φU U s αG hloc P hS hW₀ hα hPkS hPkP kum).f i i rfl u) := by
  subst h
  funext v'
  rcases v' with v | j
  · exact (pm U s αG hloc P hS hW₀ hα hPkS hPkP kum v).2.2 i (u (.inl (plU U s P hS v)))
  · exact j.1.elim

/-- **The address complex is the old-full complex of the presentation** (tex 3433–3436,
3455–3463, 5602–5611). Kind: definition. -/
def specFlatHom : GHom (specCx U x s αG hloc) (flatD P s) :=
  selCxMap (D₁ := srcData U s αG hloc (x := x)) (D₂ := tgtData (P := P) (s := s))
    (φG U s αG hloc P hS hW₀ hα) (φU U s αG hloc P hS hW₀ hα hPkS hPkP kum)
    (φL U s αG hloc P hS hW₀ hα) (hresF U s αG hloc P hS hW₀ hα)
    (hιF U s αG hloc P hS hW₀ hα hPkS hPkP kum)

/-- **The comparison is bijective in each degree.** Kind: PROVED. -/
theorem specFlatHom_bijective (n : ℤ) :
    Function.Bijective ((specFlatHom U s αG hloc P hS hW₀ hα hPkS hPkP kum).f n n rfl) :=
  selCxMap_bijective _ _ _ _ _
    (fun n => cochMapφ_bijective (inflMap C.K hS.ge) (inflMap C.K hS.le)
      (fun g => inflMap_iso_right hS g) (fun g => inflMap_iso_left hS g) _ _
      (famMap_bijective U s αG P hS hW₀) n)
    (fun n => piRe_bijective (placesEqv U s P hS) (ψUF U s αG hloc P hS hW₀ hα hPkS hPkP kum)
      (fun v' n => match v' with
        | .inl v => (pm U s αG hloc P hS hW₀ hα hPkS hPkP kum v).2.1 n
        | .inr j => j.1.elim) n)
    (fun n => piRe_bijective (placesEqv U s P hS) (ψLF U s αG P hS hW₀ hα)
      (fun v' n => match v' with
        | .inl v => ψLv_bijective U s αG P hS hW₀ hα v n
        | .inr j => j.1.elim) n) n

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ
