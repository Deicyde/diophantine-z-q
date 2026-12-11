import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv
import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilySpecIso

/-!
# clrIn-univ (a): the specialisation of the universal relaxed family at any address

Manuscript `diophantine_zq.tex`, tex 2789–2794 (`R_i = A_i[G]`, `α_i = χ_0 ε Ψ_i`), tex 3430–3440
("every sign character evaluates the universal character `ε` trivially on `G_{K_v}` … The
`A_i[G]` Kummer condition and its null-homotopy are consequently derived scalar extensions of the
fixed local data"), tex 5602–5611 (every constituent of the family is read off the sign evaluation
of the one family complex).

For a relaxed universal presentation `U`, a stage `s`, a family character `αG` over `G_{K,S₀ s}`
with `Loc2NHypR` and an address `x`:

* `alphaAt U x s αG`: the address character, the sign evaluation of `αG` at `x`;
* `famMX`: the scalar module `M_s` with the address character; `specMR`: `signEval_x ⊗ id`,
  semilinear and Galois-equivariant (`specMR_smul`, by construction of `alphaAt`);
* `condsX`: the address conditions — at the Kummer places the base (`h₀ = 1`) condition, carried to
  `famMX` by the identity of local cochains (`trLoc`: on `G_{K_v}`, `v ∣ 2N`, the two characters
  agree, `alphaR_eq_alphaAt`), the full condition elsewhere;
* `specCx U x s αG hloc`: the address complex (`suppCxS`, support `S₀ s`, empty chain);
* **`famSpecR`**: the specialisation chain map `famCxRG → specCx`, semilinear along `sgnEv x s`.
  The universal relaxed complex `famCxR` is `famCxRG` at `famCharR` (`famCxR_eq`, by `rfl`).

This is main's `famSpec` (`MsFamilySelmer/FamilyStage.lean`) without a staged presentation: none
exists at `x` when the graph places lie in the support and `x` has an unused prime.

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
open ZInQ.Manuscript.RC.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] RelaxedUnivPres.instFintype RelaxedUnivPres.instDecEq
  RelaxedUnivPres.fullInst RelaxedUnivPres.isOpenKer_alphaR RelaxedUnivPres.isOpenKer_alphaShapR
  RelaxedUnivPres.mcoefModuleR RelaxedUnivPres.mcoefSMulCommR
  RelaxedUnivPres.mcoefContinuousConstSMulR RelaxedUnivPres.isOpenKer_famCharR

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q}

/-- The empty chain-place map. Kind: definition. -/
abbrev pl0 (S : Set (HeightOneSpectrum (𝓞 C.K))) : Empty × Bool → Places C.K S :=
  fun j => j.1.elim

variable (U : RelaxedUnivPres C D F Ψ) (x : Addr F.b) (s : ℕ)
  (αG : GKS C.K (U.S₀ s) →* (FamRingA s F.b)ˣ)

/-- **The address character** `signEval_x ∘ αG` (tex 2789–2794). Kind: definition. -/
abbrev alphaAt : GKS C.K (U.S₀ s) →* (Acoef s)ˣ :=
  (Units.map (Determinant.signEval (O := Acoef s) (sgnChar x)).toMonoidHom).comp αG

variable [IsOpenKer αG]

omit [(Ecurve ℓ).IsElliptic] in
theorem isOpenKer_alphaAt : IsOpenKer (alphaAt U x s αG) := isOpenKer_map αG _

attribute [local instance] isOpenKer_alphaAt

/-- The scalar module at the address character over the stage ring. Kind: definition. -/
@[instance_reducible] def mcoefModuleX :
    Module (StageRing s) (Mcoef C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaAt U x s αG)) :=
  stageCompModule s (alphaAt U x s αG) _

attribute [local instance] mcoefModuleX

omit [(Ecurve ℓ).IsElliptic] [IsOpenKer αG] in
theorem mcoefSMulCommX : SMulCommClass (GKS C.K (U.S₀ s)) (StageRing s)
    (Mcoef C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaAt U x s αG)) :=
  stageComp_smulCommClass s (alphaAt U x s αG) _

omit [(Ecurve ℓ).IsElliptic] [IsOpenKer αG] in
theorem mcoefContinuousConstSMulX : ContinuousConstSMul (StageRing s)
    (Mcoef C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaAt U x s αG)) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

attribute [local instance] mcoefSMulCommX mcoefContinuousConstSMulX

/-- **The scalar module at the address** `M_s(α_x)`. Kind: definition. -/
abbrev famMX : Type := MinS (U.hS s) ((Ecurve ℓ).baseChange C.K) s (alphaAt U x s αG)

/-- **The specialisation `famMGR → famMX` at the address** (tex 2789–2794): `signEval_x ⊗ id`.
Kind: definition. -/
def specMR : U.famMGR s αG →ₛₗ[(sgnEv x s).toRingHom] famMX U x s αG where
  toFun m := specT (s := s) _ (sgnChar x) m
  map_add' m m' := map_add _ m m'
  map_smul' r m := by
    change specT _ (sgnChar x) (famRingEquiv s F.b r •
        (show FamRingA s F.b ⊗[ℤ] TorsS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K)
          ((2 ^ s : ℕ) : ℤ) from m)) =
      Limits.stageEquiv s (Determinant.signEval (sgnChar x) r) • specT _ (sgnChar x) m
    rw [specT_smul, stageEquiv_signEval]

omit [(Ecurve ℓ).IsElliptic] [IsOpenKer αG] in
/-- **The specialisation is Galois-equivariant** (by construction of `alphaAt`). Kind: PROVED. -/
theorem specMR_smul (σ : GKS C.K (U.S₀ s)) (m : U.famMGR s αG) :
    specMR U x s αG (σ • m) = σ • specMR U x s αG m := by
  change specT _ (sgnChar x) (CoefMod.act (FamRingA s F.b) αG _ (inflMap C.K (U.hS s) σ) m) =
    CoefMod.act (Acoef s) (alphaAt U x s αG) _ (inflMap C.K (U.hS s) σ) (specT _ (sgnChar x) m)
  set τ := inflMap C.K (U.hS s) σ
  have hτ : Determinant.signEval (O := Acoef s) (sgnChar x)
      ((αG τ : (FamRingA s F.b)ˣ) : FamRingA s F.b) =
      ((alphaAt U x s αG τ : (Acoef s)ˣ) : Acoef s) := rfl
  change specT _ (sgnChar x) (((αG τ : (FamRingA s F.b)ˣ) : FamRingA s F.b) •
      baseChangeAct (FamRingA s F.b) _ τ (show FamRingA s F.b ⊗[ℤ] TorsS C.K (U.S₀ s)
        ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ) from m)) =
    ((alphaAt U x s αG τ : (Acoef s)ˣ) : Acoef s) • baseChangeAct (Acoef s) _ τ
      (specT _ (sgnChar x) m)
  rw [specT_smul, specT_baseChange, hτ]

/-- The specialisation on a restricted module. Kind: definition. -/
def specResR {H : Type} [Group H] [TopologicalSpace H] (ψ : H →ₜ* GKS C.K (U.S₀ s)) :
    ResMod ψ (U.famMGR s αG) →ₛₗ[(sgnEv x s).toRingHom] ResMod ψ (famMX U x s αG) where
  toFun m := specMR U x s αG m
  map_add' m m' := map_add (specMR U x s αG) m m'
  map_smul' r m := LinearMap.map_smulₛₗ (specMR U x s αG) r m

omit [(Ecurve ℓ).IsElliptic] [IsOpenKer αG] in
theorem specResR_smul {H : Type} [Group H] [TopologicalSpace H] (ψ : H →ₜ* GKS C.K (U.S₀ s))
    (g : H) (m : ResMod ψ (U.famMGR s αG)) :
    specResR U x s αG ψ (g • m) = g • specResR U x s αG ψ m :=
  specMR_smul U x s αG (ψ g) m

/-- The local cochain specialisation at a place. Kind: definition. -/
abbrev specLocR (w : Places C.K (U.S₀ s)) :
    GSHom (sgnEv x s).toRingHom
      (locAt C.K (U.S₀ s) (FamRing s F.b) (U.famMGR s αG) w)
      (locAt C.K (U.S₀ s) (StageRing s) (famMX U x s αG) w) :=
  natSHom (B := FamRing s F.b) (A := StageRing s) (G := Gloc C.K w.1)
    (M := ResMod (locMap C.K (U.S₀ s) w.1) (U.famMGR s αG))
    (N := ResMod (locMap C.K (U.S₀ s) w.1) (famMX U x s αG)) (sgnEv x s).toRingHom
    (specResR U x s αG (locMap C.K (U.S₀ s) w.1)) (specResR_smul U x s αG (locMap C.K (U.S₀ s) w.1))

/-! ### The Kummer places: the base condition carried to the address module -/

omit [(Ecurve ℓ).IsElliptic] [IsOpenKer αG] in
/-- **Above `2N` the address character is the base character** (tex 3433–3436). Kind: PROVED. -/
theorem alphaR_eq_alphaAt (hloc : U.Loc2NHypR s αG) (v : Places C.K (U.S₀ s)) (hv : v.1 ∈ U.Pk)
    (g : Gloc C.K v.1) :
    U.alphaR s s (locMap C.K (U.S₀ s) v.1 g) = alphaAt U x s αG (locMap C.K (U.S₀ s) v.1 g) := by
  ext
  change _ = Determinant.signEval (O := Acoef s) (sgnChar x)
    ((αG (locMap C.K (U.S₀ s) v.1 g) : (FamRingA s F.b)ˣ) : FamRingA s F.b)
  rw [hloc v hv g]
  exact (signEval_algebraMap _ _).symm

/-- The identity of the coefficients, from the base module to the address module, on a
decomposition group above `2N`. Kind: definition. -/
def trLin (v : Places C.K (U.S₀ s)) :
    ResMod (locMap C.K (U.S₀ s) v.1) (U.famMR s s) →ₗ[StageRing s]
      ResMod (locMap C.K (U.S₀ s) v.1) (famMX U x s αG) where
  toFun m := (show Acoef s ⊗[ℤ] TorsS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)
    from m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [(Ecurve ℓ).IsElliptic] [IsOpenKer αG] in
theorem trLin_smul (hloc : U.Loc2NHypR s αG) (v : Places C.K (U.S₀ s)) (hv : v.1 ∈ U.Pk)
    (g : Gloc C.K v.1) (m : ResMod (locMap C.K (U.S₀ s) v.1) (U.famMR s s)) :
    trLin U x s αG v (ContinuousMonoidHom.id _ g • m) = g • trLin U x s αG v m := by
  set τ := inflMap C.K (U.hS s) (locMap C.K (U.S₀ s) v.1 g)
  have hτ' : τ = locMap C.K (U.S₀ s) v.1 g := locMap_compat C.K (U.hS s) v.1 g
  have hτ : ((U.alphaR s s τ : (Acoef s)ˣ) : Acoef s) =
      ((alphaAt U x s αG τ : (Acoef s)ˣ) : Acoef s) := by
    rw [hτ', alphaR_eq_alphaAt U x s αG hloc v hv g]
  change ((U.alphaR s s τ : (Acoef s)ˣ) : Acoef s) • baseChangeAct (Acoef s) _ τ
      (show Acoef s ⊗[ℤ] TorsS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ) from m) =
    ((alphaAt U x s αG τ : (Acoef s)ˣ) : Acoef s) • baseChangeAct (Acoef s) _ τ
      (show Acoef s ⊗[ℤ] TorsS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ) from m)
  rw [hτ]

/-- **The identity of local cochains above `2N`**, base module to address module. Kind:
definition. -/
def trLoc (hloc : U.Loc2NHypR s αG) (v : Places C.K (U.S₀ s)) (hv : v.1 ∈ U.Pk) :
    GHom (locAt C.K (U.S₀ s) (StageRing s) (U.famMR s s) v)
      (locAt C.K (U.S₀ s) (StageRing s) (famMX U x s αG) v) :=
  natHom (contCochainsMap (ContinuousMonoidHom.id _) (trLin U x s αG v)
    continuous_of_discreteTopology (trLin_smul U x s αG hloc v hv))

/-! ### The address conditions and the address complex -/

/-- **The address condition at `v ∈ S₀ s`**: the base Kummer condition carried by `trLoc` above
`2N`, the full condition elsewhere. Kind: definition. -/
def condAtX (hloc : U.Loc2NHypR s αG) (v : Places C.K (U.S₀ s)) :
    CondAt C.K (U.S₀ s) (StageRing s) (famMX U x s αG) v :=
  @dite _ (v.1 ∈ U.Pk) (Classical.propDecidable _)
    (fun hv => ⟨(U.condsR s s).U v, ghomComp (trLoc U x s αG hloc v hv) ((U.condsR s s).i v)⟩)
    (fun _ => fullAt C.K (U.S₀ s) (StageRing s) (famMX U x s αG) v)

/-- The address conditions. Kind: definition. -/
def condsX (hloc : U.Loc2NHypR s αG) :
    LocalConditions (StageRing s) (GKS C.K (U.S₀ s))
      (fun v : Places C.K (U.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (U.S₀ s) v.1)
      (famMX U x s αG) where
  U v := (condAtX U x s αG hloc v).U
  i v := (condAtX U x s αG hloc v).i

/-- **The address complex** of the universal relaxed family at `x` (support `S₀ s`, empty chain).
Kind: definition. -/
abbrev specCx (hloc : U.Loc2NHypR s αG) : GCx (StageRing s) :=
  suppCxS C.K (U.S₀ s) (U.S₀ s) (StageRing s) (famMX U x s αG) (condsX U x s αG hloc)
    (ι := Empty) (pl0 (U.S₀ s)) (fun j => j.1.elim) (fun j => j.1.elim) ∅

/-- The universal relaxed complex for a general family character. Kind: definition. -/
abbrev famCxRG (hloc : U.Loc2NHypR s αG) : GCx (FamRing s F.b) :=
  suppCxS C.K (U.S₀ s) (U.S₀ s) (FamRing s F.b) (U.famMGR s αG) (U.condsGR s αG hloc)
    (ι := Empty) (pl0 (U.S₀ s)) (fun j => j.1.elim) (fun j => j.1.elim) ∅

omit [IsOpenKer αG] in
theorem famCxR_eq (sq : F.Q → KS C.K (U.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (U.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (hloc : U.Loc2NHypR s (U.famCharR s sq hsq hsq0)) :
    U.famCxR s sq hsq hsq0 hloc = famCxRG U s (U.famCharR s sq hsq hsq0) hloc := rfl

/-! ### The specialisation of the conditions -/

/-- Transport of a condition specialisation along equalities of conditions. Kind: definition. -/
def transportSpecR (w : Places C.K (U.S₀ s))
    (c c' : CondAt C.K (U.S₀ s) (FamRing s F.b) (U.famMGR s αG) w) (hc : c = c')
    (d d' : CondAt C.K (U.S₀ s) (StageRing s) (famMX U x s αG) w) (hd : d = d')
    (Fc : Σ' Fm : GSHom (sgnEv x s).toRingHom c'.U d'.U,
      ∀ n y, (specLocR U x s αG w).f n (c'.i.f n n rfl y) = d'.i.f n n rfl (Fm.f n y)) :
    Σ' Fm : GSHom (sgnEv x s).toRingHom c.U d.U,
      ∀ n y, (specLocR U x s αG w).f n (c.i.f n n rfl y) = d.i.f n n rfl (Fm.f n y) := by
  subst hc
  subst hd
  exact Fc

/-- The specialisation to the base module on a decomposition group above `2N` (the inverse of the
scalar inclusion). Kind: definition. -/
def specRes0 (v : Places C.K (U.S₀ s)) :
    ResMod (locMap C.K (U.S₀ s) v.1) (U.famMGR s αG) →ₛₗ[(sgnEv x s).toRingHom]
      ResMod (locMap C.K (U.S₀ s) v.1) (U.famMR s s) where
  toFun m := specT (s := s) _ (sgnChar x)
    (show FamRingA s F.b ⊗[ℤ] TorsS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)
      from m)
  map_add' m m' := map_add _ m m'
  map_smul' r m := by
    change specT _ (sgnChar x) (famRingEquiv s F.b r •
        (show FamRingA s F.b ⊗[ℤ] TorsS C.K (U.S₀ s) ((Ecurve ℓ).baseChange C.K)
          ((2 ^ s : ℕ) : ℤ) from m)) =
      Limits.stageEquiv s (Determinant.signEval (sgnChar x) r) • specT _ (sgnChar x) m
    rw [specT_smul, stageEquiv_signEval]

omit [(Ecurve ℓ).IsElliptic] [IsOpenKer αG] in
theorem specRes0_kumIotaR (v : Places C.K (U.S₀ s))
    (m : ResMod (locMap C.K (U.S₀ s) v.1) (U.famMR s s)) :
    specRes0 U x s αG v (U.kumIotaR s αG (locMap C.K (U.S₀ s) v.1) m) = m :=
  specT_iotaT _ (sgnChar x) m

omit [(Ecurve ℓ).IsElliptic] in
/-- The local specialisation above `2N` factors through the base module (both are `specT`
pointwise). Kind: PROVED. -/
theorem specLocR_eq_trLoc (hloc : U.Loc2NHypR s αG) (v : Places C.K (U.S₀ s)) (hv : v.1 ∈ U.Pk) :
    ∀ (n : ℤ) (z : (locAt C.K (U.S₀ s) (FamRing s F.b) (U.famMGR s αG) v).X n),
      (specLocR U x s αG v).f n z =
        (trLoc U x s αG hloc v hv).f n n rfl (natSemi (sgnEv x s).toRingHom (specRes0 U x s αG v) n z)
  | Int.ofNat _, _ => Subtype.ext (funext fun _ => rfl)
  | Int.negSucc _, _ => rfl

/-- The specialisation of the base Kummer condition above `2N` (tex 3430–3440). Kind: definition
(with its PROVED compatibility). -/
def kumSpecR (hloc : U.Loc2NHypR s αG) (v : Places C.K (U.S₀ s)) (hv : v.1 ∈ U.Pk) :
    Σ' Fm : GSHom (sgnEv x s).toRingHom (U.bcCondR s αG hloc v hv).U ((U.condsR s s).U v),
      ∀ n y, (specLocR U x s αG v).f n ((U.bcCondR s αG hloc v hv).i.f n n rfl y) =
        (ghomComp (trLoc U x s αG hloc v hv) ((U.condsR s s).i v)).f n n rfl (Fm.f n y) :=
  ⟨bcSpec (B := FamRing s F.b) (sgnEv x s) ((U.condsR s s).U v), fun n y => by
    have h1 := kappa_spec (A := StageRing s) (B := FamRing s F.b) (G := Gloc C.K v.1)
      (M₀ := ResMod (locMap C.K (U.S₀ s) v.1) (U.famMR s s))
      (M := ResMod (locMap C.K (U.S₀ s) v.1) (U.famMGR s αG))
      (U.kumIotaR s αG (locMap C.K (U.S₀ s) v.1)) (sgnEv x s)
      (specRes0 U x s αG v) (specRes0_kumIotaR U x s αG v) n
      ((bcHom ((U.condsR s s).i v)).f n n rfl y)
    have h2 := bcSpec_bcHom (B := FamRing s F.b) (sgnEv x s) ((U.condsR s s).i v) n y
    exact (specLocR_eq_trLoc U x s αG hloc v hv n _).trans
      (congrArg ((trLoc U x s αG hloc v hv).f n n rfl) (h1.trans h2))⟩

open scoped Classical in
/-- **The specialisation of the old conditions** (tex 3430–3440). Kind: definition (with its PROVED
compatibility). -/
def oldSpecR (hloc : U.Loc2NHypR s αG) (v : Places C.K (U.S₀ s)) :
    Σ' Fm : GSHom (sgnEv x s).toRingHom (U.condAtR s αG hloc v).U (condAtX U x s αG hloc v).U,
      ∀ n y, (specLocR U x s αG v).f n ((U.condAtR s αG hloc v).i.f n n rfl y) =
        (condAtX U x s αG hloc v).i.f n n rfl (Fm.f n y) :=
  if hv : v.1 ∈ U.Pk then
    transportSpecR U x s αG v _ (U.bcCondR s αG hloc v hv)
      (by simp only [RelaxedUnivPres.condAtR, hv, dite_true]) _
      ⟨(U.condsR s s).U v, ghomComp (trLoc U x s αG hloc v hv) ((U.condsR s s).i v)⟩
      (by simp only [condAtX, hv, dite_true]) (kumSpecR U x s αG hloc v hv)
  else
    transportSpecR U x s αG v _ (fullAt C.K (U.S₀ s) (FamRing s F.b) (U.famMGR s αG) v)
      (by simp only [RelaxedUnivPres.condAtR, hv, dite_false]) _
      (fullAt C.K (U.S₀ s) (StageRing s) (famMX U x s αG) v)
      (by simp only [condAtX, hv, dite_false]) ⟨specLocR U x s αG v, fun _ _ => rfl⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- **The specialisation commutes with the restrictions** (tex 3426–3440). Kind: PROVED. -/
theorem resCompatR (v : Places C.K (U.S₀ s) ⊕ (Empty × Bool)) :
    ∀ (n : ℤ) (y : natX (contCochains (FamRing s F.b) (GKS C.K (U.S₀ s)) (U.famMGR s αG)) n),
      natSemi (sgnEv x s).toRingHom
          (specResR U x s αG (presLoc C.K (U.S₀ s) (U.S₀ s) (pl0 (U.S₀ s)) v)) n
          ((natHom (resCochains (k := FamRing s F.b) (M := U.famMGR s αG)
            (presLoc C.K (U.S₀ s) (U.S₀ s) (pl0 (U.S₀ s)) v))).f n n rfl y) =
        (natHom (resCochains (k := StageRing s) (M := famMX U x s αG)
            (presLoc C.K (U.S₀ s) (U.S₀ s) (pl0 (U.S₀ s)) v))).f n n rfl
          (natSemi (sgnEv x s).toRingHom (specMR U x s αG) n y)
  | Int.ofNat _, _ => Subtype.ext (funext fun _ => rfl)
  | Int.negSucc _, _ => rfl

/-- **The specialisation of the universal relaxed family at the address `x`** (tex 2789–2794,
3426–3440, 5602–5611): `signEval_x ⊗ id` on the global and local cochains, `oldSpecR` on the old
conditions; semilinear along `sgnEv x s`. PROVED a chain map. Kind: definition. -/
def famSpecR (hloc : U.Loc2NHypR s αG) :
    GSHom (sgnEv x s).toRingHom (famCxRG U s αG hloc) (specCx U x s αG hloc) :=
  GSHom.sel
    (natSHom (B := FamRing s F.b) (A := StageRing s) (G := GKS C.K (U.S₀ s))
      (M := U.famMGR s αG) (N := famMX U x s αG) (sgnEv x s).toRingHom (specMR U x s αG)
      (specMR_smul U x s αG))
    (GSHom.pi fun v => match v with
      | .inl v₀ => (oldSpecR U x s αG hloc v₀).1
      | .inr j => j.1.elim)
    (GSHom.pi fun v => natSHom (B := FamRing s F.b) (A := StageRing s)
      (G := presGv C.K (U.S₀ s) (U.S₀ s) (pl0 (U.S₀ s)) v)
      (M := ResMod (presLoc C.K (U.S₀ s) (U.S₀ s) (pl0 (U.S₀ s)) v) (U.famMGR s αG))
      (N := ResMod (presLoc C.K (U.S₀ s) (U.S₀ s) (pl0 (U.S₀ s)) v) (famMX U x s αG))
      (sgnEv x s).toRingHom
      (specResR U x s αG (presLoc C.K (U.S₀ s) (U.S₀ s) (pl0 (U.S₀ s)) v))
      (specResR_smul U x s αG (presLoc C.K (U.S₀ s) (U.S₀ s) (pl0 (U.S₀ s)) v)))
    (fun n y => funext fun v => by
      exact resCompatR U x s αG v n y)
    (fun n y => funext fun v => match v with
      | .inl v₀ => by exact (oldSpecR U x s αG hloc v₀).2 n (y (.inl v₀))
      | .inr j => j.1.elim)

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ
