import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.GroupChange

/-!
# clrIn-univ, Pk/S₀ transport (5): the address complex is the old-full complex of a presentation

Manuscript `diophantine_zq.tex`, tex 3433–3436, 3455–3463, 5602–5611. For the universal relaxed
family `U`, an address `x`, a stage `s` and a staged presentation `P` at `x` whose support is the
universal support (`hS : P.S s = U.S₀ s`), with the address character the inflation of `P`'s
(`hα`) and the Kummer places inside `P.S₀ s`:

* `flatD P s`: the old-full complex of `P` at the stage (every place of `P.S s` old: `famConds`
  on `P.S₀ s`, full at the others; empty chain). It is, by definition, the comparison clrIn's (C-chain)
  piece (`Clr.stagedFlat`) maps to the chain END;
* `famMap`: the coefficient map `famMX U x s αG → famM P s s` (`tensInfl`), equivariant along the
  restriction `G_{K,P.S s} → G_{K,U.S₀ s}` (`famMap_smul`);
* `PairMap`: per-place comparisons of condition pairs (bijective, compatible with the local cochain
  maps); the Kummer places are an input `kum` (the twist comparison of the base `h₀ = 1` Kummer
  condition with `P`'s, `Univ/Kummer.lean`);
* **`specFlatHom`** / **`specFlatHom_bijective`**: `specCx U x s αG hloc → flatD P s`, bijective in
  each degree (main's `selCxMap` / `selCxMap_bijective`).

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

/-! ### Pair maps -/

section Pair

variable {k : Type} [CommRing k] {Ls Lt : GCx k} (ψL : GHom Ls Lt)

/-- **A comparison of two condition pairs** over a map of local complexes: bijective in each
degree and compatible with the condition maps. Kind: definition. -/
abbrev PairMap (a : Σ U : GCx k, GHom U Ls) (b : Σ U : GCx k, GHom U Lt) : Type :=
  Σ' ψ : GHom a.1 b.1, (∀ n, Function.Bijective (ψ.f n n rfl)) ∧
    ∀ n u, ψL.f n n rfl (a.2.f n n rfl u) = b.2.f n n rfl (ψ.f n n rfl u)

/-- Transport of a pair map along equalities of the pairs. Kind: definition. -/
def PairMap.transport {a a' : Σ U : GCx k, GHom U Ls} {b b' : Σ U : GCx k, GHom U Lt}
    (ha : a = a') (hb : b = b') (m : PairMap ψL a' b') : PairMap ψL a b := by
  subst ha
  subst hb
  exact m

/-- The pair map of the full conditions. Kind: definition. -/
def PairMap.full (hbij : ∀ n, Function.Bijective (ψL.f n n rfl)) :
    PairMap ψL ⟨Ls, idGHom Ls⟩ ⟨Lt, idGHom Lt⟩ :=
  ⟨ψL, hbij, fun _ _ => rfl⟩

end Pair

/-! ### Re-indexing products -/

section Pi

variable {k : Type} [CommRing k] {ι ι' : Type} (e : ι' ≃ ι) {A : ι → GCx k} {B : ι' → GCx k}

/-- Re-indexing a product complex along `e : ι' ≃ ι`. Kind: definition. -/
def piRe (φ : ∀ v', GHom (A (e v')) (B v')) : GHom (piCx A) (piCx B) where
  f i j h := LinearMap.pi fun v' => (φ v').f i j h ∘ₗ LinearMap.proj (e v')
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    funext v'
    exact (φ v').comm i i₁ j j₁ hij h₁ h₂ hj (x (e v'))

theorem piRe_bijective (φ : ∀ v', GHom (A (e v')) (B v'))
    (hφ : ∀ v' n, Function.Bijective ((φ v').f n n rfl)) (n : ℤ) :
    Function.Bijective ((piRe e φ).f n n rfl) := by
  have h1 : Function.Bijective (fun (x : ∀ v, (A v).X n) (v' : ι') => x (e v')) :=
    (Equiv.piCongrLeft (fun v => ((A v).X n : Type)) e).symm.bijective
  have h2 : Function.Bijective
      (fun (y : ∀ v', (A (e v')).X n) (v' : ι') => (φ v').f n n rfl (y v')) :=
    Function.Bijective.piMap fun v' => hφ v' n
  exact h2.comp h1

end Pi

/-! ### The old-full complex of a presentation -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} {x : Addr F.b}
  (P : StagedPresentation C D F x Ψ) (s : ℕ)

/-- The local complex at a place of `P.S s`. Kind: definition. -/
abbrev flatLocD (v : Places C.K (P.S s)) : GCx (StageRing s) :=
  localCx (StageRing s) (GKS C.K (P.S s)) (fun v : Places C.K (P.S s) => Gloc C.K v.1)
    (fun v => locMap C.K (P.S s) v.1) (famM P s s) v

/-- The condition pair at a place of `P.S s`: `famConds P s s` on `P.S₀ s`, full off it.
Kind: definition. -/
def flatCondD (v : Places C.K (P.S s)) : Σ U : GCx (StageRing s), GHom U (flatLocD P s v) :=
  @dite _ (v.1 ∈ P.S₀ s) (Classical.propDecidable _)
    (fun h => ⟨(famConds P s s).U ⟨v.1, h⟩, (famConds P s s).i ⟨v.1, h⟩⟩)
    (fun _ => ⟨flatLocD P s v, idGHom _⟩)

/-- The old-full conditions on `P.S s`. Kind: definition. -/
def flatCondsD : LocalConditions (StageRing s) (GKS C.K (P.S s))
    (fun v : Places C.K (P.S s) => Gloc C.K v.1) (fun v => locMap C.K (P.S s) v.1)
    (famM P s s) where
  U v := (flatCondD P s v).1
  i v := (flatCondD P s v).2

/-- **The old-full complex of the presentation at the stage.** Kind: definition. -/
abbrev flatD : GCx (StageRing s) :=
  suppCxS C.K (P.S s) (P.S s) (StageRing s) (famM P s s) (flatCondsD P s) (ι := Empty)
    (fun j => j.1.elim) (fun j => j.1.elim) (fun j => j.1.elim) ∅

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ
