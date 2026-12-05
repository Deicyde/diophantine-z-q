import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.SwitchStage
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Prints
import ZInQKernel.Contrib.CloudB3RC53.GenuineInst.UrFactorization
import ZInQKernel.Contrib.CloudB3RC53.TameModel.UnramifiedQIso
import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.DualQuasiIso
import ZInQKernel.Contrib.RC53Assist.ResidualBounds.StageBounds
import ZInQKernel.Contrib.RC53Assist.StageCone.GenuineModel

/-!
# si · D2.c′: the bridge from D1's support-change target to the genuine moving-pair complex (I)

Manuscript `diophantine_zq.tex`, tex 3470–3498 (Nekovář 7.8.8(ii) and the unramified condition):
D1's `galoisSupportData … .Dp` puts the conditions `C^•_cont(G_q/I_q, M)` at the new places
`q ∈ S' − S` (Nekovář's form), while main's genuine moving-pair complex `movCx ∅` puts
`[M --Φ_w − 1--> M]`. This file builds the first half of the bridge:

* `oldΔ`: D1's old conditions transported to `G_{K,S'}` (literally `Dp`'s old part, `oldCondNew`);
* `midΔ`: the conditions of `movCx ∅` with `C^•_cont(G_w/I_w, M)` at `w`, `w̄`;
* `midIncl` (main's `changeIncl` of `midCond`): `movCx ∅ → selCx (midΔ)`, induced by main's
  `urSelf` at `w`, `w̄` and the identity elsewhere;
* **`midIncl_quasiIso`**: it is a quasi-isomorphism (main's proved `urSelf_galois_quasiIso`,
  `urToLocal_eq_urSelf_comp`, `urToLocal_galois_injective`; no new input).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseD2

open CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open scoped ZeroObject
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules (urRep urId urId_compat newPlace InflMod)
open ZInQ.Manuscript.RC.Limits (SplitInclusion)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frob eUr resUr)
open ZInQ.Contrib.CloudB3RC53.RankCounts (GUr)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom selCx)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC idGHom ghomComp)

attribute [local instance] TopRep.distribMulAction

/-! ### A quasi-isomorphism criterion -/

section Criterion

variable {k : Type} [CommRing k]

/-- **The first map of a short exact sequence of complexes is a quasi-isomorphism when the
third term is acyclic** (the converse of Mathlib's `ShortExact.acyclic_X₃`): compare with
`0 → X₂ = X₂ → 0 → 0` (`quasiIso_τ₁`). Kind: PROVED. -/
theorem quasiIso_f_of_acyclic {T : ShortComplex (CochainComplex (ModuleCat.{0} k) ℤ)}
    (hT : T.ShortExact) (h : T.X₃.Acyclic) : QuasiIso T.f := by
  let T' : ShortComplex (CochainComplex (ModuleCat.{0} k) ℤ) :=
    ShortComplex.mk (𝟙 T.X₂) (0 : T.X₂ ⟶ (0 : CochainComplex (ModuleCat.{0} k) ℤ)) (by simp)
  have hT' : T'.ShortExact :=
    ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_epi T' rfl).mpr inferInstance)
      inferInstance ((Limits.isZero_zero _).epi _)
  let φ : T ⟶ T' := { τ₁ := T.f, τ₂ := 𝟙 T.X₂, τ₃ := 0 }
  have h0 : (0 : CochainComplex (ModuleCat.{0} k) ℤ).Acyclic :=
    HomologicalComplex.acyclic_of_isZero _ (Limits.isZero_zero _)
  exact ZInQ.Contrib.CloudB3RC53.SelmerDuality.quasiIso_τ₁ φ hT hT' inferInstance
    (ZInQ.Contrib.CloudB3RC53.SelmerDuality.quasiIso_of_acyclic φ.τ₃ h h0)

/-- **The quotient of a termwise injective quasi-isomorphism is acyclic** (Mathlib's
`ShortExact.acyclic_X₃` on main's `quotSES`). Kind: PROVED. -/
theorem quotCx_acyclic {A B : GCx k} (φ : GHom A B)
    (hinj : ∀ n, Function.Injective (φ.f n n rfl)) (hq : QuasiIso (GHom.toCC φ)) :
    (quotCx φ).toCC.Acyclic :=
  (quotSES_shortExact φ hinj).acyclic_X₃ hq

/-- The homology of an acyclic complex is zero. Kind: PROVED. -/
theorem homology_subsingleton_of_acyclic {C : CochainComplex (ModuleCat.{0} k) ℤ}
    (h : C.Acyclic) (n : ℤ) : Subsingleton (C.homology n) :=
  ModuleCat.subsingleton_of_isZero ((h n).isZero_homology)

/-- A complex with zero homology is acyclic. Kind: PROVED. -/
theorem acyclic_of_homology_subsingleton {C : CochainComplex (ModuleCat.{0} k) ℤ}
    (h : ∀ n, Subsingleton (C.homology n)) : C.Acyclic := fun n =>
  (HomologicalComplex.exactAt_iff_isZero_homology C n).mpr
    (ModuleCat.isZero_of_subsingleton _)

/-- The identity chain map is a quasi-isomorphism. Kind: PROVED. -/
theorem quasiIso_toCC_idGHom (A : GCx k) : QuasiIso (GHom.toCC (idGHom A)) := by
  have h : GHom.toCC (idGHom A) = 𝟙 A.toCC := by
    ext n x
    rfl
  rw [h]
  infer_instance

/-- A chain map bijective in each degree is an isomorphism, hence a quasi-isomorphism.
Kind: PROVED. -/
theorem quasiIso_toCC_of_bijective {A B : GCx k} (g : GHom A B)
    (h : ∀ n, Function.Bijective (g.f n n rfl)) : QuasiIso (GHom.toCC g) := by
  have : ∀ n, IsIso ((GHom.toCC g).f n) := fun n =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (h n)
  have : IsIso (GHom.toCC g) := HomologicalComplex.Hom.isIso_of_components _
  infer_instance

/-- `toCC` of a composite. Kind: PROVED. -/
theorem toCC_ghomComp {A B C : GCx k} (f : GHom A B) (g : GHom B C) :
    GHom.toCC (ghomComp f g) = GHom.toCC f ≫ GHom.toCC g := by
  ext n x
  rfl

end Criterion

/-! ### The unramified condition through `urSelf` -/

section UrSelf

variable (K : Type) [Field K] [NumberField K] (S' : Set (HeightOneSpectrum (𝓞 K)))
  {k : Type} [CommRing k] [TopologicalSpace k]
  {M' : Type} [AddCommGroup M'] [Module k M'] [DistribMulAction (GKS K S') M']
  [SMulCommClass (GKS K S') k M'] [TopologicalSpace M'] [DiscreteTopology M']
  [ContinuousSMul (GKS K S') M']

/-- **The genuine unramified condition factors through `urSelf`** (main's
`urToLocal_eq_urSelf_comp` at a place of a number field): `urToLocal_galois = urSelf ≫ inflCC`.
Kind: PROVED. -/
theorem urToLocal_galois_eq (w : Places K S') (X : TopRep.{0} k (GUr K w.1))
    [ContinuousSMul (GUr K w.1) X.V] [DiscreteTopology X.V] [Finite X.V] (f : X.V →ₗ[k] M')
    (hf : ∀ (g : Gloc K w.1) (x : X.V), f (resUr K w.1 g • x) = locMap K S' w.1 g • f x) :
    urToLocal_galois K S' w X f hf =
      ZInQ.Contrib.CloudB3RC53.TameModel.urSelf (eUr K w.1) X ≫
        ZInQ.Contrib.CloudB3RC53.GenuineInst.inflCC (M := ResMod (locMap K S' w.1) M')
          (resUr K w.1) X f hf :=
  @ZInQ.Contrib.CloudB3RC53.GenuineInst.urToLocal_eq_urSelf_comp k _ _ (Gloc K w.1) _ _ _
    (GUr K w.1) _ _ _ (eUr K w.1) (resUr K w.1) X _ _ _ (ResMod (locMap K S' w.1) M') _ _ _
    (instSMulCommClassResMod (locMap K S' w.1) M') _ _ _ f hf

/-- **`urSelf` is termwise injective** when `f` is: its composite `urToLocal_galois` with the
inflation is (main's `urToLocal_galois_injective`). Kind: PROVED. -/
theorem urSelf_f_injective (w : Places K S') (X : TopRep.{0} k (GUr K w.1))
    [ContinuousSMul (GUr K w.1) X.V] [DiscreteTopology X.V] [Finite X.V] (f : X.V →ₗ[k] M')
    (hf : ∀ (g : Gloc K w.1) (x : X.V), f (resUr K w.1 g • x) = locMap K S' w.1 g • f x)
    (hfinj : Function.Injective f) (n : ℤ) :
    Function.Injective ((ZInQ.Contrib.CloudB3RC53.TameModel.urSelf (eUr K w.1) X).f n).hom := by
  have h := urToLocal_galois_injective K S' w X f hf hfinj n
  rw [urToLocal_galois_eq] at h
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp] at h
  exact Function.Injective.of_comp h

end UrSelf

attribute [local instance] TopRep.smulCommClass

/-! ### The conditions of the bridge -/

section Mid

variable (K : Type) [Field K] [NumberField K] {S S' : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S ⊆ S') (k : Type) [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  (M : Type) [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (GKS K S) M] [Finite M]
  (w wb : Places K S') (hw : w.1 ∉ S) (hwb : wb.1 ∉ S)
  (Δ : LocalConditions k (GKS K S) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) M)

/-- **The old conditions over `G_{K,S'}`**: D1's conditions `Δ` over `G_{K,S}` transported
along the inflation; literally the old part of `galoisSupportData … .Dp` (`oldCondNew`).
Kind: definition. -/
abbrev oldΔ : LocalConditions k (GKS K S') (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S' v.1) (InflMod hS M) :=
  oldCondNew k (GKS K S) (GKS K S') (inflMap K hS) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) (fun v => locMap K S' v.1) M (fun v g => locMap_compat K hS v.1 g) Δ

attribute [local instance] movX_continuousSMul

/-- The moving pair as new places of `S ⊆ S'`. Kind: definition. -/
abbrev movQ (j : Unit × Bool) : NewPlaces K S S' :=
  newPlace (movPlace K w wb j) (movPlace_not_mem hw hwb j)

/-- The factorization hypothesis of D1's `galoisSupportData` at `ψ = urFactor`. Kind: PROVED. -/
theorem urFactor_hψ (q : NewPlaces K S S') (g : Gloc K q.1) :
    inflMap K hS (locMap K S' q.1 g) = urFactor K q (urRes K q.1 g) :=
  (locMap_compat K hS q.1 g).trans (urFactor_spec K q g)

/-- **D1's unramified condition at a new place** (`urCond` of `galoisSupportData` at
`ψ = urFactor`): inflation `C^•_cont(G_q/I_q, M) → C^•_cont(G_q, M)` along `urRes`.
Kind: definition. -/
abbrev dpCond (q : NewPlaces K S S') :=
  urCond (k := k) (GS := GKS K S) (GS' := GKS K S') (infl := inflMap K hS)
    (Gq := fun q : NewPlaces K S S' => Gloc K q.1) (locq := fun q => locMap K S' q.1)
    (Gur := fun q : NewPlaces K S S' => GUr K q.1) (π := fun q => urRes K q.1)
    (ψ := fun q => urFactor K q) (M := M) (urFactor_hψ K hS) q

/-- **The intermediate conditions**: the old conditions at `S`, and D1's unramified condition
`dpCond` (Nekovář's `C^•_cont(G_q/I_q, M)`) at `w`, `w̄`. Kind: definition. -/
def midΔ : LocalConditions k (GKS K S') (presGv K S S' (movPlace K w wb))
    (presLoc K S S' (movPlace K w wb)) (InflMod hS M) where
  U v := match v with
    | .inl v₀ => (oldΔ K hS k M Δ).U v₀
    | .inr j => natCx (contCochains k (GUr K (movQ K w wb hw hwb j).1)
        (ResMod (urFactor K (movQ K w wb hw hwb j)) M))
  i v := match v with
    | .inl v₀ => (oldΔ K hS k M Δ).i v₀
    | .inr j => natHom (dpCond K hS k M (movQ K w wb hw hwb j))

/-- **The coefficient comparison** `C^•_cont(G_w/I_w, urRep M) → C^•_cont(G_w/I_w, M)` (main's
`urRep` is `M` with the action through `urFactor`): the identity on cochains. Kind: definition. -/
abbrev coefCh (j : Unit × Bool) :
    contCochains k (GUr K (movPlace K w wb j).1) (movX k M w wb hw hwb j).V ⟶
      contCochains k (GUr K (movQ K w wb hw hwb j).1)
        (ResMod (urFactor K (movQ K w wb hw hwb j)) M) :=
  contCochainsMap (ContinuousMonoidHom.id _) (LinearMap.id : M →ₗ[k] M) continuous_id
    (fun _ _ => rfl)

/-- The inverse coefficient comparison. Kind: definition. -/
abbrev coefChInv (j : Unit × Bool) :
    contCochains k (GUr K (movQ K w wb hw hwb j).1)
        (ResMod (urFactor K (movQ K w wb hw hwb j)) M) ⟶
      contCochains k (GUr K (movPlace K w wb j).1) (movX k M w wb hw hwb j).V :=
  contCochainsMap (ContinuousMonoidHom.id _) (LinearMap.id : M →ₗ[k] M) continuous_id
    (fun _ _ => rfl)

/-- The coefficient comparison is an isomorphism (`contCochainsMap_comp`, `contCochainsMap_id`).
Kind: PROVED. -/
theorem coefCh_inv (j : Unit × Bool) :
    coefCh K k M w wb hw hwb j ≫ coefChInv K k M w wb hw hwb j = 𝟙 _ ∧
      coefChInv K k M w wb hw hwb j ≫ coefCh K k M w wb hw hwb j = 𝟙 _ := by
  refine ⟨?_, ?_⟩
  · exact (contCochainsMap_comp _ _ _ _ _ _ _ _).symm.trans
      ((ZInQ.Contrib.CloudB3RC53.SwitchInputs.contCochainsMap_congr
        (ContinuousMonoidHom.ext fun _ => rfl) rfl _ continuous_id _ (fun _ _ => rfl)).trans
        (contCochainsMap_id k _ _))
  · exact (contCochainsMap_comp _ _ _ _ _ _ _ _).symm.trans
      ((ZInQ.Contrib.CloudB3RC53.SwitchInputs.contCochainsMap_congr
        (ContinuousMonoidHom.ext fun _ => rfl) rfl _ continuous_id _ (fun _ _ => rfl)).trans
        (contCochainsMap_id k _ _))

/-- **The coefficient comparison followed by D1's unramified condition is the inflation of
main's genuine condition** (`contCochainsMap_comp`, `urRes = resUr`). Kind: PROVED. -/
theorem coefCh_dpCond (j : Unit × Bool) :
    coefCh K k M w wb hw hwb j ≫ dpCond K hS k M (movQ K w wb hw hwb j) =
      (contCochainsMap (resUr K (movPlace K w wb j).1)
        (urId hS k M (newPlace (movPlace K w wb j) (movPlace_not_mem hw hwb j)))
        continuous_of_discreteTopology
        (urId_compat hS k M (movPlace K w wb j) (movPlace_not_mem hw hwb j)) :
        contCochains k (GUr K (movPlace K w wb j).1) (movX k M w wb hw hwb j).V ⟶
          contCochains k (Gloc K (movPlace K w wb j).1)
            (ResMod (locMap K S' (movPlace K w wb j).1) (InflMod hS M))) :=
  (contCochainsMap_comp _ _ _ _ _ _ _ _).symm.trans
    (ZInQ.Contrib.CloudB3RC53.SwitchInputs.contCochainsMap_congr
      (ContinuousMonoidHom.ext fun _ => rfl) rfl _ _ _ _)

/-- The coefficient comparison is bijective in each degree. Kind: PROVED. -/
theorem coefCh_bijective (j : Unit × Bool) (n : ℤ) :
    Function.Bijective ((natHom (coefCh K k M w wb hw hwb j)).f n n rfl) := by
  obtain ⟨h1, h2⟩ := coefCh_inv K k M w wb hw hwb j
  rcases n with m | m
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨(natHom (coefChInv K k M w wb hw hwb j)).f (Int.ofNat m) (Int.ofNat m) rfl,
        fun x => ?_, fun y => ?_⟩
    · have := congrArg (fun F => (F.f m).hom x) h1
      exact this
    · have := congrArg (fun F => (F.f m).hom y) h2
      exact this
  · exact ⟨fun a b _ => PUnit.ext a b, fun y => ⟨PUnit.unit, PUnit.ext _ y⟩⟩

variable [Module.Injective k k] [Module.Free k M]

/-- **The inclusion of the genuine conditions in the intermediate ones**: the identity at the
old places, main's `urSelf` followed by the coefficient comparison at `w`, `w̄`; compatible
with the maps to the local complexes by main's `urToLocal_eq_urSelf_comp` and `coefCh_dpCond`,
and termwise injective. Kind: definition. -/
def midCond : CondInclusion
    (presCondS K S S' k (InflMod hS M) (oldΔ K hS k M Δ) (movPlace K w wb) (movX k M w wb hw hwb)
      (movEU hS k M w wb hw hwb) ∅)
    (midΔ K hS k M w wb hw hwb Δ) where
  φ v := match v with
    | .inl _ => idGHom _
    | .inr j => ghomComp (ofCCHom (ZInQ.Contrib.CloudB3RC53.TameModel.urSelf
        (eUr K (movPlace K w wb j).1) (movX k M w wb hw hwb j)))
        (natHom (coefCh K k M w wb hw hwb j))
  compat v n x := match v with
    | .inl _ => rfl
    | .inr j => by
      have h1 := movEU_i hS k M w wb hw hwb j
      have key : ∀ y, (natHom (dpCond K hS k M (movQ K w wb hw hwb j))).f n n rfl
          ((natHom (coefCh K k M w wb hw hwb j)).f n n rfl y) =
          (natHom (coefCh K k M w wb hw hwb j ≫ dpCond K hS k M (movQ K w wb hw hwb j))).f
            n n rfl y := fun y => (natF_comp _ _ n y).symm
      rw [coefCh_dpCond] at key
      change _ = (movEU hS k M w wb hw hwb j).i.f n n rfl x
      rw [h1, urToLocal_galois_eq]
      exact (key _).trans rfl
  inj v n := match v with
    | .inl _ => fun _ _ h => h
    | .inr j => (coefCh_bijective K k M w wb hw hwb j n).1.comp
        (urSelf_f_injective K S' (movPlace K w wb j) (movX k M w wb hw hwb j)
          (urId hS k M (newPlace (movPlace K w wb j) (movPlace_not_mem hw hwb j)))
          (urId_compat hS k M (movPlace K w wb j) (movPlace_not_mem hw hwb j))
          (fun _ _ h => h) n)

/-- **The first half of the bridge** `movCx ∅ → selCx (selData midΔ)` (main's `changeIncl`).
Kind: definition. -/
abbrev midIncl := changeIncl (midCond K hS k M w wb hw hwb Δ)

/-- **The first half of the bridge is a quasi-isomorphism** (tex 3470–3498): the quotient of
the change of conditions is acyclic, since at the old places the change is the identity and at
`w`, `w̄` it is main's proved quasi-isomorphism `urSelf_galois_quasiIso` followed by the
coefficient isomorphism. Kind: PROVED. -/
theorem midIncl_quasiIso : QuasiIso (GHom.toCC (midIncl K hS k M w wb hw hwb Δ)) := by
  refine quasiIso_f_of_acyclic (changeCondSES_shortExact (midCond K hS k M w wb hw hwb Δ)) ?_
  refine acyclic_of_homology_subsingleton fun n => ?_
  refine ZInQ.Contrib.RC53Assist.ResidualBounds.piCx_homology_subsingleton _ n fun v => ?_
  match v with
  | .inl _ =>
    exact homology_subsingleton_of_acyclic
      (quotCx_acyclic _ (fun _ _ _ h => h) (quasiIso_toCC_idGHom _)) n
  | .inr j =>
    have h1 := ZInQ.Contrib.RC53Assist.StageCone.ofCCHom_quasiIso _
      (ZInQ.Contrib.CloudB3RC53.TameModel.urSelf_galois_quasiIso K
        (movPlace K w wb j).1 (movX k M w wb hw hwb j))
    have h2 := quasiIso_toCC_of_bijective _ (coefCh_bijective K k M w wb hw hwb j)
    have h3 := toCC_ghomComp (ofCCHom (ZInQ.Contrib.CloudB3RC53.TameModel.urSelf
        (eUr K (movPlace K w wb j).1) (movX k M w wb hw hwb j)))
        (natHom (coefCh K k M w wb hw hwb j))
    have h4 : QuasiIso (GHom.toCC (ghomComp (ofCCHom (ZInQ.Contrib.CloudB3RC53.TameModel.urSelf
        (eUr K (movPlace K w wb j).1) (movX k M w wb hw hwb j)))
        (natHom (coefCh K k M w wb hw hwb j)))) := by
      rw [h3]
      infer_instance
    exact homology_subsingleton_of_acyclic
      (quotCx_acyclic _ ((midCond K hS k M w wb hw hwb Δ).inj (.inr j)) h4) n

end Mid

end ZInQ.Contrib.OneProof.Ms3StageInverseD2
