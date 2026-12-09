import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.BridgeMid
import ZInQKernel.Contrib.OneProof.RC.Wiring.StageSupportConvention

/-!
# si · D2.c′: the bridge (II), the reindexing onto D1's `Dp`

The intermediate Selmer data `selData midΔ` (old conditions at `S`, Nekovář's unramified
condition at `w`, `w̄`, local terms indexed by `Places K S ⊕ Unit × Bool`) and D1's
`(galoisSupportData … ).Dp` (the same conditions, local terms indexed by `Places K S` and
`NewPlaces K S S'` in a product) differ only by the bijection `Unit × Bool ≃ NewPlaces K S S'`
(`movEquiv`, from `S' − S = {w, w̄}`, `w ≠ w̄`). Here:

* `splitHom`: the reindexing chain map `∏_{S ⊔ (Unit × Bool)} → ∏_S × ∏_{S' − S}`, bijective in
  each degree (`splitHom_bijective`);
* `dpIso` (main's `StageSupport.selHom`): `selCx (selData midΔ) → selCx Dp`, an isomorphism
  (`dpIso_isIso`, main's `selHom_isIso`);
* **`movBridge`** `:= dpIso ∘ midIncl : movCx ∅ → selCx Dp` and **`movBridge_quasiIso`**.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseD2

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules (urRep urId urId_compat newPlace InflMod)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frob eUr resUr)
open ZInQ.Contrib.CloudB3RC53.RankCounts (GUr)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom selCx SelData)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC idGHom ghomComp)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-! ### Reindexing a product complex -/

section Split

variable {k : Type} [CommRing k] {ι₁ ι₂ κ : Type} (A : ι₁ ⊕ ι₂ → GCx k) (F : κ → GCx k)
  (e : ι₂ ≃ κ) (c : ∀ j, GHom (A (.inr j)) (F (e j)))

/-- The reindexing of a product, degreewise. Kind: definition. -/
def splitFun (n : ℤ) : (piCx A).X n →ₗ[k] (prodCx (piCx fun v => A (.inl v)) (piCx F)).X n :=
  LinearMap.prod (LinearMap.pi fun v => LinearMap.proj (Sum.inl v))
    ((LinearEquiv.piCongrLeft k (fun q => (F q).X n) e).toLinearMap ∘ₗ
      LinearMap.pi fun j => (c j).f n n rfl ∘ₗ LinearMap.proj (Sum.inr j))

/-- `piCongrLeft` at a reindexed point. Kind: PROVED. -/
theorem piCongrLeft_e {φ : κ → Type} [∀ q, AddCommGroup (φ q)] [∀ q, Module k (φ q)]
    (f : ∀ j, φ (e j)) (j : ι₂) : LinearEquiv.piCongrLeft k φ e f (e j) = f j :=
  Equiv.piCongrLeft_apply_apply φ e f j

/-- **The reindexing of a product as a chain map** `∏_{ι₁ ⊔ ι₂} A → ∏_{ι₁} A × ∏_κ F`, with
the given chain maps `c j` at the indices of `ι₂ ≃ κ`. Kind: definition. -/
def splitHom : GHom (piCx A) (prodCx (piCx fun v => A (.inl v)) (piCx F)) where
  f i j h := by
    subst h
    exact splitFun A F e c i
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    refine Prod.ext rfl (funext fun q => ?_)
    obtain ⟨j, rfl⟩ := e.surjective q
    change LinearEquiv.piCongrLeft k (fun q => (F q).X i₁) e _ (e j) =
      (F (e j)).d i i₁ h₂ (LinearEquiv.piCongrLeft k (fun q => (F q).X i) e _ (e j))
    rw [piCongrLeft_e, piCongrLeft_e]
    exact (c j).comm i i₁ i i₁ rfl h₁ h₂ rfl (x (.inr j))

/-- The second component of the reindexing at a reindexed point. Kind: PROVED. -/
theorem splitHom_snd_e (n : ℤ) (x : (piCx A).X n) (j : ι₂) :
    ((splitHom A F e c).f n n rfl x).2 (e j) = (c j).f n n rfl (x (Sum.inr j)) :=
  piCongrLeft_e e (φ := fun q => (F q).X n) _ j

/-- The second component of the reindexing at a reindexed point, under a further chain map.
Kind: PROVED. -/
theorem splitHom_snd_e_map {G : κ → GCx k} (g : ∀ q, GHom (F q) (G q)) (n : ℤ)
    (x : (piCx A).X n) (j : ι₂) :
    (g (e j)).f n n rfl (((splitHom A F e c).f n n rfl x).2 (e j)) =
      (g (e j)).f n n rfl ((c j).f n n rfl (x (Sum.inr j))) := by
  rw [splitHom_snd_e]

/-- **The reindexing is bijective in each degree** when the `c j` are. Kind: PROVED. -/
theorem splitHom_bijective (hc : ∀ j n, Function.Bijective ((c j).f n n rfl)) (n : ℤ) :
    Function.Bijective ((splitHom A F e c).f n n rfl) := by
  refine ⟨fun x y hxy => funext fun s => ?_, fun z => ?_⟩
  · have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    match s with
    | .inl v => exact congrFun h1 v
    | .inr j =>
      have h3 := congrFun h2 (e j)
      change LinearEquiv.piCongrLeft k (fun q => (F q).X n) e _ (e j) =
        LinearEquiv.piCongrLeft k (fun q => (F q).X n) e _ (e j) at h3
      rw [piCongrLeft_e, piCongrLeft_e] at h3
      exact (hc j n).1 h3
  · let b := (LinearEquiv.piCongrLeft k (fun q => (F q).X n) e).symm z.2
    let x : (piCx A).X n := fun s => match s with
      | .inl v => z.1 v
      | .inr j => Function.surjInv (hc j n).2 (b j)
    refine ⟨x, Prod.ext rfl (funext fun q => ?_)⟩
    obtain ⟨j, rfl⟩ := e.surjective q
    change LinearEquiv.piCongrLeft k (fun q => (F q).X n) e _ (e j) = z.2 (e j)
    rw [piCongrLeft_e]
    change (c j).f n n rfl (Function.surjInv (hc j n).2 (b j)) = z.2 (e j)
    rw [Function.surjInv_eq (hc j n).2]
    have hz : z.2 = LinearEquiv.piCongrLeft k (fun q => (F q).X n) e b :=
      ((LinearEquiv.piCongrLeft k (fun q => (F q).X n) e).apply_symm_apply z.2).symm
    rw [hz, piCongrLeft_e]

end Split

/-- The identity chain map is bijective in each degree. Kind: PROVED. -/
theorem idGHom_bijective {k : Type} [CommRing k] (A : GCx k) (n : ℤ) :
    Function.Bijective ((idGHom A).f n n rfl) :=
  ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

/-! ### The reindexing onto D1's `Dp` -/

section Dp

variable (K : Type) [Field K] [NumberField K] {S S' : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S ⊆ S') (k : Type) [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  (M : Type) [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (GKS K S) M] [Finite M]
  (w wb : Places K S') (hw : w.1 ∉ S) (hwb : wb.1 ∉ S)
  (hpair : ∀ q : NewPlaces K S S', q.1 = w.1 ∨ q.1 = wb.1) (hne : w.1 ≠ wb.1)
  (Δ : LocalConditions k (GKS K S) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) M)

open Classical in
/-- **The moving pair is the set of new places** `S' − S = {w, w̄}` (`w ≠ w̄`): the bijection
`Unit × Bool ≃ NewPlaces K S S'`, `(·, false) ↦ w`, `(·, true) ↦ w̄`. Kind: definition. -/
def movEquiv : Unit × Bool ≃ NewPlaces K S S' where
  toFun j := newPlace (movPlace K w wb j) (movPlace_not_mem hw hwb j)
  invFun q := ((), decide (q.1 = wb.1))
  left_inv j := by
    obtain ⟨⟨⟩, b⟩ := j
    cases b
    · simp [movPlace, hne]
    · simp [movPlace]
  right_inv q := by
    apply Subtype.ext
    rcases hpair q with h | h
    · simp [movPlace, h, hne]
    · simp [movPlace, h]

/-- **D1's support-change target** `Dp` of `galoisSupportData` with `ψ = urFactor` (main's
factorization through the unramified quotient), written as main's `newSelData`; it is
`(galoisSupportData … ).Dp` by definition (`movDp_eq`). Kind: definition. -/
abbrev movDp : SelData k :=
  newSelData k (GKS K S) (GKS K S') (inflMap K hS) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) (fun v => locMap K S' v.1)
    (fun q : NewPlaces K S S' => Gloc K q.1) (fun q => locMap K S' q.1)
    (fun q : NewPlaces K S S' => GUr K q.1) (fun q => urRes K q.1) (fun q => urFactor K q) M
    (fun v g => locMap_compat K hS v.1 g) (urFactor_hψ K hS) Δ

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] in
/-- **`movDp` is D1's `Dp`**: `(galoisSupportData K hS k M urFactor urFactor_spec Δ).Dp`.
Kind: PROVED (definitional). -/
theorem movDp_eq :
    (galoisSupportData K hS k M (fun q => urFactor K q) (fun q g => urFactor_spec K q g) Δ).Dp =
      movDp K hS k M Δ :=
  rfl

/-- The reindexing of the conditions. Kind: definition. -/
abbrev dpU : GHom (selData k (GKS K S') (presGv K S S' (movPlace K w wb))
      (presLoc K S S' (movPlace K w wb)) (InflMod hS M) (midΔ K hS k M w wb hw hwb Δ)).U
    (movDp K hS k M Δ).U :=
  splitHom (midΔ K hS k M w wb hw hwb Δ).U
    (fun q : NewPlaces K S S' => natCx (contCochains k (GUr K q.1) (ResMod (urFactor K q) M)))
    (movEquiv K w wb hw hwb hpair hne) (fun _ => idGHom _)

/-- The reindexing of the local complexes. Kind: definition. -/
abbrev dpL : GHom (selData k (GKS K S') (presGv K S S' (movPlace K w wb))
      (presLoc K S S' (movPlace K w wb)) (InflMod hS M) (midΔ K hS k M w wb hw hwb Δ)).L
    (movDp K hS k M Δ).L :=
  splitHom (localCx k (GKS K S') (presGv K S S' (movPlace K w wb))
      (presLoc K S S' (movPlace K w wb)) (InflMod hS M))
    (fun q : NewPlaces K S S' => natCx (contCochains k (Gloc K q.1)
      (ResMod (locMap K S' q.1) (InflMod hS M))))
    (movEquiv K w wb hw hwb hpair hne) (fun _ => idGHom _)

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] in
/-- The reindexing commutes with the restrictions. Kind: PROVED. -/
theorem dp_hres (n : ℤ) (a : (selData k (GKS K S') (presGv K S S' (movPlace K w wb))
      (presLoc K S S' (movPlace K w wb)) (InflMod hS M) (midΔ K hS k M w wb hw hwb Δ)).G.X n) :
    (dpL K hS k M w wb hw hwb hpair hne Δ).f n n rfl
        ((selData k (GKS K S') (presGv K S S' (movPlace K w wb))
          (presLoc K S S' (movPlace K w wb)) (InflMod hS M)
          (midΔ K hS k M w wb hw hwb Δ)).res.f n n rfl a) =
      (movDp K hS k M Δ).res.f n n rfl ((idGHom _).f n n rfl a) := by
  refine Prod.ext rfl (funext fun q => ?_)
  obtain ⟨j, rfl⟩ := (movEquiv K w wb hw hwb hpair hne).surjective q
  exact (splitHom_snd_e _ _ _ _ n _ j).trans rfl

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] in
/-- `dp_hι` at an old place. Kind: PROVED (definitional). -/
theorem dp_hι_fst (n : ℤ) (u : (selData k (GKS K S') (presGv K S S' (movPlace K w wb))
      (presLoc K S S' (movPlace K w wb)) (InflMod hS M) (midΔ K hS k M w wb hw hwb Δ)).U.X n)
    (v : Places K S) :
    ((dpL K hS k M w wb hw hwb hpair hne Δ).f n n rfl
        ((selData k (GKS K S') (presGv K S S' (movPlace K w wb))
          (presLoc K S S' (movPlace K w wb)) (InflMod hS M)
          (midΔ K hS k M w wb hw hwb Δ)).ι.f n n rfl u)).1 v =
      ((movDp K hS k M Δ).ι.f n n rfl ((dpU K hS k M w wb hw hwb hpair hne Δ).f n n rfl u)).1 v :=
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] in
/-- D1's condition map at a new place (definitional unfolding of `newSelData`). Kind: PROVED. -/
theorem movDp_ι_snd (n : ℤ) (u : (movDp K hS k M Δ).U.X n) (q : NewPlaces K S S') :
    ((movDp K hS k M Δ).ι.f n n rfl u).2 q = (natHom (dpCond K hS k M q)).f n n rfl (u.2 q) :=
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] in
/-- `dp_hι` at a new place. Kind: PROVED. -/
theorem dp_hι_snd (n : ℤ) (u : (selData k (GKS K S') (presGv K S S' (movPlace K w wb))
      (presLoc K S S' (movPlace K w wb)) (InflMod hS M) (midΔ K hS k M w wb hw hwb Δ)).U.X n)
    (j : Unit × Bool) :
    ((dpL K hS k M w wb hw hwb hpair hne Δ).f n n rfl
        ((selData k (GKS K S') (presGv K S S' (movPlace K w wb))
          (presLoc K S S' (movPlace K w wb)) (InflMod hS M)
          (midΔ K hS k M w wb hw hwb Δ)).ι.f n n rfl u)).2 (movEquiv K w wb hw hwb hpair hne j) =
      ((movDp K hS k M Δ).ι.f n n rfl
        ((dpU K hS k M w wb hw hwb hpair hne Δ).f n n rfl u)).2
          (movEquiv K w wb hw hwb hpair hne j) := by
  rw [movDp_ι_snd]
  refine (splitHom_snd_e _ _ _ _ n _ j).trans ?_
  refine Eq.trans ?_ (congrArg (fun y => (natHom (dpCond K hS k M
    (movEquiv K w wb hw hwb hpair hne j))).f n n rfl y) (splitHom_snd_e _ _ _ _ n u j)).symm
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] in
/-- The reindexing commutes with the condition maps (at `w`, `w̄` both sides are D1's
`dpCond`). Kind: PROVED. -/
theorem dp_hι (n : ℤ) (u : (selData k (GKS K S') (presGv K S S' (movPlace K w wb))
      (presLoc K S S' (movPlace K w wb)) (InflMod hS M) (midΔ K hS k M w wb hw hwb Δ)).U.X n) :
    (dpL K hS k M w wb hw hwb hpair hne Δ).f n n rfl
        ((selData k (GKS K S') (presGv K S S' (movPlace K w wb))
          (presLoc K S S' (movPlace K w wb)) (InflMod hS M)
          (midΔ K hS k M w wb hw hwb Δ)).ι.f n n rfl u) =
      (movDp K hS k M Δ).ι.f n n rfl ((dpU K hS k M w wb hw hwb hpair hne Δ).f n n rfl u) := by
  refine Prod.ext (funext fun v => dp_hι_fst K hS k M w wb hw hwb hpair hne Δ n u v)
    (funext fun q => ?_)
  obtain ⟨j, rfl⟩ := (movEquiv K w wb hw hwb hpair hne).surjective q
  exact dp_hι_snd K hS k M w wb hw hwb hpair hne Δ n u j

/-- **The reindexing onto D1's `Dp`** (main's `StageSupport.selHom`): the identity on the global
cochains, `splitHom` on the conditions and on the local complexes. Kind: definition. -/
abbrev dpIso : GHom (selCx (selData k (GKS K S') (presGv K S S' (movPlace K w wb))
      (presLoc K S S' (movPlace K w wb)) (InflMod hS M) (midΔ K hS k M w wb hw hwb Δ)))
    (selCx (movDp K hS k M Δ)) :=
  ZInQ.Manuscript.RC.Wiring.StageSupport.selHom (idGHom _) (dpU K hS k M w wb hw hwb hpair hne Δ)
    (dpL K hS k M w wb hw hwb hpair hne Δ) (dp_hres K hS k M w wb hw hwb hpair hne Δ)
    (dp_hι K hS k M w wb hw hwb hpair hne Δ)

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] in
/-- **The reindexing is an isomorphism of complexes** (main's `selHom_isIso`). Kind: PROVED. -/
theorem dpIso_isIso : IsIso (GHom.toCC (dpIso K hS k M w wb hw hwb hpair hne Δ)) :=
  ZInQ.Manuscript.RC.Wiring.StageSupport.selHom_isIso _ _ _ _ _ (idGHom_bijective _)
    (splitHom_bijective _ _ _ _ fun _ => idGHom_bijective _)
    (splitHom_bijective _ _ _ _ fun _ => idGHom_bijective _)

variable [Module.Injective k k] [Module.Free k M]

/-- **The bridge** `β : movCx ∅ → selCx Dp` from main's genuine moving-pair complex (old
conditions `oldΔ`) to D1's support-change target: `midIncl` followed by the reindexing.
Kind: definition. -/
abbrev movBridge : GHom (movCx hS k M w wb hw hwb (oldΔ K hS k M Δ) ∅) (selCx (movDp K hS k M Δ)) :=
  ghomComp (midIncl K hS k M w wb hw hwb Δ) (dpIso K hS k M w wb hw hwb hpair hne Δ)

/-- **The bridge is a quasi-isomorphism** (tex 3470–3498): `midIncl_quasiIso` and
`dpIso_isIso`; no input beyond main's proved lemmas. Kind: PROVED. -/
theorem movBridge_quasiIso :
    QuasiIso (GHom.toCC (movBridge K hS k M w wb hw hwb hpair hne Δ)) := by
  have h1 := midIncl_quasiIso K hS k M w wb hw hwb Δ
  have h2 := dpIso_isIso K hS k M w wb hw hwb hpair hne Δ
  rw [movBridge, toCC_ghomComp]
  infer_instance

end Dp

end ZInQ.Contrib.OneProof.Ms3StageInverseD2
