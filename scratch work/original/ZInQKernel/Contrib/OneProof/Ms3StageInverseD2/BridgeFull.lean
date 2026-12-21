import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.BridgeDp

/-!
# si · D2.c′: the full side and the switch on D1's form

With `β = movBridge : movCx ∅ → selCx Dp` (a quasi-isomorphism), this file gives the switch on
D1's side and its comparison with main's genuine switch `movSw`:

* `movDpFull`: D1's `Dp` with the full condition at the new places (`U_q = C^•(G_q, M)`,
  `ι = id`), the same global and local complexes;
* **`dpSw`** (`σ′`): `selCx Dp → selCx movDpFull`, the change of conditions
  `C^•(G_q/I_q, M) → C^•(G_q, M)` (D1's `urCond`) at the new places, the identity elsewhere;
  `dpSw_f`: its components;
* **`fullBridge`** (`β_full`): `movCx {()} → selCx movDpFull`, the reindexing, and
  **`fullBridge_isIso`**;
* **`movSquare`**: `σ′ ∘ β = β_full ∘ movSw.i`, componentwise.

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

section Full

variable (K : Type) [Field K] [NumberField K] {S S' : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S ⊆ S') (k : Type) [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  (M : Type) [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (GKS K S) M] [Finite M]
  (w wb : Places K S') (hw : w.1 ∉ S) (hwb : wb.1 ∉ S)
  (hpair : ∀ q : NewPlaces K S S', q.1 = w.1 ∨ q.1 = wb.1) (hne : w.1 ≠ wb.1)
  (Δ : LocalConditions k (GKS K S) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) M)

/-- **D1's `Dp` with the full condition at the new places**: the same global and local
complexes and restriction, the old conditions at `S`, `C^•(G_q, M)` with the identity at
`q ∈ S' − S`. Kind: definition. -/
abbrev movDpFull : SelData k where
  G := (movDp K hS k M Δ).G
  U := prodCx (piCx Δ.U) (piCx fun q : NewPlaces K S S' =>
    natCx (contCochains k (Gloc K q.1) (ResMod (locMap K S' q.1) (InflMod hS M))))
  L := (movDp K hS k M Δ).L
  res := (movDp K hS k M Δ).res
  ι := prodMapG (piMap (oldΔ K hS k M Δ).i) (piMap fun _ => idGHom _)

/-- The conditions part of `σ′`: the identity at `S`, D1's `urCond` at the new places.
Kind: definition. -/
abbrev dpSwU : GHom (movDp K hS k M Δ).U (movDpFull K hS k M Δ).U :=
  prodMapG (idGHom _) (piMap fun q => natHom (dpCond K hS k M q))

/-- **The switch on D1's side** `σ′ : selCx Dp → selCx movDpFull` (main's
`StageSupport.selHom`): unramified to full at the new places. Kind: definition. -/
abbrev dpSw : GHom (selCx (movDp K hS k M Δ)) (selCx (movDpFull K hS k M Δ)) :=
  ZInQ.Manuscript.RC.Wiring.StageSupport.selHom (idGHom _) (dpSwU K hS k M Δ) (idGHom _)
    (fun _ _ => rfl) (fun _ _ => Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] in
/-- **The components of `σ′`**: identity on the global cochains and the local complexes,
`dpSwU` on the conditions. Kind: PROVED (definitional). -/
theorem dpSw_f (n : ℤ) (a : (movDp K hS k M Δ).G.X n) (u : (movDp K hS k M Δ).U.X n)
    (y : (movDp K hS k M Δ).L.X (n - 1)) :
    (dpSw K hS k M Δ).f n n rfl ((a, u, y) : (selCx (movDp K hS k M Δ)).X n) =
      ((a, (dpSwU K hS k M Δ).f n n rfl u, y) : (selCx (movDpFull K hS k M Δ)).X n) :=
  rfl

variable [Module.Injective k k] [Module.Free k M]

/-- The conditions part of `β_full`: the reindexing of the full conditions. Kind: definition. -/
abbrev fullU : GHom
    (selData k (GKS K S') (presGv K S S' (movPlace K w wb)) (presLoc K S S' (movPlace K w wb))
      (InflMod hS M) (presCondS K S S' k (InflMod hS M) (oldΔ K hS k M Δ) (movPlace K w wb)
        (movX k M w wb hw hwb) (movEU hS k M w wb hw hwb) {()})).U
    (movDpFull K hS k M Δ).U :=
  splitHom (presCondS K S S' k (InflMod hS M) (oldΔ K hS k M Δ) (movPlace K w wb)
      (movX k M w wb hw hwb) (movEU hS k M w wb hw hwb) {()}).U
    (fun q : NewPlaces K S S' =>
      natCx (contCochains k (Gloc K q.1) (ResMod (locMap K S' q.1) (InflMod hS M))))
    (movEquiv K w wb hw hwb hpair hne) (fun _ => idGHom _)

/-- `β_full` commutes with the restrictions. Kind: PROVED. -/
theorem full_hres (n : ℤ) (a : (selData k (GKS K S') (presGv K S S' (movPlace K w wb))
      (presLoc K S S' (movPlace K w wb)) (InflMod hS M)
      (presCondS K S S' k (InflMod hS M) (oldΔ K hS k M Δ) (movPlace K w wb)
        (movX k M w wb hw hwb) (movEU hS k M w wb hw hwb) {()})).G.X n) :
    (dpL K hS k M w wb hw hwb hpair hne Δ).f n n rfl
        ((selData k (GKS K S') (presGv K S S' (movPlace K w wb))
          (presLoc K S S' (movPlace K w wb)) (InflMod hS M)
          (presCondS K S S' k (InflMod hS M) (oldΔ K hS k M Δ) (movPlace K w wb)
            (movX k M w wb hw hwb) (movEU hS k M w wb hw hwb) {()})).res.f n n rfl a) =
      (movDpFull K hS k M Δ).res.f n n rfl ((idGHom _).f n n rfl a) := by
  refine Prod.ext rfl (funext fun q => ?_)
  obtain ⟨j, rfl⟩ := (movEquiv K w wb hw hwb hpair hne).surjective q
  exact (splitHom_snd_e _ _ _ _ n _ j).trans rfl

/-- `β_full` commutes with the condition maps (identities at the new places on both sides).
Kind: PROVED. -/
theorem full_hι (n : ℤ) (u : (selData k (GKS K S') (presGv K S S' (movPlace K w wb))
      (presLoc K S S' (movPlace K w wb)) (InflMod hS M)
      (presCondS K S S' k (InflMod hS M) (oldΔ K hS k M Δ) (movPlace K w wb)
        (movX k M w wb hw hwb) (movEU hS k M w wb hw hwb) {()})).U.X n) :
    (dpL K hS k M w wb hw hwb hpair hne Δ).f n n rfl
        ((selData k (GKS K S') (presGv K S S' (movPlace K w wb))
          (presLoc K S S' (movPlace K w wb)) (InflMod hS M)
          (presCondS K S S' k (InflMod hS M) (oldΔ K hS k M Δ) (movPlace K w wb)
            (movX k M w wb hw hwb) (movEU hS k M w wb hw hwb) {()})).ι.f n n rfl u) =
      (movDpFull K hS k M Δ).ι.f n n rfl
        ((fullU K hS k M w wb hw hwb hpair hne Δ).f n n rfl u) := by
  refine Prod.ext (funext fun v => rfl) (funext fun q => ?_)
  obtain ⟨j, rfl⟩ := (movEquiv K w wb hw hwb hpair hne).surjective q
  have e2 := splitHom_snd_e (presCondS K S S' k (InflMod hS M) (oldΔ K hS k M Δ)
      (movPlace K w wb) (movX k M w wb hw hwb) (movEU hS k M w wb hw hwb) {()}).U
    (fun q : NewPlaces K S S' =>
      natCx (contCochains k (Gloc K q.1) (ResMod (locMap K S' q.1) (InflMod hS M))))
    (movEquiv K w wb hw hwb hpair hne) (fun _ => idGHom _) n u j
  refine (splitHom_snd_e _ _ _ _ n _ j).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => (idGHom (natCx (contCochains k
    (Gloc K (movEquiv K w wb hw hwb hpair hne j).1) (ResMod (locMap K S'
      (movEquiv K w wb hw hwb hpair hne j).1) (InflMod hS M))))).f n n rfl z) e2).symm
  rfl

/-- **The full side** `β_full : movCx {()} → selCx movDpFull`: the reindexing.
Kind: definition. -/
abbrev fullBridge : GHom (movCx hS k M w wb hw hwb (oldΔ K hS k M Δ) {()})
    (selCx (movDpFull K hS k M Δ)) :=
  ZInQ.Manuscript.RC.Wiring.StageSupport.selHom (idGHom _) (fullU K hS k M w wb hw hwb hpair hne Δ)
    (dpL K hS k M w wb hw hwb hpair hne Δ) (full_hres K hS k M w wb hw hwb hpair hne Δ)
    (full_hι K hS k M w wb hw hwb hpair hne Δ)

/-- **`β_full` is an isomorphism of complexes** (main's `selHom_isIso`). Kind: PROVED. -/
theorem fullBridge_isIso : IsIso (GHom.toCC (fullBridge K hS k M w wb hw hwb hpair hne Δ)) :=
  ZInQ.Manuscript.RC.Wiring.StageSupport.selHom_isIso _ _ _ _ _ (idGHom_bijective _)
    (splitHom_bijective _ _ _ _ fun _ => idGHom_bijective _)
    (splitHom_bijective _ _ _ _ fun _ => idGHom_bijective _)

/-- **The square** `σ′ ∘ β = β_full ∘ movSw.i`, componentwise (tex 3489–3498): both send
`(a, u, x)` to `(a, ·, dpL x)`; at the old places the condition component is `u`, at `w`, `w̄`
it is the genuine inflation of `u` (`midCond.compat`). Kind: PROVED. -/
theorem movSquare (n : ℤ) (x : (movCx hS k M w wb hw hwb (oldΔ K hS k M Δ) ∅).X n) :
    (dpSw K hS k M Δ).f n n rfl ((movBridge K hS k M w wb hw hwb hpair hne Δ).f n n rfl x) =
      (fullBridge K hS k M w wb hw hwb hpair hne Δ).f n n rfl
        ((movSw hS k M w wb hw hwb (oldΔ K hS k M Δ)).i.f n n rfl x) := by
  obtain ⟨a, u, y⟩ := x
  refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun _ => rfl) (funext fun q => ?_)) rfl)
  obtain ⟨j, rfl⟩ := (movEquiv K w wb hw hwb hpair hne).surjective q
  have e1 := splitHom_snd_e (midΔ K hS k M w wb hw hwb Δ).U
    (fun q : NewPlaces K S S' => natCx (contCochains k (GUr K q.1) (ResMod (urFactor K q) M)))
    (movEquiv K w wb hw hwb hpair hne) (fun _ => idGHom _) n
  have e2 := splitHom_snd_e (presCondS K S S' k (InflMod hS M) (oldΔ K hS k M Δ)
      (movPlace K w wb) (movX k M w wb hw hwb) (movEU hS k M w wb hw hwb) {()}).U
    (fun q : NewPlaces K S S' =>
      natCx (contCochains k (Gloc K q.1) (ResMod (locMap K S' q.1) (InflMod hS M))))
    (movEquiv K w wb hw hwb hpair hne) (fun _ => idGHom _) n
  refine (congrArg (fun z => (natHom (dpCond K hS k M (movEquiv K w wb hw hwb hpair hne j))).f
    n n rfl z) (e1 _ j)).trans ?_
  refine Eq.trans ?_ (e2 _ j).symm
  exact (midCond K hS k M w wb hw hwb Δ).compat (Sum.inr j) n (u (Sum.inr j))

end Full

end ZInQ.Contrib.OneProof.Ms3StageInverseD2
