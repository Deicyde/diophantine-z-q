import ZInQKernel.Contrib.CloudB3RC53.TameModel.UnramifiedQIso
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.Baer
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.BridgeMid

/-!
# The unramified comparison up to homotopy (shared, generic in the module and the place)

Manuscript `diophantine_zq.tex`, tex 3470–3498 (the unramified condition at a new place): over a
Noetherian coefficient ring `k` and an injective discrete coefficient module `X`, the continuous
cochain modules `C^n_cont(G, X)` are injective (Baer's criterion: finitely many generator images
factor through one discrete quotient, a product of copies of `X`).

* `contCochain_baer` (PROVED): Baer's criterion for `C^n_cont(G, X)`.
* `contCochains_injective` (PROVED): the terms of the continuous cochain complex are injective.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Shared.UrHomotopy

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex

section Inj

variable {k : Type} [CommRing k] [IsNoetherianRing k]
  {G : Type} [Group G] [TopologicalSpace G]
  {X : Type} [AddCommGroup X] [Module k X] [DistribMulAction G X] [SMulCommClass G k X]
  [TopologicalSpace X] [DiscreteTopology X] [ContinuousAdd X] [ContinuousConstSMul k X]
  [Module.Injective k X]

/-- **Baer's criterion for the continuous cochains with values in an injective discrete
module**: a map from an ideal is determined by finitely many generator images, which factor
through the discrete space `gens → X`; extend there (a product of injectives) and pull back.
PROVED. -/
theorem contCochain_baer (n : ℕ) : Module.Baer k (contCochain k G X n) := by
  intro I g
  obtain ⟨gens, hgens⟩ := IsNoetherian.noetherian I
  have hmem : ∀ a : k, a ∈ Submodule.span k (gens : Set k) → a ∈ I := fun a ha => by
    rw [← hgens]
    exact ha
  let Φ : (Fin n → G) → (gens → X) := fun x i =>
    asFun k G X (g ⟨i.1, hmem i.1 (Submodule.subset_span (Finset.mem_coe.mpr i.2))⟩).1 x
  have hΦ : Continuous Φ := continuous_pi fun i =>
    (g ⟨i.1, hmem i.1 (Submodule.subset_span (Finset.mem_coe.mpr i.2))⟩).2
  have key : ∀ (a : k) (ha : a ∈ I) (x y : Fin n → G), Φ x = Φ y →
      asFun k G X (g ⟨a, ha⟩).1 x = asFun k G X (g ⟨a, ha⟩).1 y := by
    intro a ha
    have ha' : a ∈ Submodule.span k (gens : Set k) := by
      rw [hgens]
      exact ha
    refine Submodule.span_induction (p := fun a _ => ∀ (ha : a ∈ I) (x y : Fin n → G), Φ x = Φ y →
        asFun k G X (g ⟨a, ha⟩).1 x = asFun k G X (g ⟨a, ha⟩).1 y) ?_ ?_ ?_ ?_ ha' ha
    · intro b hb _ x y hxy
      exact congrFun hxy ⟨b, Finset.mem_coe.mp hb⟩
    · intro h0 x y _
      have e : g ⟨0, h0⟩ = 0 := map_zero g
      rw [e]
      rfl
    · intro b c hb hc ihb ihc hbc x y hxy
      have e : g ⟨b + c, hbc⟩ = g ⟨b, hmem b hb⟩ + g ⟨c, hmem c hc⟩ :=
        map_add g ⟨b, hmem b hb⟩ ⟨c, hmem c hc⟩
      rw [e]
      change asFun k G X (g ⟨b, hmem b hb⟩).1 x + asFun k G X (g ⟨c, hmem c hc⟩).1 x =
        asFun k G X (g ⟨b, hmem b hb⟩).1 y + asFun k G X (g ⟨c, hmem c hc⟩).1 y
      rw [ihb _ x y hxy, ihc _ x y hxy]
    · intro r b hb ihb hrb x y hxy
      have e : g ⟨r • b, hrb⟩ = r • g ⟨b, hmem b hb⟩ := map_smul g r ⟨b, hmem b hb⟩
      rw [e]
      change r • asFun k G X (g ⟨b, hmem b hb⟩).1 x = r • asFun k G X (g ⟨b, hmem b hb⟩).1 y
      rw [ihb _ x y hxy]
  let ψ : I →ₗ[k] (Set.range Φ → X) :=
    { toFun := fun a y => asFun k G X (g a).1 y.2.choose
      map_add' := fun a b => funext fun y => by
        change asFun k G X (g (a + b)).1 _ = asFun k G X (g a).1 _ + asFun k G X (g b).1 _
        rw [map_add]
        rfl
      map_smul' := fun r a => funext fun y => by
        change asFun k G X (g (r • a)).1 _ = r • asFun k G X (g a).1 _
        rw [map_smul]
        rfl }
  have hinj : Module.Injective k (Set.range Φ → X) := Module.Injective.pi k (fun _ => X)
  obtain ⟨e, he⟩ := Module.Baer.of_injective hinj I ψ
  have hcont : ∀ r : k, Continuous (fun x : Fin n → G => e r ⟨Φ x, x, rfl⟩) := fun r =>
    (continuous_of_discreteTopology (f := fun y : Set.range Φ => e r y)).comp
      (hΦ.subtype_mk fun x => ⟨x, rfl⟩)
  refine ⟨{ toFun := fun r => ⟨(fun x : Fin n → G => e r ⟨Φ x, x, rfl⟩ :
                ((groupCohomology.inhomogeneousCochains (rep k G X)).X n : Type)), hcont r⟩
            map_add' := fun r r' => by
              refine Subtype.ext (funext fun x => ?_)
              change e (r + r') ⟨Φ x, x, rfl⟩ = e r ⟨Φ x, x, rfl⟩ + e r' ⟨Φ x, x, rfl⟩
              rw [map_add]
              rfl
            map_smul' := fun r r' => by
              refine Subtype.ext (funext fun x => ?_)
              change e (r • r') ⟨Φ x, x, rfl⟩ = r • e r' ⟨Φ x, x, rfl⟩
              rw [map_smul]
              rfl }, fun a ha => ?_⟩
  have hpt : ∀ x : Fin n → G, e a ⟨Φ x, x, rfl⟩ = asFun k G X (g ⟨a, ha⟩).1 x := fun x => by
    rw [he a ha]
    exact key a ha _ x (⟨Φ x, x, rfl⟩ : Set.range Φ).2.choose_spec
  exact Subtype.ext (funext hpt)

/-- **The terms of the continuous cochain complex are injective.** PROVED. -/
theorem contCochains_injective [IsTopologicalGroup G] [ContinuousSMul G X] (n : ℕ) :
    Injective ((contCochains k G X).X n) :=
  Module.injective_object_of_injective_module k (contCochain k G X n)
    (inj := Module.Baer.injective (contCochain_baer n))

end Inj

/-! ### `urSelf` is a homotopy equivalence -/

section HEquiv

open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex ZInQ.Contrib.CloudB3RC53.TameModel

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- A zero module is injective. PROVED. -/
theorem injective_of_isZero {R : Type} [Ring R] {Z : ModuleCat.{0} R} (h : Limits.IsZero Z) :
    Injective Z :=
  { factors := fun _ _ _ => ⟨0, h.eq_of_tgt _ _⟩ }

variable {k : Type} [CommRing k] [TopologicalSpace k] [IsNoetherianRing k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (e : G ≃ₜ* TauCeti.zHat.{0}) (X : TopRep.{0} k G)
  [ContinuousSMul G X.V] [DiscreteTopology X.V] [Finite X.V] [Module.Injective k X.V]

omit [IsNoetherianRing k] [IsTopologicalGroup G] [ContinuousSMul G X.V] [DiscreteTopology X.V]
  [Finite X.V] [Module.Injective k X.V] in
/-- The Frobenius complex is concentrated in degrees `≥ 0`. PROVED. -/
theorem frobCx_strictlyGE : (frobCx (frob e X)).IsStrictlyGE 0 :=
  (CochainComplex.isStrictlyGE_iff _ 0).mpr fun i hi => isZero_X _ i (by omega) (by omega)

omit [IsNoetherianRing k] [IsTopologicalGroup G] [ContinuousSMul G X.V] [DiscreteTopology X.V]
  [Finite X.V] in
/-- The terms of the Frobenius complex are injective. PROVED. -/
theorem frobCx_injective (n : ℤ) : Injective ((frobCx (frob e X)).X n) := by
  by_cases h0 : n = 0
  · subst h0
    exact Injective.of_iso (HomologicalComplex.doubleXIso₀ _ rel01).symm
      (Module.injective_object_of_injective_module k X.V)
  · by_cases h1 : n = 1
    · subst h1
      exact Injective.of_iso (HomologicalComplex.doubleXIso₁ _ rel01 (by decide)).symm
        (Module.injective_object_of_injective_module k X.V)
    · exact injective_of_isZero (isZero_X _ n h0 h1)

omit [IsNoetherianRing k] [Finite X.V] [Module.Injective k X.V] in
/-- The local cochain complex is concentrated in degrees `≥ 0`. PROVED. -/
theorem locCC_strictlyGE : (locCC (k := k) (G := G) (M := X.V)).IsStrictlyGE 0 :=
  (CochainComplex.isStrictlyGE_iff _ 0).mpr fun i hi => by
    cases i with
    | ofNat m => exact (Int.not_lt.mpr (Int.natCast_nonneg m) hi).elim
    | negSucc m =>
      change Limits.IsZero (ModuleCat.of k PUnit)
      exact ModuleCat.isZero_of_subsingleton _

omit [Finite X.V] in
/-- The terms of the local cochain complex are injective. PROVED. -/
theorem locCC_injective (n : ℤ) : Injective ((locCC (k := k) (G := G) (M := X.V)).X n) := by
  cases n with
  | ofNat m => exact contCochains_injective m
  | negSucc m =>
    refine injective_of_isZero ?_
    change Limits.IsZero (ModuleCat.of k PUnit)
    exact ModuleCat.isZero_of_subsingleton _

/-- **`urSelf` is a homotopy equivalence** when it is a quasi-isomorphism: both complexes are
bounded below with injective terms, hence K-injective, and a quasi-isomorphism between
K-injective complexes is a homotopy equivalence (Mathlib's `IsKInjective.quasiIso_iff`). PROVED. -/
theorem urSelf_homotopyEquiv (hq : QuasiIso (urSelf e X)) :
    ∃ E : HomotopyEquiv (frobCx (frob e X)) (locCC (k := k) (G := G) (M := X.V)),
      E.hom = urSelf e X := by
  have := frobCx_strictlyGE e X
  have := locCC_strictlyGE (k := k) (G := G) X
  have : ∀ n, Injective ((frobCx (frob e X)).X n) := frobCx_injective e X
  have : ∀ n, Injective ((locCC (k := k) (G := G) (M := X.V)).X n) := locCC_injective X
  have := CochainComplex.isKInjective_of_injective (frobCx (frob e X)) 0
  have := CochainComplex.isKInjective_of_injective (locCC (k := k) (G := G) (M := X.V)) 0
  exact (CochainComplex.IsKInjective.quasiIso_iff (urSelf e X)).mp hq

/-- **The retraction** `ev : C^•_cont(G, X) → [X --(Φ−1)--> X]`, a homotopy inverse of `urSelf`.
Definition. -/
def urRetract (hq : QuasiIso (urSelf e X)) :
    locCC (k := k) (G := G) (M := X.V) ⟶ frobCx (frob e X) :=
  (urSelf_homotopyEquiv e X hq).choose.inv

/-- **The homotopy `h₀ : urSelf ∘ ev ≃ 𝟙`** on `C^•_cont(G, X)`. Definition. -/
def urHomotopy (hq : QuasiIso (urSelf e X)) :
    Homotopy (urRetract e X hq ≫ urSelf e X) (𝟙 (locCC (k := k) (G := G) (M := X.V))) :=
  (Homotopy.ofEq (congrArg (fun f => (urSelf_homotopyEquiv e X hq).choose.inv ≫ f)
    (urSelf_homotopyEquiv e X hq).choose_spec.symm)).trans
    (urSelf_homotopyEquiv e X hq).choose.homotopyInvHomId

/-- **The homotopy `ev ∘ urSelf ≃ 𝟙`** on the Frobenius complex. Definition. -/
def urHomotopy' (hq : QuasiIso (urSelf e X)) :
    Homotopy (urSelf e X ≫ urRetract e X hq) (𝟙 (frobCx (frob e X))) :=
  (Homotopy.ofEq (congrArg (fun f => f ≫ (urSelf_homotopyEquiv e X hq).choose.inv)
    (urSelf_homotopyEquiv e X hq).choose_spec.symm)).trans
    (urSelf_homotopyEquiv e X hq).choose.homotopyHomInvId

end HEquiv

/-! ### Morphisms of Selmer complexes up to a homotopy on the conditions -/

section SelHomH

open ZInQ.Contrib.CloudB3RC53.PairedFunctional

variable {S : Type} [CommRing S] {D₁ D₂ : SelData S} (φG : GHom D₁.G D₂.G)
  (φU : GHom D₁.U D₂.U) (φL : GHom D₁.L D₂.L) (H : ∀ n : ℤ, D₁.U.X n →ₗ[S] D₂.L.X (n - 1))

/-- A morphism of Selmer data in one degree corrected by `H`:
`(a, u, x) ↦ (φ_G a, φ_U u, φ_L x + H u)`. Definition. -/
def selHomHFun (n : ℤ) : selT D₁ n →ₗ[S] selT D₂ n :=
  (φG.f n n rfl ∘ₗ LinearMap.fst S _ _).prod
    ((φU.f n n rfl ∘ₗ LinearMap.fst S _ _ ∘ₗ LinearMap.snd S _ _).prod
      (φL.f (n - 1) (n - 1) rfl ∘ₗ LinearMap.snd S _ _ ∘ₗ LinearMap.snd S _ _ +
        H n ∘ₗ LinearMap.fst S _ _ ∘ₗ LinearMap.snd S _ _))

/-- **A morphism of Selmer complexes from a morphism of Selmer data that commutes with `ι` only
up to the homotopy `H`** (`H d + d H = φ_L ι₁ − ι₂ φ_U`): the cone functoriality for a
homotopy-commutative square, `(a, u, x) ↦ (φ_G a, φ_U u, φ_L x + H u)`. Definition (its chain
map property PROVED). -/
def selHomH (hres : ∀ n (a : D₁.G.X n),
      φL.f n n rfl (D₁.res.f n n rfl a) = D₂.res.f n n rfl (φG.f n n rfl a))
    (hH : ∀ i₁ (u : D₁.U.X (i₁ - 1)),
      H i₁ (D₁.U.d (i₁ - 1) i₁ (by omega) u) + D₂.L.d (i₁ - 1 - 1) (i₁ - 1) (by omega)
        (H (i₁ - 1) u) =
      φL.f (i₁ - 1) (i₁ - 1) rfl (D₁.ι.f (i₁ - 1) (i₁ - 1) rfl u) -
        D₂.ι.f (i₁ - 1) (i₁ - 1) rfl (φU.f (i₁ - 1) (i₁ - 1) rfl u)) :
    GHom (selCx D₁) (selCx D₂) where
  f i j h := by
    subst h
    exact selHomHFun φG φU φL H i
  comm i i₁ j j₁ hij h₁ h₂ hj c := by
    subst hij hj
    obtain ⟨a, u, x⟩ := c
    obtain rfl : i = i₁ - 1 := by omega
    refine Prod.ext (φG.comm _ _ _ _ rfl h₁ h₂ rfl a)
      (Prod.ext (φU.comm _ _ _ _ rfl h₁ h₂ rfl u) ?_)
    change φL.f (i₁ - 1) (i₁ - 1) rfl (D₁.res.f (i₁ - 1) (i₁ - 1) rfl a -
        D₁.ι.f (i₁ - 1) (i₁ - 1) rfl u - D₁.L.d (i₁ - 1 - 1) (i₁ - 1) (by omega) x) +
        H i₁ (D₁.U.d (i₁ - 1) i₁ h₁ u) =
      D₂.res.f (i₁ - 1) (i₁ - 1) rfl (φG.f (i₁ - 1) (i₁ - 1) rfl a) -
        D₂.ι.f (i₁ - 1) (i₁ - 1) rfl (φU.f (i₁ - 1) (i₁ - 1) rfl u) -
        D₂.L.d (i₁ - 1 - 1) (i₁ - 1) (by omega)
          (φL.f (i₁ - 1 - 1) (i₁ - 1 - 1) rfl x + H (i₁ - 1) u)
    have e := hH i₁ u
    rw [map_sub, map_sub, hres,
      φL.comm (i₁ - 1 - 1) (i₁ - 1) (i₁ - 1 - 1) (i₁ - 1) rfl (by omega) (by omega) rfl x,
      map_add, eq_sub_of_add_eq e]
    abel

end SelHomH

/-! ### The corrected switch at one unramified place -/

section PlSwitch

open NumberField IsDedekindDomain ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.TameModel ZInQ.Contrib.CloudB3RC53.RankCounts ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom selCx)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- A morphism of `ℤ`-graded complexes into `ofCC C` from a chain map out of `toCC`.
Definition. -/
def toOfCC {k : Type} [CommRing k] {N : GCx k} {C : CochainComplex (ModuleCat.{0} k) ℤ}
    (g : N.toCC ⟶ C) : GHom N (ofCC C) where
  f i j h := h ▸ (g.f i).hom
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    have e := congrArg (fun φ => φ.hom x) (g.comm i i₁)
    change (C.d i i₁).hom ((g.f i).hom x) = (g.f i₁).hom ((N.toCC.d i i₁).hom x) at e
    rw [ZInQ.Contrib.CloudB3RC53.PairedFunctional.GCx.toCC_d_hom N i i₁ h₁ x] at e
    exact e.symm

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  {k : Type} [CommRing k] [TopologicalSpace k] [IsNoetherianRing k]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (GKS K S) M]
  (w : Places K S) (X : TopRep.{0} k (GUr K w.1)) [ContinuousSMul (GUr K w.1) X.V]
  [DiscreteTopology X.V] [Finite X.V] [Module.Injective k X.V]
  (f : X.V →ₗ[k] M)
  (hf : ∀ (g : Gloc K w.1) (x : X.V), f (resUr K w.1 g • x) = locMap K S w.1 g • f x)

/-- The unramified cochains at `w`: `C^•_cont(G_w/I_w, X)`. Definition. -/
abbrev plU : GCx k := natCx (contCochains k (GUr K w.1) X.V)

/-- **The inflation condition at `w`** (Nekovář's form, D1's `urCond`): inflation along
`G_w → G_w/I_w` composed with `f`. Definition. -/
abbrev plSrc : GHom (plU K S w X) (genuineLq K S k M w) :=
  natHom (contCochainsMap (N := ResMod (locMap K S w.1) M) (resUr K w.1) f
    continuous_of_discreteTopology hf)

/-- **The retraction at `w`** `C^•_cont(G_w/I_w, X) → [X --(Φ−1)--> X]` (`urRetract`).
Definition. -/
abbrev plEv : GHom (plU K S w X) (genuineUq K S k w X) :=
  toOfCC (urRetract (eUr K w.1) X (urSelf_galois_quasiIso K w.1 X))

/-- **The correcting homotopy at `w`**: `−infl ∘ h₀`. Definition. -/
def plH (n : ℤ) : (plU K S w X).X n →ₗ[k] (genuineLq K S k M w).X (n - 1) :=
  -(((GHom.toCC (plSrc K S w X f hf)).f (n - 1)).hom ∘ₗ
    ((urHomotopy (eUr K w.1) X (urSelf_galois_quasiIso K w.1 X)).hom n (n - 1)).hom)

omit [IsNoetherianRing k] [Finite X.V] [Module.Injective k X.V] in
/-- The unramified cochains at `w` are those of `locCC` (definitional). PROVED. -/
theorem plU_toCC : (plU K S w X).toCC = locCC (k := k) (G := GUr K w.1) (M := X.V) :=
  rfl

/-- **The homotopy identity at `w`**:
`H d + d H = infl − urToLocal ∘ ev` on `C^•_cont(G_w/I_w, X)`. PROVED. -/
theorem plH_spec (i₁ : ℤ) (u : (plU K S w X).X (i₁ - 1)) :
    plH K S w X f hf i₁ ((plU K S w X).d (i₁ - 1) i₁ (by omega) u) +
      (genuineLq K S k M w).d (i₁ - 1 - 1) (i₁ - 1) (by omega) (plH K S w X f hf (i₁ - 1) u) =
    (plSrc K S w X f hf).f (i₁ - 1) (i₁ - 1) rfl u -
      (ofCCHom (urToLocal_galois K S w X f hf)).f (i₁ - 1) (i₁ - 1) rfl
        ((plEv K S w X).f (i₁ - 1) (i₁ - 1) rfl u) := by
  have hq := urSelf_galois_quasiIso K w.1 X
  have hc := (urHomotopy (eUr K w.1) X hq).comm (i₁ - 1)
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (i₁ - 1) i₁ by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (i₁ - 1 - 1) (i₁ - 1) by simp)] at hc
  have MI : (GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1) -
      (urRetract (eUr K w.1) X hq ≫ urSelf (eUr K w.1) X).f (i₁ - 1) ≫
        (GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1) =
      -((locCC (k := k) (G := GUr K w.1) (M := X.V)).d (i₁ - 1) i₁ ≫
          (urHomotopy (eUr K w.1) X hq).hom i₁ (i₁ - 1) ≫
          (GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1)) -
        ((urHomotopy (eUr K w.1) X hq).hom (i₁ - 1) (i₁ - 1 - 1) ≫
          (GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1 - 1) ≫
            (genuineLq K S k M w).toCC.d (i₁ - 1 - 1) (i₁ - 1)) := by
    have h2 := congrArg (· ≫ (GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1)) hc
    have h3 := (GHom.toCC (plSrc K S w X f hf)).comm (i₁ - 1 - 1) (i₁ - 1)
    simp only [Preadditive.add_comp, Category.assoc, HomologicalComplex.id_f,
      Category.id_comp] at h2
    refine (congrArg (fun φ => (GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1) - φ) h2).trans ?_
    refine Eq.trans ?_ (congrArg (fun φ => -((locCC (k := k) (G := GUr K w.1) (M := X.V)).d
      (i₁ - 1) i₁ ≫ (urHomotopy (eUr K w.1) X hq).hom i₁ (i₁ - 1) ≫
        (GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1)) -
        ((urHomotopy (eUr K w.1) X hq).hom (i₁ - 1) (i₁ - 1 - 1) ≫ φ)) h3.symm)
    abel
  have ev := congrArg (fun φ => φ.hom u) MI
  change ((GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1)).hom u -
      ((GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1)).hom
        (((urRetract (eUr K w.1) X hq ≫ urSelf (eUr K w.1) X).f (i₁ - 1)).hom u) =
      -((GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1)).hom
        (((urHomotopy (eUr K w.1) X hq).hom i₁ (i₁ - 1)).hom
          (((locCC (k := k) (G := GUr K w.1) (M := X.V)).d (i₁ - 1) i₁).hom u)) -
        ((genuineLq K S k M w).toCC.d (i₁ - 1 - 1) (i₁ - 1)).hom
          (((GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1 - 1)).hom
            (((urHomotopy (eUr K w.1) X hq).hom (i₁ - 1) (i₁ - 1 - 1)).hom u)) at ev
  have G1 : plH K S w X f hf i₁ ((plU K S w X).d (i₁ - 1) i₁ (by omega) u) =
      -((GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1)).hom
        (((urHomotopy (eUr K w.1) X hq).hom i₁ (i₁ - 1)).hom
          (((locCC (k := k) (G := GUr K w.1) (M := X.V)).d (i₁ - 1) i₁).hom u)) :=
    congrArg (fun z => -((GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1)).hom
        (((urHomotopy (eUr K w.1) X hq).hom i₁ (i₁ - 1)).hom z))
      (ZInQ.Contrib.CloudB3RC53.PairedFunctional.GCx.toCC_d_hom (plU K S w X) (i₁ - 1) i₁
        (by omega) u).symm
  have G2 : (genuineLq K S k M w).d (i₁ - 1 - 1) (i₁ - 1) (by omega)
        (plH K S w X f hf (i₁ - 1) u) =
      -((genuineLq K S k M w).toCC.d (i₁ - 1 - 1) (i₁ - 1)).hom
          (((GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1 - 1)).hom
            (((urHomotopy (eUr K w.1) X hq).hom (i₁ - 1) (i₁ - 1 - 1)).hom u)) :=
    (ZInQ.Contrib.CloudB3RC53.PairedFunctional.GCx.toCC_d_hom (genuineLq K S k M w)
      (i₁ - 1 - 1) (i₁ - 1) (by omega) (plH K S w X f hf (i₁ - 1) u)).symm.trans
      (map_neg ((genuineLq K S k M w).toCC.d (i₁ - 1 - 1) (i₁ - 1)).hom _)
  have e1 : (ofCCHom (urToLocal_galois K S w X f hf)).f (i₁ - 1) (i₁ - 1) rfl
      ((plEv K S w X).f (i₁ - 1) (i₁ - 1) rfl u) =
      ((GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1)).hom
        (((urRetract (eUr K w.1) X hq ≫ urSelf (eUr K w.1) X).f (i₁ - 1)).hom u) := by
    rw [ZInQ.Contrib.OneProof.Ms3StageInverseD2.urToLocal_galois_eq]
    rfl
  exact ((congrArg₂ (· + ·) G1 G2).trans (sub_eq_add_neg _ _).symm).trans
    (ev.symm.trans (congrArg (fun z => ((GHom.toCC (plSrc K S w X f hf)).f (i₁ - 1)).hom u - z)
      e1.symm))

/-! ### The corrected switch at all the unramified places -/

variable (S₀ : Set (HeightOneSpectrum (𝓞 K)))
  (Δ : LocalConditions k (GKS K S) (fun v : Places K S₀ => Gloc K v.1) (fun v => locMap K S v.1) M)
  {ι : Type} [DecidableEq ι] (place : ι × Bool → Places K S)
  (XX : (j : ι × Bool) → TopRep.{0} k (GUr K (place j).1))
  [∀ j, ContinuousSMul (GUr K (place j).1) (XX j).V] [∀ j, DiscreteTopology (XX j).V]
  [∀ j, Finite (XX j).V] [∀ j, Module.Injective k (XX j).V]
  (ff : (j : ι × Bool) → (XX j).V →ₗ[k] M)
  (hff : ∀ j (g : Gloc K (place j).1) (x : (XX j).V),
    ff j (resUr K (place j).1 g • x) = locMap K S (place j).1 g • ff j x)
  (EU : (j : ι × Bool) → ZInQ.Manuscript.RC.Limits.SplitInclusion
    (genuineUq K S k (place j) (XX j)) (genuineLq K S k M (place j)))

/-- **The intermediate conditions**: the old conditions `Δ` at `S₀`, and the inflation condition
`C^•_cont(G_w/I_w, X_w) → C^•_cont(G_w, M)` (Nekovář's form) at the unramified places.
Definition. -/
def midΔg : LocalConditions k (GKS K S) (presGv K S₀ S place) (presLoc K S₀ S place) M where
  U v := match v with
    | .inl v₀ => Δ.U v₀
    | .inr j => plU K S (place j) (XX j)
  i v := match v with
    | .inl v₀ => Δ.i v₀
    | .inr j => plSrc K S (place j) (XX j) (ff j) (hff j)

/-- The correcting homotopy at all places: `0` at `S₀`, `plH` at the unramified places.
Definition. -/
def plHAll (n : ℤ) :
    (selData k (GKS K S) (presGv K S₀ S place) (presLoc K S₀ S place) M
      (midΔg K S S₀ Δ place XX ff hff)).U.X n →ₗ[k]
    (suppDataS K S₀ S k M Δ place XX EU ∅).L.X (n - 1) :=
  LinearMap.pi fun v => match v with
    | .inl _ => 0
    | .inr j => plH K S (place j) (XX j) (ff j) (hff j) n ∘ₗ LinearMap.proj (Sum.inr j)

/-- **The corrected switch** `selCx (midΔg) → selCx (suppDataS … ∅)`: the identity on the global
cochains, the local complexes and the old conditions, `ev` at the unramified places, and the
local components corrected by `−infl ∘ h₀`; a strict morphism of complexes (`selHomH`).
Definition (its chain map property PROVED). -/
def plSwitch (hEU : ∀ j, (EU j).i = ofCCHom (urToLocal_galois K S (place j) (XX j) (ff j) (hff j))) :
    GHom (selCx (selData k (GKS K S) (presGv K S₀ S place) (presLoc K S₀ S place) M
      (midΔg K S S₀ Δ place XX ff hff)))
      (selCx (suppDataS K S₀ S k M Δ place XX EU ∅)) :=
  selHomH (ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom _)
    (piMap (A := (midΔg K S S₀ Δ place XX ff hff).U)
      (B := (presCondS K S₀ S k M Δ place XX EU ∅).U) fun v => match v with
      | .inl _ => ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom _
      | .inr j => plEv K S (place j) (XX j))
    (ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom _)
    (plHAll K S S₀ Δ place XX ff hff EU)
    (fun _ _ => rfl)
    (fun i₁ u => funext fun v => by
      match v with
      | .inl v₀ =>
        have hz : ∀ (C : GCx k) (a : C.X (i₁ - 1)),
            (0 : C.X (i₁ - 1)) + C.d (i₁ - 1 - 1) (i₁ - 1) (by omega) 0 = a - a :=
          fun C a => by rw [map_zero, add_zero, sub_self]
        exact hz _ _
      | .inr j =>
        have h := plH_spec K S (place j) (XX j) (ff j) (hff j) i₁ (u (.inr j))
        rw [← hEU j] at h
        exact h)

end PlSwitch

end ZInQ.Contrib.OneProof.Ms7Mx.Shared.UrHomotopy
