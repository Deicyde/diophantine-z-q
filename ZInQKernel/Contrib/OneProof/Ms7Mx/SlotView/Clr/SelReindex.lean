import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.FamCone
import ZInQKernel.Contrib.RC53Assist.ResidualFiniteness.StageResidual

/-!
# (clrIn-univ, comparison (i)) Re-indexing the places of a Selmer complex

Manuscript `diophantine_zq.tex` §9 (tex 3455–3463, 4142–4194): a Selmer complex only depends on its
family of local data up to re-indexing the places. Generic statements (no number-theoretic input):

* `piReindex e φ` (definition): the map `∏_{v} A v → ∏_{v'} B v'`, `x ↦ (v' ↦ φ v' (x (e v')))`,
  along an equivalence `e : ι' ≃ ι` of index types; **`piReindex_bijective`** (PROVED) when every
  `φ v'` is bijective in each degree;
* **`selReindex`** (definition) / **`selReindex_bijective`** (PROVED): for two `selData` with the same
  global group and module and place families matched by `e`, per-place maps of the conditions and of
  the local complexes compatible with the restrictions and the condition maps give a map of
  Selmer complexes, bijective in each degree when the per-place maps are;
* `localEqHom` (definition) / **`localEqHom_bijective`**, **`localEqHom_res`** (PROVED): the
  identification of the local complexes at two equal index values of a family factoring through a
  prime map (as `presGv` / `presLoc` do), compatible with restriction.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (selCxMap selCxMap_bijective)


section Pi

variable {k : Type} [CommRing k] {ι ι' : Type} (e : ι' ≃ ι) {A : ι → GCx k} {B : ι' → GCx k}

/-- **Re-indexing a product complex** along `e : ι' ≃ ι` and per-index maps
`φ v' : A (e v') → B v'`. Kind: definition. -/
def piReindex (φ : ∀ v', GHom (A (e v')) (B v')) : GHom (piCx A) (piCx B) where
  f i j h := LinearMap.pi fun v' => (φ v').f i j h ∘ₗ LinearMap.proj (e v')
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    funext v'
    exact (φ v').comm i i₁ j j₁ hij h₁ h₂ hj (x (e v'))

theorem piReindex_apply (φ : ∀ v', GHom (A (e v')) (B v')) (i j : ℤ) (h : i = j)
    (x : (piCx A).X i) (v' : ι') :
    ((piReindex e φ).f i j h x : ∀ v', (B v').X j) v' = (φ v').f i j h (x (e v')) :=
  rfl

/-- **Re-indexing is bijective** when every per-index map is. Kind: PROVED. -/
theorem piReindex_bijective (φ : ∀ v', GHom (A (e v')) (B v'))
    (hφ : ∀ v' n, Function.Bijective ((φ v').f n n rfl)) (n : ℤ) :
    Function.Bijective ((piReindex e φ).f n n rfl) := by
  have h1 : Function.Bijective (fun (x : ∀ v, (A v).X n) (v' : ι') => x (e v')) :=
    (Equiv.piCongrLeft (fun v => ((A v).X n : Type)) e).symm.bijective
  have h2 : Function.Bijective (fun (y : ∀ v', (A (e v')).X n) (v' : ι') => (φ v').f n n rfl (y v')) :=
    Function.Bijective.piMap fun v' => hφ v' n
  exact h2.comp h1

end Pi

section Sel

variable {k : Type} [CommRing k] (GS : Type) [Group GS] [TopologicalSpace GS]
  [IsTopologicalGroup GS] {ι ι' : Type} (e : ι' ≃ ι)
  (Gv : ι → Type) [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] (loc : ∀ v, Gv v →ₜ* GS)
  (Gv' : ι' → Type) [∀ v, Group (Gv' v)] [∀ v, TopologicalSpace (Gv' v)]
  [∀ v, IsTopologicalGroup (Gv' v)] (loc' : ∀ v, Gv' v →ₜ* GS)
  (M : Type) [AddCommGroup M] [Module k M] [DistribMulAction GS M] [SMulCommClass GS k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul GS M]
  (Δ : LocalConditions k GS Gv loc M) (Δ' : LocalConditions k GS Gv' loc' M)
  (ψU : ∀ v', GHom (Δ.U (e v')) (Δ'.U v'))
  (ψL : ∀ v', GHom (localCx k GS Gv loc M (e v')) (localCx k GS Gv' loc' M v'))
  (hres : ∀ v' (i j : ℤ) (h : i = j) (a : (globalCx k GS M).X i),
    (ψL v').f j j rfl ((natHom (resCochains (loc (e v')))).f i j h a) =
      (natHom (resCochains (loc' v'))).f i j h a)
  (hι : ∀ v' (i j : ℤ) (h : i = j) (u : (Δ.U (e v')).X i),
    (ψL v').f j j rfl ((Δ.i (e v')).f i j h u) = (Δ'.i v').f i j h ((ψU v').f i i rfl u))

def selReindexU : GHom (selData k GS Gv loc M Δ).U (selData k GS Gv' loc' M Δ').U :=
  piReindex e ψU

def selReindexL : GHom (selData k GS Gv loc M Δ).L (selData k GS Gv' loc' M Δ').L :=
  piReindex e ψL

include hres in
theorem selReindex_hres (i j : ℤ) (h : i = j) (a : (selData k GS Gv loc M Δ).G.X i) :
    (selReindexL GS e Gv loc Gv' loc' M Δ Δ' ψL).f j j rfl
        ((selData k GS Gv loc M Δ).res.f i j h a) =
      (selData k GS Gv' loc' M Δ').res.f i j h
        ((ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom (globalCx k GS M)).f i i rfl a) := by
  subst h
  exact funext fun v' => hres v' i i rfl a

include hι in
theorem selReindex_hι (i j : ℤ) (h : i = j) (u : (selData k GS Gv loc M Δ).U.X i) :
    (selReindexL GS e Gv loc Gv' loc' M Δ Δ' ψL).f j j rfl
        ((selData k GS Gv loc M Δ).ι.f i j h u) =
      (selData k GS Gv' loc' M Δ').ι.f i j h
        ((selReindexU GS e Gv loc Gv' loc' M Δ Δ' ψU).f i i rfl u) := by
  subst h
  exact funext fun v' => hι v' i i rfl (u (e v'))

/-- **Re-indexing the places of a Selmer complex** (tex 3455–3463): the identity on global
cochains, the per-place maps on conditions and local complexes. Kind: definition. -/
def selReindex :
    GHom (selCx (selData k GS Gv loc M Δ)) (selCx (selData k GS Gv' loc' M Δ')) :=
  selCxMap (D₁ := selData k GS Gv loc M Δ) (D₂ := selData k GS Gv' loc' M Δ')
    (ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom (globalCx k GS M))
    (selReindexU GS e Gv loc Gv' loc' M Δ Δ' ψU) (selReindexL GS e Gv loc Gv' loc' M Δ Δ' ψL)
    (selReindex_hres GS e Gv loc Gv' loc' M Δ Δ' ψL hres)
    (selReindex_hι GS e Gv loc Gv' loc' M Δ Δ' ψU ψL hι)

/-- **The re-indexed Selmer complex is isomorphic in each degree** when the per-place maps are
bijective in each degree. Kind: PROVED. -/
theorem selReindex_bijective (hU : ∀ v' n, Function.Bijective ((ψU v').f n n rfl))
    (hL : ∀ v' n, Function.Bijective ((ψL v').f n n rfl)) (n : ℤ) :
    Function.Bijective ((selReindex (GS := GS) (e := e) (Gv := Gv) (loc := loc) (Gv' := Gv')
      (loc' := loc') (M := M) (Δ := Δ) (Δ' := Δ') (ψU := ψU) (ψL := ψL) (hres := hres)
      (hι := hι)).f n n rfl) :=
  selCxMap_bijective _ _ _ _ _ (fun _ => Function.bijective_id)
    (piReindex_bijective e ψU hU) (piReindex_bijective e ψL hL) n

end Sel

/-! ### The local complexes at equal places -/

section LocalEq

variable {k : Type} [CommRing k] (GS : Type) [Group GS] [TopologicalSpace GS]
  [IsTopologicalGroup GS] {Pl : Type} (G'' : Pl → Type) [∀ p, Group (G'' p)]
  [∀ p, TopologicalSpace (G'' p)] [∀ p, IsTopologicalGroup (G'' p)] (loc'' : ∀ p, G'' p →ₜ* GS)
  (M : Type) [AddCommGroup M] [Module k M] [DistribMulAction GS M] [SMulCommClass GS k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul GS M]

/-- The local complex at a place `p` of a family of decomposition groups. Kind: definition. -/
abbrev localAtP (p : Pl) : GCx k :=
  natCx (contCochains k (G'' p) (ResMod (loc'' p) M))

/-- **The identification of the local complexes at equal places.** Kind: definition. -/
def localEqHom {p p' : Pl} (h : p = p') :
    GHom (localAtP (k := k) GS G'' loc'' M p) (localAtP (k := k) GS G'' loc'' M p') :=
  h ▸ ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom _

omit [IsTopologicalGroup GS] in
theorem localEqHom_bijective {p p' : Pl} (h : p = p') (n : ℤ) :
    Function.Bijective ((localEqHom (k := k) GS G'' loc'' M h).f n n rfl) := by
  subst h
  exact Function.bijective_id

/-- **The identification commutes with restriction.** Kind: PROVED. -/
theorem localEqHom_res {p p' : Pl} (h : p = p') (i : ℤ) (a : (globalCx k GS M).X i) :
    (localEqHom (k := k) GS G'' loc'' M h).f i i rfl
        ((natHom (resCochains (k := k) (M := M) (loc'' p))).f i i rfl a) =
      (natHom (resCochains (k := k) (M := M) (loc'' p'))).f i i rfl a := by
  subst h
  rfl

end LocalEq

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
