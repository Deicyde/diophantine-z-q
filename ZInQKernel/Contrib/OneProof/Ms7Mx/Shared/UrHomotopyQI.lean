import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Pl
import ZInQKernel.Contrib.OneProof.MsLemma88.SelChange
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaPi
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaSel

/-!
# The corrected switch is a quasi-isomorphism (shared)

Manuscript `diophantine_zq.tex`, tex 3470–3498. The strict switch `plSwitch` of
`Ms7Mx/Shared/UrHomotopy` is a quasi-isomorphism:

* `gLamQI_of_cycleHomotopy` (PROVED): a morphism with a backwards morphism that is a two-sided
  inverse up to homotopy on cycles satisfies the elementwise criterion `GLamQI · 1 univ`;
* `gLamQI_piMap` (PROVED): the criterion passes to products;
* `plEv_gLamQI` (PROVED): the retraction `ev` at an unramified place satisfies it (`urSelf`,
  `urHomotopy`, `urHomotopy'`);
* `quasiIso_selHomH` (PROVED): `selHomH` with identities on the global and local complexes and a
  quasi-isomorphism on the conditions is a quasi-isomorphism (MsLemma88's `selSES`, SelmerDuality's
  `quasiIso_τ₂`);
* **`plSwitch_quasiIso`** (PROVED).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Shared.UrHomotopy

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom selCx SelData)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)
open ZInQ.Contrib.OneProof.Ms3StageInverse (GLamQI)

section Criterion

variable {k : Type} [CommRing k]

/-- **The elementwise quasi-isomorphism criterion from a homotopy inverse on cycles.** PROVED. -/
theorem gLamQI_of_cycleHomotopy {E F : GCx k} (f : GHom E F) (g : GHom F E)
    (h : ∀ j : ℤ, E.X j →ₗ[k] E.X (j - 1)) (h' : ∀ j : ℤ, F.X j →ₗ[k] F.X (j - 1))
    (hE : ∀ j (x : E.X j), E.d j (j + 1) rfl x = 0 →
      g.f j j rfl (f.f j j rfl x) = x + E.d (j - 1) j (by omega) (h j x))
    (hF : ∀ j (y : F.X j), F.d j (j + 1) rfl y = 0 →
      f.f j j rfl (g.f j j rfl y) = y + F.d (j - 1) j (by omega) (h' j y)) :
    GLamQI f 1 Set.univ where
  ker j _ i hij x hx y hy := by
    obtain rfl : i = j - 1 := by omega
    refine ⟨g.f (j - 1) (j - 1) rfl y - h j x, ?_⟩
    have e1 := g.comm (j - 1) j (j - 1) j rfl hij hij rfl y
    rw [map_sub, ← e1, ← hy, hE j x hx, one_smul]
    abel
  coker j _ i hij y hy := by
    obtain rfl : i = j - 1 := by omega
    refine ⟨g.f j j rfl y, ?_, -h' j y, ?_⟩
    · rw [← g.comm j (j + 1) j (j + 1) rfl rfl rfl rfl y, hy, map_zero]
    · rw [map_neg, hF j y hy, one_smul]
      abel

/-- **The elementwise criterion passes to products.** PROVED. -/
theorem gLamQI_piMap {ι : Type} {A B : ι → GCx k} (f : ∀ v, GHom (A v) (B v))
    (hf : ∀ v, GLamQI (f v) 1 Set.univ) : GLamQI (piMap f) 1 Set.univ where
  ker j _ i hij x hx y hy := by
    have hxv : ∀ v, (A v).d j (j + 1) rfl (x v) = 0 := fun v => congrFun hx v
    have hyv : ∀ v, (f v).f j j rfl (x v) = (B v).d i j hij (y v) := fun v => congrFun hy v
    refine ⟨fun v => ((hf v).ker j trivial i hij (x v) (hxv v) (y v) (hyv v)).choose, ?_⟩
    funext v
    exact ((hf v).ker j trivial i hij (x v) (hxv v) (y v) (hyv v)).choose_spec
  coker j _ i hij y hy := by
    have hyv : ∀ v, (B v).d j (j + 1) rfl (y v) = 0 := fun v => congrFun hy v
    refine ⟨fun v => ((hf v).coker j trivial i hij (y v) (hyv v)).choose,
      funext fun v => ((hf v).coker j trivial i hij (y v) (hyv v)).choose_spec.1,
      fun v => ((hf v).coker j trivial i hij (y v) (hyv v)).choose_spec.2.choose, ?_⟩
    funext v
    exact ((hf v).coker j trivial i hij (y v) (hyv v)).choose_spec.2.choose_spec

/-- The identity satisfies the criterion. PROVED. -/
theorem gLamQI_id (E : GCx k) : GLamQI (ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom E) 1 Set.univ :=
  ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota.gLamQI_one_of_bijective _
    fun _ => Function.bijective_id

end Criterion

/-! ### The retraction at one place -/

section Place

open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex ZInQ.Contrib.CloudB3RC53.TameModel
  ZInQ.Contrib.CloudB3RC53.RankCounts ZInQ.Manuscript.RC.Wiring

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  {k : Type} [CommRing k] [TopologicalSpace k] [IsNoetherianRing k]
  (w : Places K S) (X : TopRep.{0} k (GUr K w.1)) [ContinuousSMul (GUr K w.1) X.V]
  [DiscreteTopology X.V] [Finite X.V] [Module.Injective k X.V]

/-- `ev ∘ urSelf ≃ 𝟙` read elementwise on `urCx`. PROVED. -/
theorem urHomotopy'_apply (hq : QuasiIso (urSelf (eUr K w.1) X)) (j : ℤ)
    (y : (genuineUq K S k w X).X j) :
    ((urSelf (eUr K w.1) X ≫ urRetract (eUr K w.1) X hq).f j).hom y =
      (show (genuineUq K S k w X).X j from
          ((urHomotopy' (eUr K w.1) X hq).hom (j + 1) j).hom
            ((genuineUq K S k w X).d j (j + 1) rfl y)) +
        (genuineUq K S k w X).d (j - 1) j (by omega)
          (show (genuineUq K S k w X).X (j - 1) from
            ((urHomotopy' (eUr K w.1) X hq).hom j (j - 1)).hom y) + y := by
  have hc := (urHomotopy' (eUr K w.1) X hq).comm j
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel j (j + 1) by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (j - 1) j by simp)] at hc
  exact congrArg (fun φ => φ.hom y) hc

/-- `urSelf ∘ ev ≃ 𝟙` read elementwise on the cochains. PROVED. -/
theorem urHomotopy_apply (hq : QuasiIso (urSelf (eUr K w.1) X)) (j : ℤ)
    (x : (locCC (k := k) (G := GUr K w.1) (M := X.V)).X j) :
    ((urRetract (eUr K w.1) X hq ≫ urSelf (eUr K w.1) X).f j).hom x =
      ((urHomotopy (eUr K w.1) X hq).hom (j + 1) j).hom
          (((locCC (k := k) (G := GUr K w.1) (M := X.V)).d j (j + 1)).hom x) +
        ((locCC (k := k) (G := GUr K w.1) (M := X.V)).d (j - 1) j).hom
          (((urHomotopy (eUr K w.1) X hq).hom j (j - 1)).hom x) + x := by
  have hc := (urHomotopy (eUr K w.1) X hq).comm j
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel j (j + 1) by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (j - 1) j by simp)] at hc
  exact congrArg (fun φ => φ.hom x) hc

/-- **The retraction at `w` satisfies the elementwise quasi-isomorphism criterion**: `urSelf`
is an inverse up to the homotopies `urHomotopy`, `urHomotopy'`. PROVED. -/
theorem plEv_gLamQI : GLamQI (plEv K S w X) 1 Set.univ := by
  have hq := urSelf_galois_quasiIso K w.1 X
  refine gLamQI_of_cycleHomotopy (E := plU K S w X) (F := genuineUq K S k w X) (plEv K S w X)
    (ofCCHom (urSelf (eUr K w.1) X))
    (fun j => ((urHomotopy (eUr K w.1) X hq).hom j (j - 1)).hom)
    (fun j => ((urHomotopy' (eUr K w.1) X hq).hom j (j - 1)).hom) (fun j x hx => ?_)
    (fun j y hy => ?_)
  · have h0 : ((locCC (k := k) (G := GUr K w.1) (M := X.V)).d j (j + 1)).hom x = 0 :=
      (ZInQ.Contrib.CloudB3RC53.PairedFunctional.GCx.toCC_d_hom (plU K S w X) j (j + 1) rfl
        x).trans hx
    have h1 := ZInQ.Contrib.CloudB3RC53.PairedFunctional.GCx.toCC_d_hom (plU K S w X) (j - 1) j
      (by omega) (((urHomotopy (eUr K w.1) X hq).hom j (j - 1)).hom x)
    exact (urHomotopy_apply K S w X hq j x).trans
      (by rw [h0, map_zero, zero_add]; exact (add_comm _ _).trans (congrArg (x + ·) h1))
  · refine (urHomotopy'_apply K S w X hq j y).trans ?_
    have hz : (show (genuineUq K S k w X).X j from
        ((urHomotopy' (eUr K w.1) X hq).hom (j + 1) j).hom
          ((genuineUq K S k w X).d j (j + 1) rfl y)) = 0 :=
      (congrArg (fun z => ((urHomotopy' (eUr K w.1) X hq).hom (j + 1) j).hom z) hy).trans
        (map_zero _)
    exact (congrArg (fun z => z + (genuineUq K S k w X).d (j - 1) j (by omega)
        (show (genuineUq K S k w X).X (j - 1) from
          ((urHomotopy' (eUr K w.1) X hq).hom j (j - 1)).hom y) + y) hz).trans
      ((congrArg (· + y) (zero_add _)).trans (add_comm _ _))

end Place

/-! ### The corrected switch is a quasi-isomorphism -/

section Switch

open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex ZInQ.Contrib.CloudB3RC53.TameModel
  ZInQ.Contrib.CloudB3RC53.RankCounts ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.MsLemma88 (selSES selSES_shortExact selDataOf)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  {k : Type} [CommRing k] [TopologicalSpace k] [IsNoetherianRing k]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (GKS K S) M]
  (S₀ : Set (HeightOneSpectrum (𝓞 K)))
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

/-- **The condition map of the corrected switch is a quasi-isomorphism**: the identity at the old
places and the retraction `ev` at the unramified ones. PROVED. -/
theorem plEvAll_quasiIso :
    QuasiIso (GHom.toCC (piMap (A := (midΔg K S S₀ Δ place XX ff hff).U)
      (B := (presCondS K S₀ S k M Δ place XX EU ∅).U) fun v => match v with
        | .inl _ => ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom _
        | .inr j => plEv K S (place j) (XX j))) :=
  ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota.quasiIso_of_gLamQI_one _
    (gLamQI_piMap _ fun v => match v with
      | .inl _ => gLamQI_id _
      | .inr j => plEv_gLamQI K S (place j) (XX j))

/-- **The corrected switch is a quasi-isomorphism**: both Selmer complexes sit in the short exact
sequence of MsLemma88 over the same fibre of `res`, the switch is the identity on that fibre and
the quasi-isomorphism `plEvAll` on the conditions, so SelmerDuality's `quasiIso_τ₂` applies.
PROVED. -/
theorem plSwitch_quasiIso
    (hEU : ∀ j, (EU j).i = ofCCHom (urToLocal_galois K S (place j) (XX j) (ff j) (hff j))) :
    QuasiIso (GHom.toCC (plSwitch K S S₀ Δ place XX ff hff EU hEU)) := by
  have hq := plEvAll_quasiIso K S S₀ Δ place XX ff hff EU
  let G := (suppDataS K S₀ S k M Δ place XX EU ∅).G
  let L := (suppDataS K S₀ S k M Δ place XX EU ∅).L
  let res := (suppDataS K S₀ S k M Δ place XX EU ∅).res
  let φ := piMap (A := (midΔg K S S₀ Δ place XX ff hff).U)
    (B := (presCondS K S₀ S k M Δ place XX EU ∅).U) (fun v => match v with
      | .inl _ => ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom _
      | .inr j => plEv K S (place j) (XX j))
  let Φ : selSES G L res (piMap (midΔg K S S₀ Δ place XX ff hff).i) ⟶
      selSES G L res (piMap (presCondS K S₀ S k M Δ place XX EU ∅).i) :=
    { τ₁ := 𝟙 _
      τ₂ := GHom.toCC (plSwitch K S S₀ Δ place XX ff hff EU hEU)
      τ₃ := GHom.toCC φ
      comm₁₂ := by
        ext n c
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · show (0 : (piCx (presCondS K S₀ S k M Δ place XX EU ∅).U).X n) =
            φ.f n n rfl (0 : (piCx (midΔg K S S₀ Δ place XX ff hff).U).X n)
          exact (map_zero _).symm
        · show (c.2 : (suppDataS K S₀ S k M Δ place XX EU ∅).L.X (n - 1)) =
            c.2 + plHAll K S S₀ Δ place XX ff hff EU n
              (0 : (piCx (midΔg K S S₀ Δ place XX ff hff).U).X n)
          exact ((congrArg (fun z => c.2 + z) (map_zero
            (plHAll K S S₀ Δ place XX ff hff EU n))).trans (add_zero _)).symm
      comm₂₃ := rfl }
  have hτ₁ : QuasiIso Φ.τ₁ := by
    change QuasiIso (𝟙 (selSES G L res (piMap (midΔg K S S₀ Δ place XX ff hff).i)).X₁)
    infer_instance
  exact ZInQ.Contrib.CloudB3RC53.SelmerDuality.quasiIso_τ₂ Φ
    (selSES_shortExact G L res _) (selSES_shortExact G L res _) hτ₁ hq

end Switch

end ZInQ.Contrib.OneProof.Ms7Mx.Shared.UrHomotopy
