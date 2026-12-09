import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Cond
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Pl
/-!
# Rank 10, b′ at `P₀`: the ι square at an unramified place (BP0PlSq)

Generic: with coefficient identifications `e` (unramified) and `eL` (local) agreeing on the inflation
`f`, the base change of `plSrc` and the model's `MdMidUr` commute with `coefNInv`. Instantiate this
statement; never re-prove such a square at a presentation (slow unification there). Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0

open NumberField IsDedekindDomain TensorProduct ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom)
open ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota (coefN coefN_tmul coefNInv coefNInv_eq_of coefN_coefNInv)
attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

section Gen

variable {k A : Type} [CommRing k] [CommRing A] [Algebra A k] {G H : Type} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [CompactSpace G] [CompactSpace H] {π π' : H →ₜ* G}
  {X : Type} {_ : AddCommGroup X} {_ : Module A X} {_ : DistribMulAction G X} {_ : SMulCommClass G A X}
  {_ : TopologicalSpace X} {_ : DiscreteTopology X} {_ : ContinuousSMul G X}
  {N : Type} {_ : AddCommGroup N} {_ : Module A N} {_ : DistribMulAction H N} {_ : SMulCommClass H A N}
  {_ : TopologicalSpace N} {_ : DiscreteTopology N} {_ : ContinuousSMul H N}
  {M₁ : Type} {_ : AddCommGroup M₁} {_ : Module k M₁} {_ : DistribMulAction G M₁}
  {_ : SMulCommClass G k M₁} {_ : TopologicalSpace M₁} {_ : DiscreteTopology M₁} {_ : ContinuousSMul G M₁}
  {M₂ : Type} {_ : AddCommGroup M₂} {_ : Module k M₂} {_ : DistribMulAction H M₂}
  {_ : SMulCommClass H k M₂} {_ : TopologicalSpace M₂} {_ : DiscreteTopology M₂} {_ : ContinuousSMul H M₂}
  {f : X →ₗ[A] N} {hf : ∀ (h : H) (x : X), f (π' h • x) = h • f x}
  {ι : M₁ →ₗ[k] M₂} {hι : ∀ (h : H) (m : M₁), ι (π h • m) = h • ι m}
  {e : k ⊗[A] X ≃ₗ[k] M₁} {he : ∀ (g : G) m, e (1 ⊗ₜ (g • m)) = g • e (1 ⊗ₜ m)}
  {eL : k ⊗[A] N ≃ₗ[k] M₂} {heL : ∀ (h : H) m, eL (1 ⊗ₜ (h • m)) = h • eL (1 ⊗ₜ m)}

/-- **The generic square** (abstract coefficients; `ι` in place of the model's identity). PROVED. -/
theorem plSqGen (hπ : ∀ h, π' h = π h) (hpt : ∀ x : X, @Eq M₂ (eL (1 ⊗ₜ f x)) (ι (e (1 ⊗ₜ x))))
    (i : ℤ) (a : (natCx (contCochains k G M₁)).X i) :
    (coefNInv k eL heL).f i i rfl
        ((natHom (contCochainsMap π ι continuous_of_discreteTopology hι)).f i i rfl a) =
      (bcHom k (natHom (contCochainsMap π' f continuous_of_discreteTopology hf))).f i i rfl
        ((coefNInv k e he).f i i rfl a) := by
  refine coefNInv_eq_of k _ _ i _ _ ?_
  conv_rhs => rw [← coefN_coefNInv k e he i a]
  generalize (coefNInv k e he).f i i rfl a = z
  cases i with
  | negSucc m => exact Subsingleton.elim (α := PUnit) _ _
  | ofNat m =>
    induction z using TensorProduct.inductionOn with
    | tmul b c => exact (congrArg ((coefN k eL heL).f _ _ rfl) (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.bcHom_tmul
        k _ (Int.ofNat m) b c)).trans ((coefN_tmul k eL heL (Int.ofNat m) b _).trans
        ((congrArg (b • ·) (Subtype.ext (funext fun g => (congrArg (fun y => eL (1 ⊗ₜ f
          (cfun (k := A) (n := m) c y))) (funext fun j => hπ (g j))).trans (hpt _)))).trans ((LinearMap.map_smul _ b _).symm.trans
          (congrArg ((natHom (contCochainsMap π ι continuous_of_discreteTopology hι)).f _ _ rfl)
            (coefN_tmul k e he (Int.ofNat m) b c).symm))))
    | add x y hx hy => exact (congrArg ((coefN k eL heL).f _ _ rfl) (map_add _ x y)).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans ((map_add _ _ _).symm.trans (congrArg _ (map_add _ x y).symm))))

end Gen

section GenUr

variable {k A : Type} [CommRing k] [CommRing A] [Algebra A k] [TopologicalSpace A] {GS : Type} {_ : Group GS}
  {_ : TopologicalSpace GS} {GS' : Type} {_ : Group GS'} {_ : TopologicalSpace GS'} {infl : GS' →ₜ* GS}
  {κ : Type} {Gq : κ → Type} {_ : ∀ q, Group (Gq q)} {_ : ∀ q, TopologicalSpace (Gq q)}
  [∀ q, IsTopologicalGroup (Gq q)] {locq : ∀ q, Gq q →ₜ* GS'} {Gur : κ → Type}
  {_ : ∀ q, Group (Gur q)} {_ : ∀ q, TopologicalSpace (Gur q)} [∀ q, IsTopologicalGroup (Gur q)]
  {π : ∀ q, Gq q →ₜ* Gur q} {ψ : ∀ q, Gur q →ₜ* GS} {M : Type} {_ : AddCommGroup M} {_ : Module k M}
  {_ : DistribMulAction GS M} [SMulCommClass GS k M] {_ : TopologicalSpace M} [DiscreteTopology M]
  [ContinuousSMul GS M] {hψ : ∀ q g, infl (locq q g) = ψ q (π q g)} {q : κ}
  [CompactSpace (Gq q)] [CompactSpace (Gur q)]
  {X : TopRep.{0} A (Gur q)} [ContinuousSMul (Gur q) X.V] [DiscreteTopology X.V]
  {N : Type} {_ : AddCommGroup N} {_ : Module A N} {_ : DistribMulAction (Gq q) N}
  {_ : SMulCommClass (Gq q) A N} {_ : TopologicalSpace N} [DiscreteTopology N] {_ : ContinuousSMul (Gq q) N}
  {π' : Gq q →ₜ* Gur q} {f : X.V →ₗ[A] N} {hf : ∀ h x, f (π' h • x) = h • f x}
  {e : k ⊗[A] X.V ≃ₗ[k] ResMod (ψ q) M} {he : ∀ (g : Gur q) m, e (1 ⊗ₜ (g • m)) = g • e (1 ⊗ₜ m)}
  {eL : k ⊗[A] N ≃ₗ[k] ResMod (locq q) (ResMod infl M)}
  {heL : ∀ (h : Gq q) m, eL (1 ⊗ₜ (h • m)) = h • eL (1 ⊗ₜ m)}

/-- The pointwise compatibility of `e`, `eL` along `f`, as one named proposition. -/
def HptProp : Prop := ∀ x : X.V, @Eq M (eL (1 ⊗ₜ f x)) (e (1 ⊗ₜ x))

/-- **The square at main's inflation condition `urCond`.** PROVED. -/
theorem plSqUr (hπ : ∀ h, π' h = π q h) (hpt : HptProp (M := M) (f := f) (e := e) (eL := eL)) (i : ℤ)
    (a : (natCx (contCochains k (Gur q) (ResMod (ψ q) M))).X i) :
    (coefNInv k eL heL).f i i rfl ((natHom (urCond (k := k) (M := M) hψ q)).f i i rfl a) =
      (bcHom k (natHom (contCochainsMap π' f continuous_of_discreteTopology hf))).f i i rfl
        ((coefNInv k e he).f i i rfl a) :=
  plSqGen hπ (fun x => hpt x) i a

end GenUr

variable {K : Type} [Field K] [NumberField K] {Pk S₀ Sp : Set (HeightOneSpectrum (𝓞 K))}
  (hPkS₀ : Pk ⊆ S₀) (hS₀Sp : S₀ ⊆ Sp) {k A : Type} [CommRing k] [CommRing A] [Algebra A k]
  [TopologicalSpace A] {M : Type}
  [AddCommGroup M] [Module k M] [DistribMulAction (GKS K Pk) M] [SMulCommClass (GKS K Pk) k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (GKS K Pk) M]
  {N : Type} [AddCommGroup N] [Module A N] [DistribMulAction (GKS K Sp) N] [SMulCommClass (GKS K Sp) A N]
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul (GKS K Sp) N]
  (w : Places K Sp) (hw : w.1 ∉ S₀) (X : TopRep.{0} A (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K w.1))
  [ContinuousSMul (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K w.1) X.V] [DiscreteTopology X.V]
  (f : X.V →ₗ[A] N)
  (hf : ∀ (g : Gloc K w.1) (x : X.V),
    f (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.resUr K w.1 g • x) = locMap K Sp w.1 g • f x)
  (e : k ⊗[A] X.V ≃ₗ[k] ResMod (urFactor K (newPlace w hw)) (InflMod hPkS₀ M))
  (he : ∀ (h : ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K w.1) m, e (1 ⊗ₜ (h • m)) = h • e (1 ⊗ₜ m))
  (eL : k ⊗[A] ResMod (locMap K Sp w.1) N ≃ₗ[k] ResMod (locMap K Sp w.1) (InflMod hS₀Sp (InflMod hPkS₀ M)))
  (heL : ∀ (h : Gloc K w.1) m, eL (1 ⊗ₜ (h • m)) = h • eL (1 ⊗ₜ m))
  (hpt : HptProp (Gq := fun q : NewPlaces K S₀ Sp => Gloc K q.1)
    (Gur := fun q : NewPlaces K S₀ Sp => ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q.1)
    (infl := inflMap K hS₀Sp) (locq := fun q : NewPlaces K S₀ Sp => locMap K Sp q.1)
    (ψ := fun q : NewPlaces K S₀ Sp => urFactor K q) (M := InflMod hPkS₀ M) (q := newPlace w hw)
    (N := ResMod (locMap K Sp w.1) N) (f := (f : X.V →ₗ[A] ResMod (locMap K Sp w.1) N)) (e := e) (eL := eL))

include hpt in
/-- **The ι square at an unramified place.** PROVED. -/
theorem plSq (i : ℤ) (a : (MdMidUpl hPkS₀ (k := k) (M := M) (newPlace w hw)).X i) :
    (coefNInv k eL heL).f i i rfl ((MdMidUr hPkS₀ hS₀Sp (k := k) (M := M) (newPlace w hw)).f i i rfl a) =
      (bcHom k (ZInQ.Contrib.OneProof.Ms7Mx.Shared.UrHomotopy.plSrc K Sp w X f hf)).f i i rfl
        ((coefNInv k e he).f i i rfl a) := by
  refine plSqUr (Gq := fun q : NewPlaces K S₀ Sp => Gloc K q.1)
    (Gur := fun q : NewPlaces K S₀ Sp => ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q.1)
    (infl := inflMap K hS₀Sp) (locq := fun q : NewPlaces K S₀ Sp => locMap K Sp q.1)
    (π := fun q : NewPlaces K S₀ Sp => urRes K q.1) (ψ := fun q : NewPlaces K S₀ Sp => urFactor K q)
    (M := InflMod hPkS₀ M) (q := newPlace w hw)
    (hψ := fun q g => (locMap_compat K hS₀Sp q.1 g).trans (urFactor_spec K q g))
    (π' := ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.resUr K w.1) (N := ResMod (locMap K Sp w.1) N)
    (f := (f : X.V →ₗ[A] ResMod (locMap K Sp w.1) N)) (e := e) (eL := eL) ?_ ?_ i a
  · exact fun _ => rfl
  · exact hpt

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
