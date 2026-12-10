import ZInQKernel.Contrib.OneProof.Ms3StageInverseD1.CoefBase
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.SelModT

/-!
# Coefficient reduction of genuine Selmer data, as an isomorphism out of a base change

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5324) and the support change at the moving
prime (tex 3483–3496): the Selmer complex of `T₂E` modulo `2^s` is the Selmer complex of
`T₂E/2^s` with the reduced local conditions.

For genuine Selmer data `selData R G_S (G_v) (loc_v) T Δ₀` over `R`, a coefficient map
`f : T → N` semilinear along `algebraMap R A`, continuous and `G_S`-equivariant, gives

* `bcConditions f Δ₀` (definition): the local conditions over `A` with `U_v := A ⊗ U_v⁰` and
  `i_v := (reduction of local cochains) ∘ (A ⊗ i_v⁰)`;
* `selRedHom` (definition, identities PROVED): the map of Selmer data
  `A ⊗ selData Δ₀ → selData (bcConditions f Δ₀)` (no correction term);
* **`selRedGHom`**: the chain map `A ⊗ C_f(G_S, T; Δ₀) → C_f(G_S, N; bcConditions f Δ₀)`
  (main's `selBcGHom` followed by `selRedHom`);
* **`selRedGHom_bijective`** (PROVED): bijective in every degree in which the global and local
  cochain reductions are bijective.

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseD1

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom SelData.bc selBcEquiv)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (SelDataHom selBcGHom)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp zeroGHom)

section Generic

variable {R : Type} [CommRing R] (A : Type) [CommRing A] [Algebra R A]
  {GS : Type} [Group GS] [TopologicalSpace GS] [IsTopologicalGroup GS]
  {ι : Type} {Gv : ι → Type} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] {loc : ∀ v, Gv v →ₜ* GS}
  {T : Type} [AddCommGroup T] [Module R T] [DistribMulAction GS T] [SMulCommClass GS R T]
  [TopologicalSpace T] [ContinuousAdd T] [ContinuousConstSMul R T] [ContinuousSMul GS T]
  {N : Type} [AddCommGroup N] [Module A N] [DistribMulAction GS N] [SMulCommClass GS A N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul A N] [ContinuousSMul GS N]
  (f : T →ₛₗ[algebraMap R A] N) (hfc : Continuous f)
  (hf : ∀ (g : GS) (t : T), f (g • t) = g • f t)

/-- The reduction of global continuous cochains. Definition. -/
def globalRed : CoefficientComplexMap (algebraMap R A) (globalCx R GS T) (globalCx A GS N) :=
  continuousCoefficientComplexMap f hfc hf

/-- The reduction of the local continuous cochains at `v` (`G_v` acting through `loc_v`).
Definition. -/
def localRed (v : ι) :
    CoefficientComplexMap (algebraMap R A) (localCx R GS Gv loc T v) (localCx A GS Gv loc N v) :=
  continuousCoefficientComplexMap (G := Gv v) (M := ResMod (loc v) T) (N := ResMod (loc v) N)
    f hfc (fun g t => hf (loc v g) t)

/-- **The reduced local conditions**: `U_v := A ⊗ U_v⁰`, with `i_v` the reduction of local
cochains after `A ⊗ i_v⁰`. Definition. -/
def bcConditions (Δ₀ : LocalConditions R GS Gv loc T) : LocalConditions A GS Gv loc N :=
  ⟨fun v => bcCx A (Δ₀.U v),
    fun v => ghomComp (bcHom A (Δ₀.i v)) (coefGHom A (localRed A f hfc hf v))⟩

/-- **The map of Selmer data `A ⊗ selData Δ₀ → selData (bcConditions f Δ₀)`**: global and local
reductions, the identity on the conditions, no correction. Definition (identities PROVED). -/
def selRedHom (Δ₀ : LocalConditions R GS Gv loc T) :
    SelDataHom (SelData.bc A (selData R GS Gv loc T Δ₀))
      (selData A GS Gv loc N (bcConditions A f hfc hf Δ₀)) where
  φG := coefGHom A (globalRed A f hfc hf)
  φU := coefGHom A (CoefficientComplexMap.pi fun v => bcUnit A (Δ₀.U v))
  φL := coefGHom A (CoefficientComplexMap.pi (localRed A f hfc hf))
  κ := zeroGHom _ _
  hι i j h u := by
    subst h
    induction u using TensorProduct.inductionOn with
    | tmul a x =>
      funext v
      have key : ((bcConditions A f hfc hf Δ₀).i v).f i i rfl
          ((1 : A) ⊗ₜ[R] (x : ∀ w, (Δ₀.U w).X i) v) =
          (localRed A f hfc hf v).f i ((Δ₀.i v).f i i rfl ((x : ∀ w, (Δ₀.U w).X i) v)) :=
        (coefGHom_tmul A (localRed A f hfc hf v) i 1 _).trans (one_smul A _)
      exact (((bcConditions A f hfc hf Δ₀).i v).f i i rfl).map_smul a _ |>.trans
        (congrArg (a • ·) key)
    | add x y hx hy => erw [map_add, map_add, hx, hy, map_add, map_add]
  hres i j h a := by
    subst h
    have hz : (zeroGHom (SelData.bc A (selData R GS Gv loc T Δ₀)).G
        (selData A GS Gv loc N (bcConditions A f hfc hf Δ₀)).U).f i i rfl a = 0 := rfl
    rw [hz, map_zero, add_zero]
    clear hz
    induction a using TensorProduct.inductionOn with
    | tmul b c =>
      funext v
      change (natHom (resCochains (k := A) (M := N) (loc v))).f i i rfl
          (b • (globalRed A f hfc hf).f i c) =
        b • (localRed A f hfc hf v).f i
          ((natHom (resCochains (k := R) (M := T) (loc v))).f i i rfl c)
      rw [map_smul]
      congr 1
      cases i <;> rfl
    | add x y hx hy =>
      erw [map_add, map_add, hx, hy, ← map_add]
      exact congrArg _ (map_add _ x y).symm

/-- The components of `selRedHom`: `(a, u, x) ↦ (φ_G a, φ_U u, φ_L x)`. PROVED. -/
theorem selRedHom_toGHom_f (Δ₀ : LocalConditions R GS Gv loc T) (n : ℤ) :
    ⇑((selRedHom A f hfc hf Δ₀).toGHom.f n n rfl) =
      Prod.map ⇑((coefGHom A (globalRed A f hfc hf)).f n n rfl)
        (Prod.map ⇑((coefGHom A (CoefficientComplexMap.pi fun v => bcUnit A (Δ₀.U v))).f n n rfl)
          ⇑((coefGHom A (CoefficientComplexMap.pi (localRed (Gv := Gv) (loc := loc) A f hfc hf))).f
            (n - 1) (n - 1) rfl)) := by
  funext c
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact add_zero _

/-- **`selRedHom` is bijective in degree `n`** when the global reduction is bijective in degree
`n` and the local reductions in degree `n − 1` (finite index). PROVED. -/
theorem selRedHom_toGHom_bijective [Fintype ι] [DecidableEq ι]
    (Δ₀ : LocalConditions R GS Gv loc T) (n : ℤ)
    (hG : Function.Bijective ((coefGHom A (globalRed A f hfc hf)).f n n rfl))
    (hL : ∀ v, Function.Bijective
      ((coefGHom A (localRed (Gv := Gv) (loc := loc) A f hfc hf v)).f (n - 1) (n - 1) rfl)) :
    Function.Bijective ((selRedHom A f hfc hf Δ₀).toGHom.f n n rfl) := by
  rw [selRedHom_toGHom_f]
  exact hG.prodMap ((coefGHom_pi_bijective A _ n fun v => coefGHom_bcUnit_bijective A _ n).prodMap
    (coefGHom_pi_bijective A _ (n - 1) hL))

/-- **The reduction chain map `A ⊗ C_f(G_S, T; Δ₀) → C_f(G_S, N; bcConditions f Δ₀)`**: main's
`selBcGHom` followed by `selRedHom`. Definition. -/
def selRedGHom (Δ₀ : LocalConditions R GS Gv loc T) :
    GHom (bcCx A (selCx (selData R GS Gv loc T Δ₀)))
      (selCx (selData A GS Gv loc N (bcConditions A f hfc hf Δ₀))) :=
  ghomComp (selBcGHom A (selData R GS Gv loc T Δ₀)) (selRedHom A f hfc hf Δ₀).toGHom

/-- **The reduction chain map is bijective in degree `n`** under the hypotheses of
`selRedHom_toGHom_bijective`. PROVED. -/
theorem selRedGHom_bijective [Fintype ι] [DecidableEq ι]
    (Δ₀ : LocalConditions R GS Gv loc T) (n : ℤ)
    (hG : Function.Bijective ((coefGHom A (globalRed A f hfc hf)).f n n rfl))
    (hL : ∀ v, Function.Bijective
      ((coefGHom A (localRed (Gv := Gv) (loc := loc) A f hfc hf v)).f (n - 1) (n - 1) rfl)) :
    Function.Bijective ((selRedGHom A f hfc hf Δ₀).f n n rfl) :=
  (selRedHom_toGHom_bijective A f hfc hf Δ₀ n hG hL).comp
    (selBcEquiv A (selData R GS Gv loc T Δ₀) n).bijective

/-- **The reduction chain map on pure tensors**: `a ⊗ (x_G, x_U, x_L) ↦
(a ⊗ x_G ↦ a • f(x_G), (a ⊗ x_U(v))_v, a • f(x_L))` through the component chain maps.
PROVED. -/
theorem selRedGHom_tmul (Δ₀ : LocalConditions R GS Gv loc T) (n : ℤ) (a : A)
    (x : selT (selData R GS Gv loc T Δ₀) n) :
    (selRedGHom A f hfc hf Δ₀).f n n rfl (a ⊗ₜ[R] x) =
      ((coefGHom A (globalRed A f hfc hf)).f n n rfl (a ⊗ₜ[R] x.1),
        (show (selData A GS Gv loc N (bcConditions A f hfc hf Δ₀)).U.X n from
          (coefGHom A (CoefficientComplexMap.pi fun v => bcUnit A (Δ₀.U v))).f n n rfl
            (a ⊗ₜ[R] x.2.1)) +
          (zeroGHom (SelData.bc A (selData R GS Gv loc T Δ₀)).G
            (selData A GS Gv loc N (bcConditions A f hfc hf Δ₀)).U).f n n rfl (a ⊗ₜ[R] x.1),
        (coefGHom A (CoefficientComplexMap.pi (localRed (Gv := Gv) (loc := loc) A f hfc hf))).f
          (n - 1) (n - 1) rfl (a ⊗ₜ[R] x.2.2)) := by
  change (selRedHom A f hfc hf Δ₀).at_ n (selBcEquiv A _ n (a ⊗ₜ[R] x)) = _
  rw [ZInQ.Contrib.OneProof.MsHeegnerStages.selBcEquiv_tmul]
  rfl

/-- The global reduction pointwise: `(f ∘ c)(g) = f (c g)`. PROVED (`rfl`). -/
theorem cfun_globalRed (j : ℕ) (c : (contCochains R GS T).X j) (g : Fin j → GS) :
    ZInQ.Manuscript.RC.CoefModules.cfun
      (show (contCochains A GS N).X j from (globalRed A f hfc hf).f (Int.ofNat j) c) g =
      f (ZInQ.Manuscript.RC.CoefModules.cfun c g) :=
  rfl

end Generic

section TwoAdic

variable (A : Type) [CommRing A] [Algebra ℤ_[2] A]
  {GS : Type} [Group GS] [TopologicalSpace GS] [IsTopologicalGroup GS]
  {ι : Type} {Gv : ι → Type} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] {loc : ∀ v, Gv v →ₜ* GS}
  {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction GS T]
  [SMulCommClass GS ℤ_[2] T]
  [TopologicalSpace T] [ContinuousAdd T] [ContinuousConstSMul ℤ_[2] T] [ContinuousSMul GS T]
  {N : Type} [AddCommGroup N] [Module A N] [DistribMulAction GS N] [SMulCommClass GS A N]
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousAdd N] [ContinuousConstSMul A N]
  [ContinuousSMul GS N]
  (f : T →ₛₗ[algebraMap ℤ_[2] A] N) (hfc : Continuous f)
  (hf : ∀ (g : GS) (t : T), f (g • t) = g • f t)

/-- **The global reduction is bijective in every degree**, for a two-adic limit presentation
`p` of `T` with `f t = e (1 ⊗ p_i t)` and `2^i = 0` in `A`. PROVED. -/
theorem coefGHom_globalRed_bijective [CompactSpace GS]
    {L : ℕ → Type} [∀ k, AddCommGroup (L k)] [∀ k, DistribMulAction GS (L k)]
    [∀ k, TopologicalSpace (L k)] [∀ k, DiscreteTopology (L k)] [∀ k, ContinuousSMul GS (L k)]
    {p : ∀ k, T →+ L k} (hp : ZInQ.Contrib.RC53Assist.Finiteness.IsTwoAdicLimit p) (i : ℕ)
    (e : A ⊗[ℤ] L i ≃ₗ[A] N) (he : ∀ t, f t = e ((1 : A) ⊗ₜ[ℤ] p i t))
    (hA : algebraMap ℤ_[2] A ((2 : ℤ_[2]) ^ i) = 0) (n : ℤ) :
    Function.Bijective ((coefGHom A (globalRed A f hfc hf)).f n n rfl) :=
  coefGHom_continuous_bijective hp i f hfc hf e he hA n

omit [IsTopologicalGroup GS] in
/-- **The local reduction at `v` is bijective in every degree**, for a two-adic limit
presentation `p` of `T` restricted to `G_v`, with `f t = e (1 ⊗ p_i t)` and `2^i = 0` in `A`.
PROVED. -/
theorem coefGHom_localRed_bijective (v : ι) [CompactSpace (Gv v)]
    {L : ℕ → Type} [∀ k, AddCommGroup (L k)] [∀ k, DistribMulAction (Gv v) (L k)]
    [∀ k, TopologicalSpace (L k)] [∀ k, DiscreteTopology (L k)]
    [∀ k, ContinuousSMul (Gv v) (L k)]
    {p : ∀ k, ResMod (loc v) T →+ L k}
    (hp : ZInQ.Contrib.RC53Assist.Finiteness.IsTwoAdicLimit p) (i : ℕ)
    (e : A ⊗[ℤ] L i ≃ₗ[A] ResMod (loc v) N)
    (he : ∀ t, f t = e ((1 : A) ⊗ₜ[ℤ] p i t))
    (hA : algebraMap ℤ_[2] A ((2 : ℤ_[2]) ^ i) = 0) (n : ℤ) :
    Function.Bijective ((coefGHom A (localRed (Gv := Gv) (loc := loc) A f hfc hf v)).f n n rfl) := by
  let fv : ResMod (loc v) T →ₛₗ[algebraMap ℤ_[2] A] ResMod (loc v) N := f
  have hfcv : Continuous fv := hfc
  have hfv : ∀ (g : Gv v) (t : ResMod (loc v) T), fv (g • t) = g • fv t :=
    fun g t => hf (loc v g) t
  have hev : ∀ t, fv t = e ((1 : A) ⊗ₜ[ℤ] p i t) := he
  exact coefGHom_continuous_bijective (G := Gv v) hp i fv hfcv hfv e hev hA n

end TwoAdic

end ZInQ.Contrib.OneProof.Ms3StageInverseD1
