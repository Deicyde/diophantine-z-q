import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPAsm
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.BridgeFull
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.MovingFrob
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.FiniteSetting
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.Baer
import ZInQKernel.Contrib.TauCeti.Algebra.Module.ZMod.Injective

/-!
# Rank 10, b′ at `P₀`: the two support changes and the moving-pair switch

Manuscript `diophantine_zq.tex`, tex 3470–3498 and (5.7c). At a staged presentation `P` of the
address `0`, with the Kummer support `Pk = placesTwoN`, the model side of `b′_P₀` is reached by
two of D1's support changes and then the moving-pair switch:

* step 1, `Pk ⊆ Pk ∪ range P.pl`: Kummer at `Pk`, D1's unramified `dpCond` at the chain places;
* step 2, `Pk ∪ range P.pl ⊆ P.S (n+1)`: the new places are exactly the moving pair of the stage
  (a2's `HswChain`), with `dpCond` there;
* **`dpSwSr`**: D2's switch at the moving pair, unramified to full, whose target is **`MdMid`**;
* **`dpSwSr_retract`**: its quotient retracts onto `twoSingCx Fr q z zi` (main's
  `exists_suppSwitchRetractS_milne` through D2's `movingSwitch_retract`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0

open NumberField IsDedekindDomain ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom SelData selCx)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerCondsMod)
open ZInQ.Contrib.OneProof.Ms3StageInverseD2 (movDp oldΔ dpCond movPlace movX movEU movCx movSw)
open scoped PowerSeries.WithPiTopology

/-- **The stage fibre ring is discrete**: `twoAdicStage s` is an open ideal of `ℤ₂`. PROVED. -/
theorem discreteTopology_Rz (s : ℕ) : DiscreteTopology (Rz s) :=
  Submodule.Quotient.discreteTopology_of_isOpen _
    (ZInQ.Manuscript.RC.BaseZeroLimit.twoAdicStage_isOpen s)

attribute [local instance] discreteTopology_Rz

/-- `ℤ₂ → ℤ/2^s` is surjective (it factors the surjection `ℤ → ℤ/2^s`). PROVED. -/
theorem toZModPow_surj (s : ℕ) : Function.Surjective (PadicInt.toZModPow (p := 2) s) := by
  intro y
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective (n := 2 ^ s) y
  exact ⟨(k : ℤ_[2]), map_intCast _ k⟩

/-- **The stage fibre ring is `ℤ/2^s`** (`twoAdicStage s = ker (toZModPow s)`). Definition. -/
def rzEquiv (s : ℕ) : Rz s ≃+* ZMod (2 ^ s) :=
  (Ideal.quotEquivOfEq (ZInQ.Contrib.OneProof.Ms3StageInverse.twoAdicStage_eq_ker s)).trans
    (RingHom.quotientKerEquivOfSurjective (toZModPow_surj s))

/-- **The stage fibre ring is finite.** PROVED. -/
theorem finite_Rz (s : ℕ) : Finite (Rz s) :=
  Finite.of_equiv _ (rzEquiv s).symm.toEquiv

attribute [local instance] finite_Rz

/-- **The stage fibre ring is self-injective** (`ℤ/2^s` is, through `rzEquiv`). PROVED. -/
theorem baer_Rz (s : ℕ) : Module.Baer (Rz s) (Rz s) :=
  ZInQ.Contrib.OneProof.Ms7Mx.SPW.baer_of_ringEquiv (rzEquiv s).symm (Module.Baer.zmod_self _)

/-- The stage fibre ring is injective over itself. PROVED. -/
theorem injective_Rz (s : ℕ) : Module.Injective (Rz s) (Rz s) :=
  Module.Baer.injective (baer_Rz s)

attribute [local instance] injective_Rz

/-- **The level-`2^s` coefficient module is free over the stage fibre ring**: it is literally
D2's `movM C S s (Rz s)`, so this is the no-chain line's own `movM_free` at `φ = fib0 s`
(`MovingFrob.lean`, as used in `NoChainBZ.exists_stageP`), under the counted full-two-torsion
instance. No new input, and no held name enters this statement. PROVED.

Finiteness of the same module is NOT restated here: D1's `SupportStage.finite_levMod` already
proves it, and is the term to use. -/
theorem free_levMod {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    (C : ZInQ.Manuscript.RC.Wiring.TateCoef (Ecurve ℓ))
    {S : Set (HeightOneSpectrum (𝓞 C.K))}
    [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K)]
    (s : ℕ) :
    Module.Free (Rz s)
      (ZInQ.Contrib.OneProof.Ms3StageInverseD1.LevMod C.K S ((Ecurve ℓ).baseChange C.K) s) :=
  ZInQ.Contrib.OneProof.Ms3StageInverseD2.movM_free C s
    (ZInQ.Contrib.OneProof.MsHeegnerStages.fib0 s)

/-! ### The two support changes and the moving pair

The curve enters these declarations only as a section-level datum `W`, instantiated at
`(Ecurve ℓ).baseChange C.K` by the caller. -/

section Supports

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} [W.IsElliptic]
  {Pk Sp : Set (HeightOneSpectrum (𝓞 K))} (hPkSp : Pk ⊆ Sp) (s : ℕ)

/-- The level-`2^s` coefficients at the Kummer support, as a `G_{K,Pk}`-module. Abbreviation. -/
abbrev LevW : Type := ZInQ.Manuscript.RC.LambdaCoef.Lev K Pk W s

end Supports

/-! ### Instances at the chain places

The pl group is fixed to be the one `midΔg` and `famX` use, `GUr K v` for the underlying
height-one prime `v`, so that no cross-presentation `GUr` defeq is ever forced. -/

section PlInstances

variable {K : Type} [Field K] [NumberField K]
  {Pk : Set (HeightOneSpectrum (𝓞 K))} {k : Type} [CommRing k] [TopologicalSpace k]
  [DiscreteTopology k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K Pk) M] [SMulCommClass (GKS K Pk) k M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul (GKS K Pk) M]
  {Sp : Set (HeightOneSpectrum (𝓞 K))} (q : NewPlaces K Pk Sp)

/-- The unramified restriction of the coefficients at a new place, as a representation of the
unramified quotient at that place. Abbreviation. -/
abbrev ResUr : Type := ResMod (urFactor K q) M

omit [TopologicalSpace k] [DiscreteTopology k] [DistribMulAction (GKS K Pk) M]
  [SMulCommClass (GKS K Pk) k M] [ContinuousSMul (GKS K Pk) M] in
/-- The scalars act continuously on the unramified restriction (the module is discrete).
PROVED. -/
theorem continuousConstSMul_resUr : ContinuousConstSMul k (ResUr (M := M) q) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

omit [DiscreteTopology M] in
/-- The unramified quotient acts continuously on the unramified restriction. PROVED. -/
theorem continuousSMul_resUr :
    ContinuousSMul (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q.1) (ResUr (M := M) q) :=
  instContinuousSMulResMod _ _

end PlInstances

/-! ### The two support changes and `MdMid` -/

section MdMid

variable {K : Type} [Field K] [NumberField K]
  {Pk : Set (HeightOneSpectrum (𝓞 K))} {k : Type} [CommRing k] [TopologicalSpace k]
  [DiscreteTopology k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K Pk) M] [SMulCommClass (GKS K Pk) k M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul (GKS K Pk) M] [Finite M]
  {Sm : Set (HeightOneSpectrum (𝓞 K))} (hPkSm : Pk ⊆ Sm)
  (Δ : LocalConditions k (GKS K Pk) (fun v : Places K Pk => Gloc K v.1)
    (fun v => locMap K Pk v.1) M)

/-- **Step 1**: D1's support change `Pk ⊆ Pk ∪ range pl`, i.e. the Kummer conditions at `Pk` and
D1's unramified `dpCond` at the chain places. Abbreviation. -/
abbrev MdPl : ZInQ.Contrib.CloudB3RC53.PairedFunctional.SelData k :=
  movDp K hPkSm k M Δ

open scoped Classical in
/-- **The condition of step 1 at one place of the middle support**: inside `Pk` the inflated old
condition, outside it D1's unramified `dpCond`. Kept as a `CondAt` so that the branches are
reached by `dite` rewriting rather than by a cast (b′'s `famCond0` pattern). Definition. -/
def mdPlCond (v : Places K Sm) :
    ZInQ.Manuscript.RC.CoefModules.CondAt K Sm k (InflMod hPkSm M) v :=
  if h : v.1 ∈ Pk then
    ⟨(oldΔ K hPkSm k M Δ).U ⟨v.1, h⟩, (oldΔ K hPkSm k M Δ).i ⟨v.1, h⟩⟩
  else
    ⟨natCx (contCochains k (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K v.1)
        (ResUr (M := M) ⟨v.1, v.2, h⟩)),
      natHom (dpCond K hPkSm k M ⟨v.1, v.2, h⟩)⟩

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] in
/-- At a place outside `Pk` the step-1 condition is D1's unramified one. PROVED. -/
theorem mdPlCond_pl (v : Places K Sm) (h : v.1 ∉ Pk) :
    mdPlCond hPkSm Δ v =
      ⟨natCx (contCochains k (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K v.1)
          (ResUr (M := M) ⟨v.1, v.2, h⟩)),
        natHom (dpCond K hPkSm k M ⟨v.1, v.2, h⟩)⟩ :=
  dite_eq_right h

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] in
/-- At a place of `Pk` the step-1 condition is the inflated old one. PROVED. -/
theorem mdPlCond_old (v : Places K Sm) (h : v.1 ∈ Pk) :
    mdPlCond hPkSm Δ v =
      ⟨(oldΔ K hPkSm k M Δ).U ⟨v.1, h⟩, (oldΔ K hPkSm k M Δ).i ⟨v.1, h⟩⟩ :=
  dite_eq_left h

/-- **The conditions of step 1, indexed by the places of the middle support.** This is the index
shape step 2's support change consumes. Definition. -/
def MdPlΔ : LocalConditions k (GKS K Sm) (fun v : Places K Sm => Gloc K v.1)
    (fun v => locMap K Sm v.1) (InflMod hPkSm M) where
  U v := (mdPlCond hPkSm Δ v).U
  i v := (mdPlCond hPkSm Δ v).i

omit [AddCommGroup M] [DistribMulAction (GKS K Pk) M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (GKS K Pk) M] in
/-- The step-1 coefficients are finite (they are `M` with a restricted action). PROVED. -/
theorem finite_inflMod : Finite (InflMod hPkSm M) :=
  inferInstanceAs (Finite M)

omit [TopologicalSpace k] [DiscreteTopology k] [DistribMulAction (GKS K Pk) M]
  [SMulCommClass (GKS K Pk) k M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul (GKS K Pk) M] [Finite M] in
/-- The step-1 coefficients are free (they are `M` with a restricted action). PROVED. -/
theorem free_inflMod [Module.Free k M] : Module.Free k (InflMod hPkSm M) :=
  inferInstanceAs (Module.Free k M)

end MdMid

/-! ### The withdrawn pl-first instantiation

The pl-first two-step (`Pk ⊆ Pk ∪ range pl ⊆ P.S`) was withdrawn
in favour of the Sr-first order (step A = the no-chain chain at `N′`, then step B below). Its
`MdPl` / `MdSrUr` / `MdMid` / `dpSwSr` are gone; `MdPlΔ` and the instances above survive because
step B uses the same `CondAt` pattern at the other support pair. -/

section Step2

variable {K : Type} [Field K] [NumberField K]
  {Pk Sm : Set (HeightOneSpectrum (𝓞 K))} (hPkSm : Pk ⊆ Sm)
  {k : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K Pk) M] [SMulCommClass (GKS K Pk) k M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul (GKS K Pk) M] [Finite M]

/-- The step-1 coefficients, over `G_{K,Sm}`. Abbreviation. -/
abbrev MdPlMod : Type := InflMod hPkSm M

attribute [local instance] finite_inflMod free_inflMod

end Step2

/-! ### Step B: the support change `S₀ ⊆ P.S (n+1)` on the switched model, and `MdMid`

After step A (`Pk ⊆ S₀`) and D2's switch `dpSw`, the model carries the Kummer conditions at the
places of `Pk` and the FULL condition at the moving pair, i.e. at the places of `S₀` outside
`Pk`. Re-indexed by `Places K S₀` (`mdSwCond`), those are the old data of D1's support change
`S₀ ⊆ P.S (n+1)`, whose new places are the chain places with D1's unramified `dpCond`.
**`MdMid` is that support change's target.** -/

section StepB

variable {K : Type} [Field K] [NumberField K]
  {Pk S₀ Sp : Set (HeightOneSpectrum (𝓞 K))} (hPkS₀ : Pk ⊆ S₀) (hS₀Sp : S₀ ⊆ Sp)
  {k : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K Pk) M] [SMulCommClass (GKS K Pk) k M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul (GKS K Pk) M] [Finite M] [Module.Injective k k]
  (Δ : LocalConditions k (GKS K Pk) (fun v : Places K Pk => Gloc K v.1)
    (fun v => locMap K Pk v.1) M)

open scoped Classical in
/-- **The condition of the switched model at one place of `S₀`**: inside `Pk` the inflated old
(Kummer) condition, outside it the FULL condition, which is what D2's switch `dpSw` leaves at
the moving pair. Kept as a `CondAt` so the branches are reached by `dite` rewriting rather than
by a cast. Definition. -/
def mdSwCond (v : Places K S₀) :
    ZInQ.Manuscript.RC.CoefModules.CondAt K S₀ k (InflMod hPkS₀ M) v :=
  if h : v.1 ∈ Pk then
    ⟨(oldΔ K hPkS₀ k M Δ).U ⟨v.1, h⟩, (oldΔ K hPkS₀ k M Δ).i ⟨v.1, h⟩⟩
  else
    ZInQ.Manuscript.RC.CoefModules.fullAt K S₀ k (InflMod hPkS₀ M) v

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
/-- At a place of `S₀` outside `Pk` the switched condition is the full one. PROVED. -/
theorem mdSwCond_new (v : Places K S₀) (h : v.1 ∉ Pk) :
    mdSwCond hPkS₀ Δ v = ZInQ.Manuscript.RC.CoefModules.fullAt K S₀ k (InflMod hPkS₀ M) v :=
  dite_eq_right h

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
/-- At a place of `Pk` the switched condition is the inflated old one. PROVED. -/
theorem mdSwCond_old (v : Places K S₀) (h : v.1 ∈ Pk) :
    mdSwCond hPkS₀ Δ v =
      ⟨(oldΔ K hPkS₀ k M Δ).U ⟨v.1, h⟩, (oldΔ K hPkS₀ k M Δ).i ⟨v.1, h⟩⟩ :=
  dite_eq_left h

/-- **The switched model's conditions over `G_{K,S₀}`, indexed by `Places K S₀`**: the old data
of step B. Definition. -/
def MdSwΔ : LocalConditions k (GKS K S₀) (fun v : Places K S₀ => Gloc K v.1)
    (fun v => locMap K S₀ v.1) (InflMod hPkS₀ M) where
  U v := (mdSwCond hPkS₀ Δ v).U
  i v := (mdSwCond hPkS₀ Δ v).i

/-- **Step B**: D1's support change `S₀ ⊆ P.S (n+1)` on the switched model, with the unramified
factorization `urFactor` at the chain places. Abbreviation. -/
abbrev supportDataB : ZInQ.Contrib.CloudB3RC53.SelmerDuality.SupportChangeData k :=
  ZInQ.Manuscript.RC.SelmerComplex.galoisSupportData K hS₀Sp k (InflMod hPkS₀ M)
    (ZInQ.Manuscript.RC.SelmerComplex.urFactor K)
    (ZInQ.Manuscript.RC.SelmerComplex.urFactor_spec K) (MdSwΔ hPkS₀ Δ)

/-- **`MdMid`**: the target of step B — Kummer at `Pk`, full at the moving pair, and D1's
unramified `C(G_q/I_q, M)` at the chain places. Abbreviation. -/
abbrev MdMid : ZInQ.Contrib.CloudB3RC53.PairedFunctional.SelData k :=
  (supportDataB hPkS₀ hS₀Sp Δ).Dp

/-- **Step B as a chain map** `selCx (switched model) ⟶ selCx MdMid`. Abbreviation. -/
abbrev supportMapB : ZInQ.Contrib.CloudB3RC53.PairedFunctional.GHom
    (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx (supportDataB hPkS₀ hS₀Sp Δ).D)
    (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx (MdMid hPkS₀ hS₀Sp Δ)) :=
  ZInQ.Contrib.CloudB3RC53.SelmerDuality.supportMap (supportDataB hPkS₀ hS₀Sp Δ)

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
/-- **Step B on the global component is inflation along `S₀ ⊆ Sp`**: the global cochain of the
image, read at `g`, is the source cochain read at the inflation of `g`. Stated with the right
side at the base module `M` (no comparison of two inflation towers). PROVED (definitional). -/
theorem supportMapB_fst_cfun
    (y : (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx (supportDataB hPkS₀ hS₀Sp Δ).D).X 1)
    (g : GKS K Sp) :
    @Eq (InflMod hS₀Sp (InflMod hPkS₀ M))
      (cfun (k := k) (n := 1) ((supportMapB hPkS₀ hS₀Sp Δ).f 1 1 rfl y).1 (fun _ => g))
      (@id M (show InflMod hPkS₀ M from
        cfun (k := k) (n := 1) y.1 (fun _ => inflMap K hS₀Sp g))) :=
  rfl

/-! #### The junction with D2's switch

`dpSw`'s target `movDpFull` indexes its conditions by `Places K Pk ⊕ NewPlaces K Pk S₀`, while
step B's source indexes them by `Places K S₀`. The two are NOT definitionally equal (checked:
`rfl` fails), so the chain needs the reindexing below between them. The underlying bijection is
`Places K Pk ⊕ NewPlaces K Pk S₀ ≃ Places K S₀`. -/

open scoped Classical in
/-- **The places of `S₀` as the old places of `Pk` together with the new ones.** Definition. -/
def s₀Split : Places K Pk ⊕ NewPlaces K Pk S₀ ≃ Places K S₀ where
  toFun := Sum.elim (fun v => ⟨v.1, hPkS₀ v.2⟩) (fun q => ⟨q.1, q.2.1⟩)
  invFun v := if h : v.1 ∈ Pk then .inl ⟨v.1, h⟩ else .inr ⟨v.1, v.2, h⟩
  left_inv := by
    rintro (v | q)
    · show (if h : (v.1 : HeightOneSpectrum (𝓞 K)) ∈ Pk then
        (Sum.inl ⟨v.1, h⟩ : Places K Pk ⊕ NewPlaces K Pk S₀)
        else .inr ⟨v.1, hPkS₀ v.2, h⟩) = .inl v
      rw [dite_eq_left v.2]
    · have h : ¬ (q.1 : HeightOneSpectrum (𝓞 K)) ∈ Pk := q.2.2
      show (if h' : (q.1 : HeightOneSpectrum (𝓞 K)) ∈ Pk then
        (Sum.inl ⟨q.1, h'⟩ : Places K Pk ⊕ NewPlaces K Pk S₀)
        else .inr ⟨q.1, q.2.1, h'⟩) = .inr q
      rw [dite_eq_right h]
  right_inv v := by
    by_cases h : (v.1 : HeightOneSpectrum (𝓞 K)) ∈ Pk
    · show Sum.elim (fun v : Places K Pk => (⟨v.1, hPkS₀ v.2⟩ : Places K S₀))
        (fun q : NewPlaces K Pk S₀ => (⟨q.1, q.2.1⟩ : Places K S₀))
        (if h' : (v.1 : HeightOneSpectrum (𝓞 K)) ∈ Pk then .inl ⟨v.1, h'⟩
          else .inr ⟨v.1, v.2, h'⟩) = v
      rw [dite_eq_left h]
      rfl
    · show Sum.elim (fun v : Places K Pk => (⟨v.1, hPkS₀ v.2⟩ : Places K S₀))
        (fun q : NewPlaces K Pk S₀ => (⟨q.1, q.2.1⟩ : Places K S₀))
        (if h' : (v.1 : HeightOneSpectrum (𝓞 K)) ∈ Pk then .inl ⟨v.1, h'⟩
          else .inr ⟨v.1, v.2, h'⟩) = v
      rw [dite_eq_right h]
      rfl

/-- The condition complexes of `movDpFull` at the old and new places of `Pk ⊆ S₀`, as one
family over the sum index: the old conditions at `Pk`, and the FULL condition
`C^•(G_q, M)` at the new places (D2's `movDpFull`, not the unramified `movDp`). Abbreviation. -/
abbrev mdFullU : Places K Pk ⊕ NewPlaces K Pk S₀ →
    ZInQ.Contrib.CloudB3RC53.PairedFunctional.GCx k := fun v =>
  Sum.elim (fun v₀ : Places K Pk => (oldΔ K hPkS₀ k M Δ).U v₀)
    (fun q : NewPlaces K Pk S₀ =>
      natCx (contCochains k (Gloc K q.1) (ResMod (locMap K S₀ q.1) (InflMod hPkS₀ M)))) v

end StepB

/-! #### Generic pieces for the junction: projections and condition transport -/

section JunctionGeneric

open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)

/-- The first projection of a product complex. Definition. -/
def prodFstG {k : Type} [CommRing k] (A B : GCx k) :
    GHom (ZInQ.Manuscript.RC.SelmerComplex.prodCx A B) A where
  f i j h := h ▸ LinearMap.fst k (A.X i) (B.X i)
  comm := by
    intro i i₁ j j₁ hij h₁ h₂ hj x
    subst hij
    subst hj
    subst h₁
    rfl

/-- The second projection of a product complex. Definition. -/
def prodSndG {k : Type} [CommRing k] (A B : GCx k) :
    GHom (ZInQ.Manuscript.RC.SelmerComplex.prodCx A B) B where
  f i j h := h ▸ LinearMap.snd k (A.X i) (B.X i)
  comm := by
    intro i i₁ j j₁ hij h₁ h₂ hj x
    subst hij
    subst hj
    subst h₁
    rfl

/-- Evaluation of a product-over-an-index complex at one index. Definition. -/
def piEvalG {k : Type} [CommRing k] {ι : Type} (A : ι → GCx k) (v : ι) :
    GHom (ZInQ.Manuscript.RC.SelmerComplex.piCx A) (A v) where
  f i j h := h ▸ LinearMap.proj (R := k) (φ := fun w => (A w).X i) v
  comm := by
    intro i i₁ j j₁ hij h₁ h₂ hj x
    subst hij
    subst hj
    subst h₁
    rfl

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K S) M] [SMulCommClass (GKS K S) k M] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul (GKS K S) M] {v : Places K S}

/-- **Transport of a condition complex along an equality of conditions.** All casts of the
junction are confined to this one definition and its two lemmas below. Definition. -/
def condTransport {c c' : ZInQ.Manuscript.RC.CoefModules.CondAt K S k M v} (e : c = c') :
    GHom c.U c'.U :=
  e ▸ ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom c.U

/-- The transport is compatible with the condition maps. PROVED. -/
theorem condTransport_i {c c' : ZInQ.Manuscript.RC.CoefModules.CondAt K S k M v} (e : c = c')
    (n : ℤ) (x : c.U.X n) :
    c'.i.f n n rfl ((condTransport e).f n n rfl x) = c.i.f n n rfl x := by
  cases e
  rfl

/-- The transport is bijective in each degree. PROVED. -/
theorem condTransport_bijective {c c' : ZInQ.Manuscript.RC.CoefModules.CondAt K S k M v}
    (e : c = c') (n : ℤ) : Function.Bijective ((condTransport e).f n n rfl) := by
  cases e
  exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

end JunctionGeneric

/-! #### The junction GHom `mdSwIso : selCx movDpFull ⟶ selCx (step B's source)` -/

section Junction

open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Contrib.OneProof.Ms3StageInverseD2 (movDpFull)
open ZInQ.Contrib.OneProof.Ms7Mx.Shared (ghomComp)

variable {K : Type} [Field K] [NumberField K]
  {Pk S₀ Sp : Set (HeightOneSpectrum (𝓞 K))} (hPkS₀ : Pk ⊆ S₀) (hS₀Sp : S₀ ⊆ Sp)
  {k : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K Pk) M] [SMulCommClass (GKS K Pk) k M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul (GKS K Pk) M] [Finite M] [Module.Injective k k]
  (Δ : LocalConditions k (GKS K Pk) (fun v : Places K Pk => Gloc K v.1)
    (fun v => locMap K Pk v.1) M)

open scoped Classical in
/-- **The condition part of the junction at one place of `S₀`**: at a place of `Pk` the old
condition, at a new place the full one, each transported into step B's `dite`-defined
condition. Definition. -/
def mdSwUAt (v : Places K S₀) :
    GHom (movDpFull K hPkS₀ k M Δ).U ((MdSwΔ hPkS₀ Δ).U v) :=
  if h : v.1 ∈ Pk then
    ghomComp (condTransport (mdSwCond_old hPkS₀ Δ v h).symm)
      (ghomComp (piEvalG _ (⟨v.1, h⟩ : Places K Pk)) (prodFstG _ _))
  else
    ghomComp (condTransport (mdSwCond_new hPkS₀ Δ v h).symm)
      (ghomComp (piEvalG _ (⟨v.1, v.2, h⟩ : NewPlaces K Pk S₀)) (prodSndG _ _))

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
theorem mdSwUAt_old (v : Places K S₀) (h : v.1 ∈ Pk) :
    mdSwUAt hPkS₀ Δ v =
      ghomComp (condTransport (mdSwCond_old hPkS₀ Δ v h).symm)
        (ghomComp (piEvalG _ (⟨v.1, h⟩ : Places K Pk)) (prodFstG _ _)) :=
  dite_eq_left h

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
theorem mdSwUAt_new (v : Places K S₀) (h : v.1 ∉ Pk) :
    mdSwUAt hPkS₀ Δ v =
      ghomComp (condTransport (mdSwCond_new hPkS₀ Δ v h).symm)
        (ghomComp (piEvalG _ (⟨v.1, v.2, h⟩ : NewPlaces K Pk S₀)) (prodSndG _ _)) :=
  dite_eq_right h

/-- **The condition part of the junction.** Definition. -/
def mdSwU : GHom (movDpFull K hPkS₀ k M Δ).U (supportDataB hPkS₀ hS₀Sp Δ).D.U :=
  ZInQ.Manuscript.RC.SelmerComplex.piLift (mdSwUAt hPkS₀ Δ)

open scoped Classical in
/-- **The local part of the junction at one place**: the same split, with no transport needed
(the local complex at a place depends only on its prime). Definition. -/
def mdSwLAt (v : Places K S₀) :
    GHom (movDpFull K hPkS₀ k M Δ).L (ZInQ.Manuscript.RC.CoefModules.locAt K S₀ k
      (InflMod hPkS₀ M) v) :=
  if h : v.1 ∈ Pk then ghomComp (piEvalG _ (⟨v.1, h⟩ : Places K Pk)) (prodFstG _ _)
  else ghomComp (piEvalG _ (⟨v.1, v.2, h⟩ : NewPlaces K Pk S₀)) (prodSndG _ _)

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
theorem mdSwLAt_old (v : Places K S₀) (h : v.1 ∈ Pk) :
    mdSwLAt hPkS₀ Δ v = ghomComp (piEvalG _ (⟨v.1, h⟩ : Places K Pk)) (prodFstG _ _) :=
  dite_eq_left h

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
theorem mdSwLAt_new (v : Places K S₀) (h : v.1 ∉ Pk) :
    mdSwLAt hPkS₀ Δ v =
      ghomComp (piEvalG _ (⟨v.1, v.2, h⟩ : NewPlaces K Pk S₀)) (prodSndG _ _) :=
  dite_eq_right h

/-- **The local part of the junction.** Definition. -/
def mdSwL : GHom (movDpFull K hPkS₀ k M Δ).L (supportDataB hPkS₀ hS₀Sp Δ).D.L :=
  ZInQ.Manuscript.RC.SelmerComplex.piLift (mdSwLAt hPkS₀ Δ)

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
/-- The junction commutes with the restrictions. PROVED. -/
theorem mdSw_hres (n : ℤ) (a : (movDpFull K hPkS₀ k M Δ).G.X n) :
    (mdSwL hPkS₀ hS₀Sp Δ).f n n rfl ((movDpFull K hPkS₀ k M Δ).res.f n n rfl a) =
      (supportDataB hPkS₀ hS₀Sp Δ).D.res.f n n rfl
        ((ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom _).f n n rfl a) := by
  funext v
  show (mdSwLAt hPkS₀ Δ v).f n n rfl ((movDpFull K hPkS₀ k M Δ).res.f n n rfl a) = _
  by_cases h : v.1 ∈ Pk
  · rw [mdSwLAt_old hPkS₀ Δ v h]
    rfl
  · rw [mdSwLAt_new hPkS₀ Δ v h]
    rfl

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
/-- The junction commutes with the condition maps: at a place of `Pk` both sides are the old
condition map, at a new place both are the identity of the full condition; the transport is
absorbed by `condTransport_i`. PROVED. -/
theorem mdSw_hι (n : ℤ) (u : (movDpFull K hPkS₀ k M Δ).U.X n) :
    (mdSwL hPkS₀ hS₀Sp Δ).f n n rfl ((movDpFull K hPkS₀ k M Δ).ι.f n n rfl u) =
      (supportDataB hPkS₀ hS₀Sp Δ).D.ι.f n n rfl ((mdSwU hPkS₀ hS₀Sp Δ).f n n rfl u) := by
  funext v
  show (mdSwLAt hPkS₀ Δ v).f n n rfl ((movDpFull K hPkS₀ k M Δ).ι.f n n rfl u) =
    (mdSwCond hPkS₀ Δ v).i.f n n rfl ((mdSwUAt hPkS₀ Δ v).f n n rfl u)
  by_cases h : v.1 ∈ Pk
  · rw [mdSwLAt_old hPkS₀ Δ v h, mdSwUAt_old hPkS₀ Δ v h]
    exact (condTransport_i (mdSwCond_old hPkS₀ Δ v h).symm n _).symm
  · rw [mdSwLAt_new hPkS₀ Δ v h, mdSwUAt_new hPkS₀ Δ v h]
    exact (condTransport_i (mdSwCond_new hPkS₀ Δ v h).symm n _).symm

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
/-- The local part of the junction is bijective in each degree. PROVED. -/
theorem mdSwL_bijective (n : ℤ) : Function.Bijective ((mdSwL hPkS₀ hS₀Sp Δ).f n n rfl) := by
  refine ⟨fun x y hxy => Prod.ext (funext fun v₀ => ?_) (funext fun q => ?_), fun z => ?_⟩
  · have e := congrFun hxy ⟨v₀.1, hPkS₀ v₀.2⟩
    change (mdSwLAt hPkS₀ Δ ⟨v₀.1, hPkS₀ v₀.2⟩).f n n rfl x =
      (mdSwLAt hPkS₀ Δ ⟨v₀.1, hPkS₀ v₀.2⟩).f n n rfl y at e
    rw [mdSwLAt_old hPkS₀ Δ _ v₀.2] at e
    exact e
  · have e := congrFun hxy ⟨q.1, q.2.1⟩
    change (mdSwLAt hPkS₀ Δ ⟨q.1, q.2.1⟩).f n n rfl x =
      (mdSwLAt hPkS₀ Δ ⟨q.1, q.2.1⟩).f n n rfl y at e
    rw [mdSwLAt_new hPkS₀ Δ _ q.2.2] at e
    exact e
  · refine ⟨(fun v₀ => z ⟨v₀.1, hPkS₀ v₀.2⟩, fun q => z ⟨q.1, q.2.1⟩), funext fun v => ?_⟩
    change (mdSwLAt hPkS₀ Δ v).f n n rfl _ = z v
    by_cases h : v.1 ∈ Pk
    · rw [mdSwLAt_old hPkS₀ Δ v h]
      rfl
    · rw [mdSwLAt_new hPkS₀ Δ v h]
      rfl

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
/-- The condition part of the junction is bijective in each degree. PROVED. -/
theorem mdSwU_bijective (n : ℤ) : Function.Bijective ((mdSwU hPkS₀ hS₀Sp Δ).f n n rfl) := by
  refine ⟨fun x y hxy => Prod.ext (funext fun v₀ => ?_) (funext fun q => ?_), fun z => ?_⟩
  · have e := congrFun hxy ⟨v₀.1, hPkS₀ v₀.2⟩
    change (mdSwUAt hPkS₀ Δ ⟨v₀.1, hPkS₀ v₀.2⟩).f n n rfl x =
      (mdSwUAt hPkS₀ Δ ⟨v₀.1, hPkS₀ v₀.2⟩).f n n rfl y at e
    rw [mdSwUAt_old hPkS₀ Δ _ v₀.2] at e
    exact (condTransport_bijective (mdSwCond_old hPkS₀ Δ ⟨v₀.1, hPkS₀ v₀.2⟩ v₀.2).symm n).1 e
  · have e := congrFun hxy ⟨q.1, q.2.1⟩
    change (mdSwUAt hPkS₀ Δ ⟨q.1, q.2.1⟩).f n n rfl x =
      (mdSwUAt hPkS₀ Δ ⟨q.1, q.2.1⟩).f n n rfl y at e
    rw [mdSwUAt_new hPkS₀ Δ _ q.2.2] at e
    exact (condTransport_bijective (mdSwCond_new hPkS₀ Δ ⟨q.1, q.2.1⟩ q.2.2).symm n).1 e
  · refine ⟨(fun v₀ => Function.surjInv
        (condTransport_bijective (mdSwCond_old hPkS₀ Δ ⟨v₀.1, hPkS₀ v₀.2⟩ v₀.2).symm n).2
        (z ⟨v₀.1, hPkS₀ v₀.2⟩),
      fun q => Function.surjInv
        (condTransport_bijective (mdSwCond_new hPkS₀ Δ ⟨q.1, q.2.1⟩ q.2.2).symm n).2
        (z ⟨q.1, q.2.1⟩)), funext fun v => ?_⟩
    change (mdSwUAt hPkS₀ Δ v).f n n rfl _ = z v
    by_cases h : v.1 ∈ Pk
    · rw [mdSwUAt_old hPkS₀ Δ v h]
      exact Function.surjInv_eq _ _
    · rw [mdSwUAt_new hPkS₀ Δ v h]
      exact Function.surjInv_eq _ _

/-- **The junction** `mdSwIso : selCx movDpFull ⟶ selCx (step B's source)` (main's
`StageSupport.selHom`): the identity on the global cochains, the reindexing on the conditions
and on the local complexes. Definition. -/
abbrev mdSwIso : GHom (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx (movDpFull K hPkS₀ k M Δ))
    (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx (supportDataB hPkS₀ hS₀Sp Δ).D) :=
  ZInQ.Manuscript.RC.Wiring.StageSupport.selHom
    (ZInQ.Contrib.CloudB3RC53.SelmerDuality.idGHom _) (mdSwU hPkS₀ hS₀Sp Δ) (mdSwL hPkS₀ hS₀Sp Δ)
    (mdSw_hres hPkS₀ hS₀Sp Δ) (mdSw_hι hPkS₀ hS₀Sp Δ)

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
/-- **The junction is an isomorphism of complexes** (main's `selHom_isIso`). PROVED. -/
theorem mdSwIso_isIso :
    CategoryTheory.IsIso (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC
      (mdSwIso hPkS₀ hS₀Sp Δ)) :=
  ZInQ.Manuscript.RC.Wiring.StageSupport.selHom_isIso _ _ _ _ _
    (ZInQ.Contrib.OneProof.Ms3StageInverseD2.idGHom_bijective _)
    (mdSwU_bijective hPkS₀ hS₀Sp Δ) (mdSwL_bijective hPkS₀ hS₀Sp Δ)

omit [TopologicalSpace k] [DiscreteTopology k] [Finite M] [Module.Injective k k] in
/-- **The junction is the identity on the global component** (so a global-component reading
passes through it unchanged). PROVED (definitional). -/
theorem mdSwIso_fst (n : ℤ)
    (y : (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx (movDpFull K hPkS₀ k M Δ)).X n) :
    ((mdSwIso hPkS₀ hS₀Sp Δ).f n n rfl y).1 = y.1 :=
  rfl

end Junction

/-! #### The moving-pair switch and its retract at the no-chain data (step A)

Step A is the no-chain chain at `N′`, so the switch is D2's `movSw` at `Pk ⊆ S₀` with the Kummer
old data, and its retract is D2's `movingSwitch_retract_frob` verbatim. This
wrapper supplies the stage-ring instances and the freeness, so a consumer applies it with the
arithmetic inputs only. -/

section SwitchRetract

open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms3StageInverseD2 (movSw movM movFr movingSwitch_retract_frob)

attribute [local instance] free_levMod

/-- **The step-A switch retracts onto the two singular disks with the Frobenius data of `E` at
`r`**: D2's `movingSwitch_retract_frob` at `k = Rz (n+1)`, `φ = fib0`, the Kummer old data at
`Pk`. PROVED. -/
theorem stepA_switch_retract {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    (C : ZInQ.Manuscript.RC.Wiring.TateCoef (Ecurve ℓ)) {Pk S₀ : Set (HeightOneSpectrum (𝓞 C.K))}
    [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K Pk ((Ecurve ℓ).baseChange C.K)]
    (hFull : ∀ m : ℕ, FullTorsion C.K Pk ((Ecurve ℓ).baseChange C.K) (2 ^ m)) (n : ℕ)
    (hS : Pk ⊆ S₀) (w wb : Places C.K S₀) (hw : w.1 ∉ Pk) (hwb : wb.1 ∉ Pk)
    [DecidableEq (Places C.K Pk)]
    (h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators)
    (Cc : ZInQ.Manuscript.RC.CoefModules.ActualConj C.K Pk) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hfix : ZInQ.Manuscript.RC.Wiring.FrobQFixes C r)
    (hpl : ZInQ.Manuscript.RC.Wiring.SplitPair Cc.κ r w.1 wb.1) :
    Nonempty (ZInQ.Manuscript.RC.Limits.GRetract
      (movSw hS (Rz (n + 1)) (movM C Pk (n + 1) (Rz (n + 1))) w wb hw hwb
        (oldΔ C.K hS (Rz (n + 1)) (movM C Pk (n + 1) (Rz (n + 1)))
          (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))).quotientCx
      (ZInQ.Manuscript.RC.Local.twoSingCx
        (movFr C (n + 1) (ZInQ.Contrib.OneProof.MsHeegnerStages.fib0 (n + 1)) r) r 1 1)) :=
  movingSwitch_retract_frob C (n + 1) (ZInQ.Contrib.OneProof.MsHeegnerStages.fib0 (n + 1)) hS
    w wb hw hwb _ h28 hI Cc hr hr2 hfix hpl

end SwitchRetract

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
