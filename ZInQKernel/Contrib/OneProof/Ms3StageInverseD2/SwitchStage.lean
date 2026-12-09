import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate17Chain
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate16Frob

/-!
# si · D2: the moving-prime switch at `w`, `w̄` (generic form)

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5340–5353) and the support comparisons
(tex 3470–3498): at a stage, relaxing the condition at the two places `w`, `w̄` above the moving
prime from unramified to full changes the Selmer complex by the two rank-two singular disks.

This file states the switch generically, for any support `S ⊆ S'`, coefficient ring `k`, finite
free coefficient module `M₀` of `2`-power exponent over `G_{K,S}` and old conditions `Δ` at the
places of `S`, with the moving pair `w`, `w̄ ∉ S` as the single index of main's presentation
objects (`ι = Unit`, `(·, false) ↦ w`, `(·, true) ↦ w̄`):

* `movPlace`, `movX` (main's `urRep`, through `urChainRep`), `movEU` (main's
  `exists_genuineSplitsS`, with `movEU_i`), `movCx T` (main's `suppCxS`), `movSw` (main's
  `suppSwitchS` at `T = ∅`);
* **`movingSwitch_retract`**: the quotient of `movSw` retracts (`GRetract`) onto
  `twoSingCx Fr q z zi`, from main's `exists_suppSwitchRetractS_milne`; the inputs are
  `MilneADT_I_2_8`, `IwasawaGenerators` and `GenuineCochainsInjective` (binders, counted at the
  headline; `TameCochainQuasiIso` is not reached);
* the conditions of `movCx ∅` and `movCx {()}` are main's `presCondS` (unramified, resp. full,
  at `w`, `w̄`; `Δ` at the places of `S`); their comparison with D1's form is in
  `BridgeMid`, `BridgeDp` and `BridgeFull`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseD2

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules (urRep urId urId_compat newPlace InflMod)
open ZInQ.Manuscript.RC.Limits (SplitInclusion MilneADT_I_2_8 GRetract)
open ZInQ.Manuscript.RC.Local (twoSingCx IwasawaGenerators)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frob eUr resUr)
open ZInQ.Contrib.CloudB3RC53.RankCounts (GUr)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

section Generic

variable (K : Type) [Field K] [NumberField K] {S S' : Set (HeightOneSpectrum (𝓞 K))}

/-- **The moving pair as the single index of the presentation**: `(·, false) ↦ w`,
`(·, true) ↦ w̄`. Kind: definition. -/
def movPlace (w wb : Places K S') : Unit × Bool → Places K S' := fun j => cond j.2 wb w

variable {K}

omit [NumberField K] in
/-- The moving pair lies outside the old support. Kind: PROVED. -/
theorem movPlace_not_mem {w wb : Places K S'} (hw : w.1 ∉ S) (hwb : wb.1 ∉ S) :
    ∀ j, (movPlace K w wb j).1 ∉ S
  | (_, false) => hw
  | (_, true) => hwb

variable (hS : S ⊆ S') (k : Type) [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  (M₀ : Type) [AddCommGroup M₀] [Module k M₀] [DistribMulAction (GKS K S) M₀]
  [SMulCommClass (GKS K S) k M₀] [TopologicalSpace M₀] [DiscreteTopology M₀]
  (w wb : Places K S') (hw : w.1 ∉ S) (hwb : wb.1 ∉ S)

/-- **The unramified modules at the moving pair**: `M₀` as a representation of
`Gal(K_w^{ur}/K_w)` (main's `urRep`, through `urChainRep`). Kind: definition. -/
abbrev movX : (j : Unit × Bool) → TopRep.{0} k (GUr K (movPlace K w wb j).1) :=
  urChainRep (k := k) (movPlace K w wb) (movPlace_not_mem hw hwb) M₀

variable [ContinuousSMul (GKS K S) M₀] [Finite M₀]

/-- The unramified modules are discrete (main's `urChainRep_continuousSMul`). Kind: PROVED. -/
theorem movX_continuousSMul (j : Unit × Bool) :
    ContinuousSMul (GUr K (movPlace K w wb j).1) (movX k M₀ w wb hw hwb j).V :=
  urChainRep_continuousSMul (k := k) (movPlace K w wb) (movPlace_not_mem hw hwb) M₀ j

variable [Module.Injective k k] [Module.Free k M₀]

omit [ContinuousSMul (GKS K S) M₀] [Finite M₀] [Module.Injective k k] in
/-- The unramified modules are free (they are `M₀`). Kind: PROVED. -/
theorem movX_free (j : Unit × Bool) : Module.Free k (movX k M₀ w wb hw hwb j).V :=
  inferInstanceAs (Module.Free k M₀)

attribute [local instance] movX_continuousSMul movX_free

/-- **The splits of the genuine inflations at the moving pair exist** (main's
`exists_genuineSplitsS` with `f = urId`). Kind: PROVED. -/
theorem movEU_exists :
    ∃ EU : ∀ j, SplitInclusion
        (genuineUq K S' k (movPlace K w wb j) (movX k M₀ w wb hw hwb j))
        (genuineLq K S' k (InflMod hS M₀) (movPlace K w wb j)),
      ∀ j, (EU j).i = @genuineιq K _ _ S' k _ _ (InflMod hS M₀) _ _ _ _ _ _ _
        (movPlace K w wb j) (movX k M₀ w wb hw hwb j) (movX_continuousSMul k M₀ w wb hw hwb j)
        _ _ (urId hS k M₀ (newPlace (movPlace K w wb j) (movPlace_not_mem hw hwb j)))
        (urId_compat hS k M₀ (movPlace K w wb j) (movPlace_not_mem hw hwb j)) := by
  exact exists_genuineSplitsS K S' k (InflMod hS M₀) (movPlace K w wb) (movX k M₀ w wb hw hwb)
    (fun j => urId hS k M₀ (newPlace (movPlace K w wb j) (movPlace_not_mem hw hwb j)))
    (fun j => urId_compat hS k M₀ (movPlace K w wb j) (movPlace_not_mem hw hwb j))
    (fun j => (urId_bijective k M₀ hS _).1)

/-- **The splits of the genuine inflations at the moving pair** (chosen). Kind: definition. -/
def movEU (j : Unit × Bool) :
    SplitInclusion (genuineUq K S' k (movPlace K w wb j) (movX k M₀ w wb hw hwb j))
      (genuineLq K S' k (InflMod hS M₀) (movPlace K w wb j)) :=
  Classical.choose (movEU_exists hS k M₀ w wb hw hwb) j

/-- **The inclusions of the splits are the genuine inflations**, in the form consumed by
`exists_suppSwitchRetractS_milne` (`ofCCHom (urToLocal_galois …)`). Kind: PROVED. -/
theorem movEU_i (j : Unit × Bool) :
    (movEU hS k M₀ w wb hw hwb j).i = @ofCCHom k _ _ _
      (urToLocal_galois K S' (movPlace K w wb j) (movX k M₀ w wb hw hwb j)
        (urId hS k M₀ (newPlace (movPlace K w wb j) (movPlace_not_mem hw hwb j)))
        (urId_compat hS k M₀ (movPlace K w wb j) (movPlace_not_mem hw hwb j))) :=
  Classical.choose_spec (movEU_exists hS k M₀ w wb hw hwb) j

variable (Δ : LocalConditions k (GKS K S') (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S' v.1) (InflMod hS M₀))

/-- **The Selmer complexes of the moving pair**: main's `suppCxS` with the moving pair as the
single index; `T = ∅`: unramified at `w`, `w̄`; `T = {()}`: full at `w`, `w̄`.
Kind: definition. -/
abbrev movCx (T : Finset Unit) : GCx k :=
  suppCxS K S S' k (InflMod hS M₀) Δ (movPlace K w wb) (movX k M₀ w wb hw hwb)
    (movEU hS k M₀ w wb hw hwb) T

variable [DecidableEq (Places K S)]

/-- **The moving-prime switch** `C_∅ ⊂ C_{{()}}` (main's `suppSwitchS`): unramified to full at
`w`, `w̄`. Kind: definition. -/
abbrev movSw : SplitInclusion (movCx hS k M₀ w wb hw hwb Δ ∅) (movCx hS k M₀ w wb hw hwb Δ {()}) :=
  suppSwitchS K S S' k (InflMod hS M₀) Δ (movPlace K w wb) (movX k M₀ w wb hw hwb)
    (movEU hS k M₀ w wb hw hwb) ∅ ()

/-- **The moving-prime switch retracts onto the two singular disks** (tex 5340–5353,
4176–4184, 3470–3498): for `q` odd, the residue cardinality at `w` and `w̄`, and bases `b₁` of
`M₀` at `w` and `b₂` at `w̄` in which the Frobenius is `z • Fr`, resp. `zi • Fr`, the quotient of
`movSw` is a `GRetract` of `twoSingCx Fr q z zi`. PROVED from main's
`exists_suppSwitchRetractS_milne`, with the inputs `MilneADT_I_2_8`, `IwasawaGenerators` and
`GenuineCochainsInjective` (all three counted headline inputs; `TameCochainQuasiIso` is not used). -/
theorem movingSwitch_retract [IsNoetherianRing k] (h28 : MilneADT_I_2_8)
    (hI : IwasawaGenerators) (hInj : ZInQ.Manuscript.RC.Local.GenuineCochainsInjective)
    (hexp : ∃ n : ℕ, ∀ m : M₀, (2 ^ n) • m = 0) (q : ℕ) (hq : Odd q)
    (hqw : q = Nat.card (𝓞 K ⧸ w.1.asIdeal)) (hqwb : q = Nat.card (𝓞 K ⧸ wb.1.asIdeal))
    (Fr : Matrix (Fin 2) (Fin 2) k) (z zi : k)
    (b₁ : M₀ ≃ₗ[k] (Fin 2 → k))
    (hb₁ : ∀ v : M₀, b₁ (urFrobElt K (newPlace w hw) • v) = Matrix.toLin' (z • Fr) (b₁ v))
    (b₂ : M₀ ≃ₗ[k] (Fin 2 → k))
    (hb₂ : ∀ v : M₀, b₂ (urFrobElt K (newPlace wb hwb) • v) = Matrix.toLin' (zi • Fr) (b₂ v)) :
    Nonempty (GRetract (movSw hS k M₀ w wb hw hwb Δ).quotientCx (twoSingCx Fr q z zi)) := by
  have hexp' : ∃ n : ℕ, ∀ m : InflMod hS M₀, (2 ^ n) • m = 0 := hexp
  have : Module.Free k (InflMod hS M₀) := inferInstanceAs (Module.Free k M₀)
  have : Finite (InflMod hS M₀) := inferInstanceAs (Finite M₀)
  exact exists_suppSwitchRetractS_milne K S S' k (InflMod hS M₀) Δ (movPlace K w wb)
    (movX k M₀ w wb hw hwb) (movEU hS k M₀ w wb hw hwb) h28 hI
    hInj hexp' ∅ () (Finset.notMem_empty _)
    q hq Fr z zi
    (fun j => urId hS k M₀ (newPlace (movPlace K w wb j) (movPlace_not_mem hw hwb j)))
    (fun j => urId_compat hS k M₀ (movPlace K w wb j) (movPlace_not_mem hw hwb j))
    (fun j => urId_bijective k M₀ hS _)
    (fun c => by cases c <;> assumption)
    (movEU_i hS k M₀ w wb hw hwb) b₁ hb₁ b₂ hb₂

end Generic

end ZInQ.Contrib.OneProof.Ms3StageInverseD2
