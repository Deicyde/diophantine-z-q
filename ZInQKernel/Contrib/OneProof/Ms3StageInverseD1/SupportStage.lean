import ZInQKernel.Contrib.OneProof.Ms3StageInverseD1.KummerRed
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.UnramifiedFactorization

/-!
# D1: the support change `G_{K,S} → G_{K,S′}` at stage `s` (Nekovář 7.8.8(ii))

Manuscript `diophantine_zq.tex`, the moving prime after `t = 0` (tex 3483–3496: adding the
places above `r_s` with the unramified condition does not change the Selmer complex; Nekovář,
*Selmer complexes*, Prop. 7.8.8(ii)), and (5.7c) (tex 5315–5324).

The only arithmetic input is the counted PRINT `NekovarProp788ii` (booked once at S8), taken as
the explicit hypothesis `h788` and applied directly (not through a PRINT-module wrapper).

* **D1.a-gen `supportChange_quasiIso_gen`** (PROVED from `h788`): for any `S ⊆ S′`, prime `p`,
  coefficient ring `k` in Nekovář's finite setting, finite discrete `M`, factorizations `ψ`, and
  local conditions `Δ`, `supportMap (galoisSupportData K hS k M ψ hψ Δ)` is a quasi-isomorphism;
  **`supportChange_coneAcyclic_gen`**: the same, as acyclicity of the mapping cone.
* **D1.a `supportStage_quasiIso`** / **`supportStage_coneAcyclic`** (PROVED from `h788`): the
  stage instance, `k = ℤ₂/2^s`, `p = 2`, `M = T/2^s` (`LevMod`), `ψ = urFactor`,
  `Δ = kummerCondsMod` (the 2-adic Kummer conditions modulo `2^s`).
* **D1.b `supportSourceReduction`** (definition) and `supportSourceReduction_bijective`,
  `_isIso`, `_quasiIso` (PROVED): `ℤ₂/2^s ⊗ C_f(G_{K,S}, T₂E; Kum) ≅ C_f(G_{K,S}, T/2^s; Δ)`,
  the source of the support change, degreewise.
* **D1.c `supportStage_Dp_U`, `supportStage_Dp_ι`** (PROVED, `rfl`): the target data `Dp` over
  `G_{K,S′}` keeps `Δ` at `S` and has the unramified condition `C(G_q/I_q, M)` with
  `ι_q = urCond` at every new place `q ∈ S′ ∖ S`.
* Non-vacuity: `supportStage_setting_example`.

Kinds: definitions and PROVED (from the counted PRINT `NekovarProp788ii` where stated).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseD1

open NumberField IsDedekindDomain TensorProduct CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx Rz)
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.RankCounts (GUr)
open ZInQ.Manuscript.RC.CoefModules (CoefMod FullTorsion finite_torsS)
open ZInQ.Manuscript.RC.LambdaCoef (TateS Lev)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData tateKummerLocalConditions)
open ZInQ.Contrib.OneProof.Ms3StageInverse (isLocalRing_rz nekovarFiniteSetting_rz finite_rz
  nekovarFiniteSetting_rz_twoPlaces)

/-! ### D1.a-gen: the support change for any coefficients and conditions -/

section Generic

variable {K : Type} [Field K] [NumberField K] {S S' : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S ⊆ S') {k : Type} [CommRing k]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (GKS K S) M] [Finite M]

/-- **D1.a-gen: the support change is a quasi-isomorphism** (Nekovář 7.8.8(ii)): `h788` applied
to `S ⊆ S′`, `p`, `k`, `M`, `ψ`, `Δ`. PROVED from the counted PRINT. -/
theorem supportChange_quasiIso_gen (h788 : NekovarProp788ii K) (p : ℕ) (hloc : IsLocalRing k)
    (hset : @NekovarFiniteSetting K _ S p k _ hloc) (hS' : S'.Finite)
    (ψ : ∀ q : NewPlaces K S S', GUr K q.1 →ₜ* GKS K S)
    (hψ : ∀ (q : NewPlaces K S S') g, locMap K S q.1 g = ψ q (urRes K q.1 g))
    (Δ : GaloisLocalConditions K S k M) :
    QuasiIso (GHom.toCC (supportMap (galoisSupportData K hS k M ψ hψ Δ))) :=
  @h788 S S' hS p k _ hloc hset hS' M _ _ _ _ _ _ _ _ ψ hψ Δ

/-- **D1.a-gen, exact cone form**: the mapping cone of the support change is acyclic. PROVED
from the counted PRINT. -/
theorem supportChange_coneAcyclic_gen (h788 : NekovarProp788ii K) (p : ℕ) (hloc : IsLocalRing k)
    (hset : @NekovarFiniteSetting K _ S p k _ hloc) (hS' : S'.Finite)
    (ψ : ∀ q : NewPlaces K S S', GUr K q.1 →ₜ* GKS K S)
    (hψ : ∀ (q : NewPlaces K S S') g, locMap K S q.1 g = ψ q (urRes K q.1 g))
    (Δ : GaloisLocalConditions K S k M) :
    GAcyclic (coneCx (supportMap (galoisSupportData K hS k M ψ hψ Δ))) :=
  (ZInQ.Contrib.RC53Assist.DKLocalAdapter.quasiIso_toCC_iff_coneAcyclic _).mp
    (supportChange_quasiIso_gen hS h788 p hloc hset hS' ψ hψ Δ)

omit [Finite M] in
/-- **D1.c: the conditions of the target data over `G_{K,S′}`**: `Δ` at the old places and the
unramified condition `C(G_q/I_q, M)` at the new places. PROVED (`rfl`). -/
theorem supportChange_Dp_U (ψ : ∀ q : NewPlaces K S S', GUr K q.1 →ₜ* GKS K S)
    (hψ : ∀ (q : NewPlaces K S S') g, locMap K S q.1 g = ψ q (urRes K q.1 g))
    (Δ : GaloisLocalConditions K S k M) :
    (galoisSupportData K hS k M ψ hψ Δ).Dp.U =
      prodCx (piCx Δ.U) (piCx fun q : NewPlaces K S S' =>
        natCx (contCochains k (GUr K q.1) (ResMod (ψ q) M))) :=
  rfl

omit [Finite M] in
/-- **D1.c: the target data over `G_{K,S′}` is main's `newSelData`**: the old conditions `Δ`
transported along `infl ∘ p′_v = p_v` (`oldCondNew`), and at every new place `q` the unramified
condition `C(G_q/I_q, M)` with `ι_q` the inflation `urCond` along `G_q → G_q/I_q`. PROVED
(`rfl`). -/
theorem supportChange_Dp (ψ : ∀ q : NewPlaces K S S', GUr K q.1 →ₜ* GKS K S)
    (hψ : ∀ (q : NewPlaces K S S') g, locMap K S q.1 g = ψ q (urRes K q.1 g))
    (Δ : GaloisLocalConditions K S k M) :
    (galoisSupportData K hS k M ψ hψ Δ).Dp =
      newSelData k (GKS K S) (GKS K S') (inflMap K hS) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) (fun v => locMap K S' v.1)
        (fun q : NewPlaces K S S' => Gloc K q.1) (fun q => locMap K S' q.1)
        (fun q : NewPlaces K S S' => GUr K q.1) (fun q => urRes K q.1) ψ M
        (fun v g => locMap_compat K hS v.1 g)
        (fun q g => (locMap_compat K hS q.1 g).trans (hψ q g)) Δ :=
  rfl

end Generic

/-! ### D1.a / D1.b at stage `s` -/

section Stage

variable {K : Type} [Field K] [NumberField K] {S S' : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic]

/-- `T/2^s` is finite. PROVED. -/
theorem finite_levMod (s : ℕ) : Finite (LevMod K S W s) := by
  have : Finite (Rz s) := finite_rz s
  have : Finite (Lev K S W s) :=
    finite_torsS (by exact_mod_cast (pow_ne_zero s two_ne_zero : (2 : ℕ) ^ s ≠ 0))
  exact inferInstanceAs (Finite (CoefMod (Rz s) (1 : GKS K S →* (Rz s)ˣ) (Lev K S W s)))

/-- **D1.a: the support change at stage `s`** from `S` to `S′ ⊇ S`, with `k = ℤ₂/2^s`, `p = 2`,
`M = T/2^s`, `ψ = urFactor` and `Δ` the 2-adic Kummer conditions modulo `2^s`: a
quasi-isomorphism. PROVED from the counted PRINT `NekovarProp788ii`. -/
theorem supportStage_quasiIso (h788 : NekovarProp788ii K)
    (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (hS : S ⊆ S') (s : ℕ) (hs : 0 < s)
    (hcm : IsTotallyComplex K) (hSfin : S.Finite)
    (habove : ∀ v : HeightOneSpectrum (𝓞 K), 2 ∈ v.asIdeal → v ∈ S) (hS' : S'.Finite) :
    QuasiIso (GHom.toCC (supportMap (galoisSupportData K hS (Rz s) (LevMod K S W s)
      (urFactor K) (urFactor_spec K) (kummerCondsMod W hFull s)))) :=
  have : Finite (LevMod K S W s) := finite_levMod W s
  supportChange_quasiIso_gen hS h788 2 (isLocalRing_rz s hs)
    (nekovarFiniteSetting_rz s hs hcm hSfin habove) hS' (urFactor K) (urFactor_spec K)
    (kummerCondsMod W hFull s)

/-- **D1.a, exact cone form at stage `s`**: the mapping cone of the stage support change is
acyclic. PROVED from the counted PRINT `NekovarProp788ii`. -/
theorem supportStage_coneAcyclic (h788 : NekovarProp788ii K)
    (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (hS : S ⊆ S') (s : ℕ) (hs : 0 < s)
    (hcm : IsTotallyComplex K) (hSfin : S.Finite)
    (habove : ∀ v : HeightOneSpectrum (𝓞 K), 2 ∈ v.asIdeal → v ∈ S) (hS' : S'.Finite) :
    GAcyclic (coneCx (supportMap (galoisSupportData K hS (Rz s) (LevMod K S W s)
      (urFactor K) (urFactor_spec K) (kummerCondsMod W hFull s)))) :=
  (ZInQ.Contrib.RC53Assist.DKLocalAdapter.quasiIso_toCC_iff_coneAcyclic _).mp
    (supportStage_quasiIso W h788 hFull hS s hs hcm hSfin habove hS')

/-- **D1.b: the source of the stage support change is the 2-adic Kummer Selmer complex modulo
`2^s`**: `ℤ₂/2^s ⊗ C_f(G_{K,S}, T₂E; Kum) → C_f(G_{K,S}, T/2^s; Δ)` (`selBcGHom` followed by the
coefficient reduction). Definition. -/
def supportSourceReduction (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (hS : S ⊆ S') (s : ℕ) :
    GHom (bcCx (Rz s) (selCx (tateKummerSelData S W hFull)))
      (selCx (galoisSupportData K hS (Rz s) (LevMod K S W s) (urFactor K) (urFactor_spec K)
        (kummerCondsMod W hFull s)).D) :=
  tateKummerReductionGHom W hFull s

/-- D1.b is the generic reduction chain map `selRedGHom` at `kummerRed s` (its components on
pure tensors: `selRedGHom_tmul`, `coefGHom_tmul`, `cfun_globalRed`, `kummerRed_apply`).
PROVED (`rfl`). -/
theorem supportSourceReduction_eq (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (hS : S ⊆ S')
    (s : ℕ) :
    supportSourceReduction W hFull hS s =
      selRedGHom (Rz s) (kummerRed s) (continuous_kummerRed s) (kummerRed_galois s)
        (tateKummerLocalConditions S W hFull) :=
  rfl
/-- **D1.b: the identification is bijective in every degree** (finite `S`). PROVED. -/
theorem supportSourceReduction_bijective (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n))
    (hS : S ⊆ S') (hSfin : S.Finite) (s : ℕ) (n : ℤ) :
    Function.Bijective ((supportSourceReduction W hFull hS s).f n n rfl) :=
  tateKummerReductionGHom_bijective W hFull hSfin s n

/-- **D1.b: the identification is an isomorphism of complexes.** PROVED. -/
theorem supportSourceReduction_isIso (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n))
    (hS : S ⊆ S') (hSfin : S.Finite) (s : ℕ) :
    IsIso (GHom.toCC (supportSourceReduction W hFull hS s)) := by
  have : ∀ n, IsIso ((GHom.toCC (supportSourceReduction W hFull hS s)).f n) := fun n =>
    (ConcreteCategory.isIso_iff_bijective _).2
      (supportSourceReduction_bijective W hFull hS hSfin s n)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **D1.b: the identification is a quasi-isomorphism.** PROVED. -/
theorem supportSourceReduction_quasiIso (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n))
    (hS : S ⊆ S') (hSfin : S.Finite) (s : ℕ) :
    QuasiIso (GHom.toCC (supportSourceReduction W hFull hS s)) := by
  have := supportSourceReduction_isIso W hFull hS hSfin s
  infer_instance

end Stage

/-! ### Non-vacuity -/

/-- **Non-vacuity of the stage hypotheses other than `h788` and `hFull`**: for every totally
complex number field, the support `S` of the places above `2` and `S′ = S` satisfy `S ⊆ S′`,
`S`, `S′` finite, `S ⊇ places above 2`, and Nekovář's finite setting holds at `ℤ₂/2^1`; the
factorizations `urFactor` exist at every new place. PROVED. -/
theorem supportStage_setting_example (K : Type) [Field K] [NumberField K]
    (hcm : IsTotallyComplex K) :
    let S : Set (HeightOneSpectrum (𝓞 K)) := {v | 2 ∈ v.asIdeal}
    S ⊆ S ∧ S.Finite ∧ (∀ v : HeightOneSpectrum (𝓞 K), 2 ∈ v.asIdeal → v ∈ S) ∧
      Nonempty (@NekovarFiniteSetting K _ S 2 (Rz 1) _ (isLocalRing_rz 1 Nat.one_pos)) ∧
      Nonempty (∀ q : NewPlaces K S S, GUr K q.1 →ₜ* GKS K S) :=
  ⟨subset_refl _, @NekovarFiniteSetting.finite_S K _ _ 2 (Rz 1) _ (isLocalRing_rz 1 Nat.one_pos)
      (nekovarFiniteSetting_rz_twoPlaces K hcm 1 Nat.one_pos),
    fun _ hv => hv, ⟨nekovarFiniteSetting_rz_twoPlaces K hcm 1 Nat.one_pos⟩,
    ⟨urFactor K⟩⟩

end ZInQ.Contrib.OneProof.Ms3StageInverseD1
