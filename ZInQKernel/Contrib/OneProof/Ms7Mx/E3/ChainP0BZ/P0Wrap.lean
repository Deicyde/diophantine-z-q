import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ.FinalP0
import ZInQKernel.Contrib.OneProof.R10Stages.ChainJBP

/-!
# Rank 10, P₀: the chain tail `bB` at a staged presentation

At a staged presentation `P` of the address `0` with an auxiliary no-chain presentation `N`
(Kummer support `placesTwoN ⊆ N.S₀ s ⊆ P.S s`), the tail of the chain stage map after D2's switch
is the junction reindexing, step B's support change `N.S₀ s ⊆ P.S s`, and `b′_{P₀}`:

* `bBP0 t` (definition): `mdSwIso ≫ supportMapB ≫ b′_{P₀}` at the stage `t + 1`;
* `supportMapB_quasiIso` (PROVED): step B is a quasi-isomorphism (D1's support change at `N.S₀`,
  from the counted `NekovarProp788ii`);
* `bBP0_quasiIso` (PROVED): the tail is a quasi-isomorphism, given that `b′_{P₀}` is;
* `bBFamP0`, `bBFamP0_quasiIso`: the same on a set of positive stages (the `bB`, `hbB` of the chain
  stage families);
* **`stageTP0_eq_bpk`** (PROVED): at the tail `bBP0`, `stageTP0` is the stage chain `bpkChainP0`
  followed by the projection of the fibre retract.

`b′_{P₀}` and its quasi-isomorphism enter as the family `bprimeP0` and the hypothesis `hbp`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx Rz stageSelData stageFibreData)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Local
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.Ms3StageInverse ZInQ.Contrib.OneProof.Ms3StageInverseD1
  ZInQ.Contrib.OneProof.Ms3StageInverseD2
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ (fibData fibBlock fibSelRetract)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] ZInQ.Manuscript.RC.LambdaCoef.levTop
  ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev
attribute [local instance] ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.finite_inflMod

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F 0 G.toFamily)
  (N : NoChainPres C D F 0 G.toFamily)
  {hFull : ∀ n : ℕ, FullTorsion C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (2 ^ n)}
  (hS : ∀ s, placesTwoN C.K ℓ ⊆ N.S₀ s) (hS₀P : ∀ s, N.S₀ s ⊆ P.S s)
  (bprimeP0 : ∀ t, GHom (selCx (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.MdMid (hS (t + 1))
      (hS₀P (t + 1)) (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1))))
    (selCx (stageFibreData P (t + 1))))

/-- **The chain tail at the stage `t + 1`**: the junction reindexing, step B, and `b′_{P₀}`.
Kind: definition. -/
def bBP0 (t : ℕ) :
    (selCx (movDpFull C.K (hS (t + 1)) (Rz (t + 1))
      (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (t + 1))
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))).toCC ⟶
      (selCx (fibData (stageSelData P (t + 1)))).toCC :=
  GHom.toCC (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.mdSwIso (hS (t + 1)) (hS₀P (t + 1))
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1))) ≫
    GHom.toCC (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.supportMapB (hS (t + 1))
      (hS₀P (t + 1)) (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1))) ≫
    GHom.toCC (bprimeP0 t)

/-- **Step B is a quasi-isomorphism**: D1's support change `N.S₀ ⊆ P.S` on the switched model
(Nekovář 7.8.8(ii), the counted `NekovarProp788ii`, with the finite setting at `N.S₀`).
Kind: PROVED. -/
theorem supportMapB_quasiIso (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K)
    (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ placesTwoN C.K ℓ)
    (hS' : ∀ s, (N.S₀ s).Finite) (hSP : ∀ s, (P.S s).Finite) (t : ℕ) :
    QuasiIso (GHom.toCC (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.supportMapB (hS (t + 1))
      (hS₀P (t + 1)) (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))) := by
  have : Finite (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (t + 1)) :=
    finite_levMod _ (t + 1)
  exact supportChange_quasiIso_gen (hS₀P (t + 1)) h788 2 (isLocalRing_rz (t + 1) t.succ_pos)
    (nekovarFiniteSetting_rz (t + 1) t.succ_pos hcm (hS' (t + 1))
      (fun v hv => hS (t + 1) (habove v hv)))
    (hSP (t + 1)) (urFactor C.K) (urFactor_spec C.K)
    (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.MdSwΔ (hS (t + 1))
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))

/-- **The chain tail is a quasi-isomorphism**, given that `b′_{P₀}` is. Kind: PROVED. -/
theorem bBP0_quasiIso (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K)
    (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ placesTwoN C.K ℓ)
    (hS' : ∀ s, (N.S₀ s).Finite) (hSP : ∀ s, (P.S s).Finite)
    (hbp : ∀ t, QuasiIso (GHom.toCC (bprimeP0 t))) (t : ℕ) :
    QuasiIso (bBP0 P N hS hS₀P bprimeP0 t) := by
  have := ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.mdSwIso_isIso (hS (t + 1)) (hS₀P (t + 1))
    (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1))
  have := supportMapB_quasiIso P N (hFull := hFull) hS hS₀P h788 hcm habove hS' hSP t
  have := hbp t
  unfold bBP0
  infer_instance

variable {Gs : Set ℕ} (hpos : ∀ s ∈ Gs, 0 < s)

/-- **The chain tails on a set of positive stages** (the `bB` of the chain stage families).
Kind: definition. -/
def bBFamP0 : ∀ s, s ∈ Gs →
    ((selCx (movDpFull C.K (hS s) (Rz s)
      (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) s)
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull s))).toCC ⟶
      (selCx (fibData (stageSelData P s))).toCC)
  | 0, h => absurd (hpos 0 h) (lt_irrefl 0)
  | t + 1, _ => bBP0 P N hS hS₀P bprimeP0 t

/-- The chain tails are quasi-isomorphisms (the `hbB` of the chain stage families).
Kind: PROVED. -/
theorem bBFamP0_quasiIso (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K)
    (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ placesTwoN C.K ℓ)
    (hS' : ∀ s, (N.S₀ s).Finite) (hSP : ∀ s, (P.S s).Finite)
    (hbp : ∀ t, QuasiIso (GHom.toCC (bprimeP0 t))) :
    ∀ s (h : s ∈ Gs), QuasiIso (bBFamP0 P N hS hS₀P bprimeP0 hpos s h)
  | 0, h => absurd (hpos 0 h) (lt_irrefl 0)
  | t + 1, _ => bBP0_quasiIso P N hS hS₀P bprimeP0 h788 hcm habove hS' hSP hbp t

/-- **At the chain tail, `stageTP0` is the stage chain `bpkChainP0` followed by the projection of
the fibre retract.** Kind: PROVED. -/
theorem stageTP0_eq_bpk (t : ℕ) {m0 m1 m2 : ℕ}
    (st : CMState m0 m1 m2 (selCx (stageSelData P (t + 1))) 0) :
    stageTP0 (t + 1) (hS (t + 1)) st (bBP0 P N hS hS₀P bprimeP0 t) =
      GHom.toCC (ZInQ.Contrib.OneProof.R10Stages.ChainP0.bpkChainP0 P N hFull t (hS (t + 1))
        (hS₀P (t + 1)) (bprimeP0 t)) ≫ GHom.toCC (fibSelRetract st).p := by
  unfold ZInQ.Contrib.OneProof.R10Stages.ChainP0.bpkChainP0
    ZInQ.Contrib.OneProof.R10Stages.ChainP0.innerChain
  erw [ZInQ.Contrib.OneProof.Ms7Mx.Shared.toCC_comp', ZInQ.Contrib.OneProof.Ms7Mx.Shared.toCC_comp',
    ZInQ.Contrib.OneProof.Ms7Mx.Shared.toCC_comp', ZInQ.Contrib.OneProof.Ms7Mx.Shared.toCC_comp',
    ZInQ.Contrib.OneProof.Ms7Mx.Shared.toCC_comp']
  rw [stageTP0, bBP0]
  simp only [Category.assoc]
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ
