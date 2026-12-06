import ZInQKernel.Contrib.OneProof.Ms3StageInverse.BaseChange
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD1.SupportStage
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.BridgeDp

/-!
# Rank 10, Phase 2: the X-side factor of the stage map

At stage `s` the block model of `C_K ⊗ ℤ₂/2^s` maps to the source of the support change by
* `blockG`: the block model of the mapped matrices ≅ `ℤ₂/2^s ⊗` the block model (an isomorphism);
* `bcHom (Rz s) (kummerModelHom hP)`: the reduction of the comparison `M_K → C_K`, a
  quasi-isomorphism because both sides are torsion-free (`kummerBc_quasiIso`, from the reduction
  lemma `gAcyclic_cone_bcHom` and the torsion-freeness of the Kummer cochains);
* `supportSourceReduction` (D1.b, an isomorphism) and `supportMap` (D1.a, a quasi-isomorphism from
  Nekovář 7.8.8(ii)).
**`xFactor_quasiIso`**: the composite `xFactor` is a quasi-isomorphism.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock blockEquiv blockEquiv_comm Rz)
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1

section Block

variable (s : ℕ) (D : BlockComplex ℤ_[2])

/-- The block model of the mapped matrices against the base change of the block model. -/
def blockG : GHom (bcBlock (algebraMap ℤ_[2] (Rz s)) D).toGCx (bcCx (Rz s) D.toGCx) :=
  ZInQ.Contrib.OneProof.Ms3StageInverse.ofEquivFamily (blockEquiv (Rz s) D)
    (fun a b h y => blockEquiv_comm (B := Rz s) D a b h y)

theorem blockG_isIso : IsIso (GHom.toCC (blockG s D)) := by
  have : ∀ n, IsIso ((GHom.toCC (blockG s D)).f n) := fun n =>
    (ConcreteCategory.isIso_iff_bijective _).2 (blockEquiv (Rz s) D n).bijective
  exact HomologicalComplex.Hom.isIso_of_components _

end Block

section XSide

variable {K : Type} [Field K] [NumberField K] {S S' : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic] {hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)}
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S W hFull) (s : ℕ)

/-- **The reduction of the comparison `M_K → C_K` modulo `2^s` is a quasi-isomorphism.** -/
theorem kummerBc_quasiIso :
    QuasiIso (GHom.toCC (bcHom (Rz s) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP))) :=
  (ZInQ.Contrib.RC53Assist.DKLocalAdapter.quasiIso_toCC_iff_coneAcyclic _).mpr
    (ZInQ.Contrib.OneProof.Ms3StageInverse.gAcyclic_cone_bcHom s _
      (fun n => (inferInstance : Module.IsTorsionFree ℤ_[2]
        ((ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).idx n → ℤ_[2])))
      (fun n => ZInQ.Manuscript.RC53Assist.CentralUniversal.compactKummerTerm_isTorsionFree S W
        hFull n)
      ((ZInQ.Contrib.RC53Assist.DKLocalAdapter.quasiIso_toCC_iff_coneAcyclic _).mp
        (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom_quasiIso hP)))

/-- **The X-side factor** at stage `s`: block model of `C_K mod 2^s` → the Selmer complex of the
support-changed data `Dp` over `G_{K,S′}` (written as D2's `movDp`). -/
def xFactor (hS : S ⊆ S') :
    (bcBlock (algebraMap ℤ_[2] (Rz s))
        (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).toGCx.toCC ⟶
      (selCx (ZInQ.Contrib.OneProof.Ms3StageInverseD2.movDp K hS (Rz s) (LevMod K S W s)
        (kummerCondsMod W hFull s))).toCC :=
  GHom.toCC (blockG s (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)) ≫
    GHom.toCC (bcHom (Rz s) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)) ≫
    GHom.toCC (supportSourceReduction W hFull hS s) ≫
    GHom.toCC (supportMap (galoisSupportData K hS (Rz s) (LevMod K S W s)
      (urFactor K) (urFactor_spec K) (kummerCondsMod W hFull s)))

/-- **The X-side factor is a quasi-isomorphism** (from the counted `NekovarProp788ii`). -/
theorem xFactor_quasiIso (h788 : NekovarProp788ii K) (hS : S ⊆ S') (hs : 0 < s)
    (hcm : IsTotallyComplex K) (hSfin : S.Finite)
    (habove : ∀ v : HeightOneSpectrum (𝓞 K), 2 ∈ v.asIdeal → v ∈ S) (hS' : S'.Finite) :
    QuasiIso (xFactor hP s hS) := by
  have := blockG_isIso s (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)
  have := kummerBc_quasiIso hP s
  have := supportSourceReduction_quasiIso W hFull hS hSfin s
  have := supportStage_quasiIso W h788 hFull hS s hs hcm hSfin habove hS'
  have h : QuasiIso (GHom.toCC (blockG s (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)) ≫
      GHom.toCC (bcHom (Rz s) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)) ≫
      GHom.toCC (supportSourceReduction W hFull hS s) ≫
      GHom.toCC (supportMap (galoisSupportData K hS (Rz s) (LevMod K S W s)
        (urFactor K) (urFactor_spec K) (kummerCondsMod W hFull s)))) := inferInstance
  exact h

end XSide

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
