import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Coef

/-!
# Restriction towers: kernel-cheap identifications

Generic tools for modules restricted along continuous homomorphisms (`ResMod φ M`, and the
inflations `InflMod h M = ResMod (inflMap h) M`), used wherever D1's support changes stack
inflations.

Two restrictions of the same module along different maps are definitionally the same type and
module, but the kernel decides that by first comparing the two maps, which are not definitionally
equal. That comparison is expensive. Comparing a restriction with its base module is cheap. So
every identification here passes through the base module:

* `resEquiv φ k M : ResMod φ M ≃ₗ[k] M` (the identity);
* `inflTowerEquiv h₁ h₂ k M : InflMod (h₁.trans h₂) M ≃ₗ[k] InflMod h₂ (InflMod h₁ M)`, a
  composition of `resEquiv`s;
* `res_smul_def`, `res₂_smul_def`: the restricted actions as actions on the base, stated as
  equalities in the restricted module with the right-hand side in the base;
* `inflTowerEquiv_smul`: `inflTowerEquiv` is equivariant.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.ResTower

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules

section Res

variable {G H H' : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group H'] [TopologicalSpace H']

/-- **The restriction of a module along `φ` is the module itself**, `k`-linearly. Definition. -/
def resEquiv (φ : H →ₜ* G) (k : Type) [Semiring k] (M : Type) [AddCommGroup M] [Module k M] :
    ResMod φ M ≃ₗ[k] M where
  toFun z := z
  invFun z := z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The restricted action, as an action on the base. PROVED (definitional). -/
theorem res_smul_def (φ : H →ₜ* G) (M : Type) [AddCommGroup M] [DistribMulAction G M] (h : H)
    (z : ResMod φ M) : @Eq (ResMod φ M) (h • z) (φ h • @id M z) := rfl

/-- The twice restricted action, as an action on the base. PROVED (definitional). -/
theorem res₂_smul_def (φ₁ : H →ₜ* G) (φ₂ : H' →ₜ* H) (M : Type) [AddCommGroup M]
    [DistribMulAction G M] (h : H') (z : ResMod φ₂ (ResMod φ₁ M)) :
    @Eq (ResMod φ₂ (ResMod φ₁ M)) (h • z) (φ₁ (φ₂ h) • @id M z) := rfl

end Res

section Infl

variable {K : Type} [Field K] [NumberField K] {S₁ S₂ S₃ : Set (HeightOneSpectrum (𝓞 K))}
  (h₁ : S₁ ⊆ S₂) (h₂ : S₂ ⊆ S₃)

/-- **One inflation versus two.** Definition. -/
def inflTowerEquiv (k : Type) [Semiring k] (M : Type) [AddCommGroup M] [Module k M] :
    InflMod (h₁.trans h₂) M ≃ₗ[k] InflMod h₂ (InflMod h₁ M) :=
  (resEquiv (inflMap K (h₁.trans h₂)) k M).trans
    ((resEquiv (inflMap K h₁) k M).symm.trans (resEquiv (inflMap K h₂) k (InflMod h₁ M)).symm)

/-- **`inflTowerEquiv` is `G_{K,S₃}`-equivariant.** PROVED. -/
theorem inflTowerEquiv_smul (k : Type) [Semiring k] (M : Type) [AddCommGroup M] [Module k M]
    [DistribMulAction (GKS K S₁) M] (g : GKS K S₃) (z : InflMod (h₁.trans h₂) M) :
    inflTowerEquiv h₁ h₂ k M (g • z) = g • inflTowerEquiv h₁ h₂ k M z := by
  rw [res_smul_def, res₂_smul_def, ZInQ.Contrib.CloudB3E2.NormCochain.inflMap_trans h₁ h₂]
  rfl

end Infl

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.ResTower
