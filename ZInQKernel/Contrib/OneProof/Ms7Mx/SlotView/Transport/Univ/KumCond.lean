import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.FlatHom

/-!
# clrIn-univ, Kummer places (K1): maps of cocycle conditions

Manuscript `diophantine_zq.tex`, tex 3413–3438 (the Kummer condition `U⁰ = C⁰`,
`U¹ = Z ⊔ B¹`, `Uⁿ = 0`). Generic: an equivariant linear bijection `f : M → N` of discrete
`k[G]`-modules whose cochain map carries `Z₁ ⊔ B¹(G, M)` onto `Z₂ ⊔ B¹(G, N)` induces a map of
the cocycle conditions `cocycleCondition Z₁ → cocycleCondition Z₂`, bijective in each degree and
compatible with the inclusions into the local cochains (`condMap`, `condMap_comm`,
`condMap_bijective`).

Kinds: definitions and PROVED. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ

open CategoryTheory
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53.PairedFunctional

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M N : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
  [AddCommGroup N] [Module k N] [DistribMulAction G N] [SMulCommClass G k N]
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul G N]
  (f : M →ₗ[k] N) (hf : ∀ (g : G) (m : M), f (ContinuousMonoidHom.id G g • m) = g • f m)
  (Z₁ : Submodule k (contCochain k G M 1)) (hZ₁ : ∀ z ∈ Z₁, contD k G M 1 z = 0)
  (Z₂ : Submodule k (contCochain k G N 1)) (hZ₂ : ∀ z ∈ Z₂, contD k G N 1 z = 0)

/-- The cochain map of `f` (over the identity of `G`). Kind: definition. -/
abbrev cochΦ : contCochains k G M ⟶ contCochains k G N :=
  contCochainsMap (ContinuousMonoidHom.id G) f continuous_of_discreteTopology hf

variable (hmaps : ∀ z ∈ Z₁ ⊔ contB1 k G M, ((cochΦ f hf).f 1).hom z ∈ Z₂ ⊔ contB1 k G N)

include hmaps in
theorem condMapsTo : ∀ (n : ℕ) (x : (contCochains k G M).X n), x ∈ (condSubCx Z₁ hZ₁).P n →
    ((cochΦ f hf).f n).hom x ∈ (condSubCx Z₂ hZ₂).P n
  | 0, _, _ => trivial
  | 1, x, hx => hmaps x hx
  | n + 2, x, hx => by
    have hx0 : x = 0 := (Submodule.mem_bot k).1 hx
    subst hx0
    show ((cochΦ f hf).f (n + 2)).hom 0 ∈ (⊥ : Submodule k (contCochain k G N (n + 2)))
    exact (Submodule.mem_bot (M := ↥(contCochain k G N (n + 2))) k).2
      (((cochΦ f hf).f (n + 2)).hom.toAddMonoidHom.map_zero)

/-- **The map of cocycle conditions** (as complexes over `ℕ`; main's `SubCx.map`).
Kind: definition. -/
def condMor : (condSubCx Z₁ hZ₁).toCx ⟶ (condSubCx Z₂ hZ₂).toCx :=
  SubCx.map (condSubCx Z₁ hZ₁) (condSubCx Z₂ hZ₂) (cochΦ f hf) (condMapsTo f hf Z₁ hZ₁ Z₂ hZ₂ hmaps)

/-- **The map of cocycle conditions.** Kind: definition. -/
def condMap : GHom (cocycleCondition Z₁ hZ₁) (cocycleCondition Z₂ hZ₂) :=
  natHom (condMor f hf Z₁ hZ₁ Z₂ hZ₂ hmaps)

/-- **The map of cocycle conditions is compatible with the inclusions.** Kind: PROVED. -/
theorem condMap_comm : ∀ (n : ℤ) (u : (cocycleCondition Z₁ hZ₁).X n),
    (cochMapφ (ContinuousMonoidHom.id G) f hf).f n n rfl ((cocycleConditionι Z₁ hZ₁).f n n rfl u) =
      (cocycleConditionι Z₂ hZ₂).f n n rfl ((condMap f hf Z₁ hZ₁ Z₂ hZ₂ hmaps).f n n rfl u)
  | Int.ofNat _, _ => rfl
  | Int.negSucc _, _ => rfl

variable (hsurj : ∀ y ∈ Z₂ ⊔ contB1 k G N, ∃ z ∈ Z₁ ⊔ contB1 k G M,
  ((cochΦ f hf).f 1).hom z = y)

include hsurj in
/-- **The map of cocycle conditions is bijective** in each degree, for `f` bijective.
Kind: PROVED. -/
theorem condMap_bijective (hbij : Function.Bijective f) (n : ℤ) :
    Function.Bijective ((condMap f hf Z₁ hZ₁ Z₂ hZ₂ hmaps).f n n rfl) := by
  have hΦ := fun m => cochMapφ_bijective (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G)
    (fun _ => rfl) (fun _ => rfl) f hf hbij (Int.ofNat m)
  rcases n with n | n
  · refine ⟨fun x y hxy => Subtype.ext ((hΦ n).1 (congrArg Subtype.val hxy)), fun y => ?_⟩
    rcases n with _ | _ | n
    · obtain ⟨z, hz⟩ := (hΦ 0).2 y.1
      exact ⟨⟨z, trivial⟩, Subtype.ext hz⟩
    · obtain ⟨z, hzm, hz⟩ := hsurj y.1 y.2
      exact ⟨⟨z, hzm⟩, Subtype.ext hz⟩
    · obtain ⟨v, hv⟩ := y
      have hv0 : (v : contCochain k G N (n + 2)) = 0 := (Submodule.mem_bot k).1 hv
      refine ⟨0, Subtype.ext ?_⟩
      show ((cochΦ f hf).f (n + 2)).hom 0 = v
      rw [map_zero]
      exact hv0.symm
  · exact ⟨fun _ _ _ => rfl, fun y => ⟨0, rfl⟩⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ
