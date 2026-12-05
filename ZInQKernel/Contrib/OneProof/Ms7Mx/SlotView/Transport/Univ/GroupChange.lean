import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ.Char

/-!
# clrIn-univ, Pk/S₀ transport (4): cochains across a change of group

Generic: for a continuous homomorphism `φ : H → G` with a continuous two-sided inverse `φ'`, and an
equivariant linear bijection `f : M → N` (`f (φ h • m) = h • f m`), the induced map of continuous
cochains `C^•(G, M) → C^•(H, N)` is bijective in each degree (`cochMapφ_bijective`).

Applied to the restriction `G_{K,S'} → G_{K,S}` for equal supports `S = S'` (`inflMap_refl`,
`inflMap_iso_left`, `inflMap_iso_right`, PROVED).

Kinds: definitions and PROVED. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.RankCounts (resAbs resAbs_surjective resUnr resUnr_comp)

section Coch

variable {k : Type} [CommRing k] {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M N : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
  [AddCommGroup N] [Module k N] [DistribMulAction H N] [SMulCommClass H k N]
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul H N]

/-- The cochain map along `φ : H → G` of a linear map `f` with `f (φ h • m) = h • f m`.
Kind: definition. -/
def cochMapφ (φ : H →ₜ* G) (f : M →ₗ[k] N) (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    GHom (natCx (contCochains k G M)) (natCx (contCochains k H N)) :=
  natHom (contCochainsMap φ f continuous_of_discreteTopology hf)

/-- **Bijectivity across an isomorphism of groups.** Kind: PROVED. -/
theorem cochMapφ_bijective (φ : H →ₜ* G) (φ' : G →ₜ* H) (hφφ' : ∀ g, φ (φ' g) = g)
    (hφ'φ : ∀ h, φ' (φ h) = h) (f : M →ₗ[k] N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (hbij : Function.Bijective f) (n : ℤ) :
    Function.Bijective ((cochMapφ φ f hf).f n n rfl) := by
  set e := LinearEquiv.ofBijective f hbij
  have hf' : ∀ (g : G) (m : N), e.symm (φ' g • m) = g • e.symm m := fun g m => by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    change φ' g • m = f (g • e.symm m)
    conv_rhs => rw [← hφφ' g]
    rw [hf]
    change φ' g • m = φ' g • e (e.symm m)
    rw [LinearEquiv.apply_symm_apply]
  have left : ∀ c, (cochMapφ φ' e.symm.toLinearMap hf').f n n rfl ((cochMapφ φ f hf).f n n rfl c) = c := by
    rcases n with n | n
    · intro c
      exact Subtype.ext (funext fun g => by
        change e.symm (f (c.1 (fun i => φ (φ' (g i))))) = c.1 g
        simp only [hφφ']
        exact e.symm_apply_apply _)
    · intro c
      rfl
  have right : ∀ c, (cochMapφ φ f hf).f n n rfl ((cochMapφ φ' e.symm.toLinearMap hf').f n n rfl c) = c := by
    rcases n with n | n
    · intro c
      exact Subtype.ext (funext fun h => by
        change f (e.symm (c.1 (fun i => φ' (φ (h i))))) = c.1 h
        simp only [hφ'φ]
        exact e.apply_symm_apply _)
    · intro c
      rfl
  exact ⟨Function.LeftInverse.injective left, Function.RightInverse.surjective right⟩

end Coch

variable {K : Type} [Field K] [NumberField K]

/-- **Restriction to the same support is the identity.** Kind: PROVED. -/
theorem inflMap_refl {S : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ S) (τ : GKS K S) :
    inflMap K h τ = τ := by
  obtain ⟨σ, rfl⟩ := resAbs_surjective K S τ
  exact resUnr_comp K h σ

theorem inflMap_iso_left {S S' : Set (HeightOneSpectrum (𝓞 K))} (h : S = S') (τ : GKS K S) :
    inflMap K h.le (inflMap K h.ge τ) = τ := by
  rw [inflMap_comp, inflMap_refl]

theorem inflMap_iso_right {S S' : Set (HeightOneSpectrum (𝓞 K))} (h : S = S') (τ : GKS K S') :
    inflMap K h.ge (inflMap K h.le τ) = τ := by
  rw [inflMap_comp, inflMap_refl]

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport.Univ
