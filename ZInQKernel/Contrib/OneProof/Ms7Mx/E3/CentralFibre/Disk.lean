import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeLES

/-!
# Central fibre lane, D-b (part 2): retracts and square disks

* `hkEquivOfRetract`: a degreewise retraction `p ∘ i = id` whose other composite `i ∘ p` is
  homotopic to the identity (at the middle term) identifies the homology at the middle term.
* `disk_of_stage_bound`: for a square `ℤ_[2]`-matrix `M`, if the cokernels of its reductions
  modulo `2^n` have length at most `c` for arbitrarily large `n`, then `M` is injective and its
  cokernel has length at most `c`. This is how the stage bound on the singular disks (lane C)
  reaches `ℤ_[2]`: there the disks have no `H¹`, and their `H²` is `J` with `length J ≤ c`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Module Submodule

section Retract

variable {R : Type*} [CommRing R] {A₀ A₁ A₂ B₀ B₁ B₂ : Type*} [AddCommGroup A₀] [Module R A₀]
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₀] [Module R B₀]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
  {α : A₀ →ₗ[R] A₁} {α' : A₁ →ₗ[R] A₂} {β : B₀ →ₗ[R] B₁} {β' : B₁ →ₗ[R] B₂}

/-- **Homology of a homotopy retract.** `i : B → A`, `p : A → B` are chain maps on the window
`· → · → ·`, `p ∘ i = id` at the middle term, and `i ∘ p - id = α ∘ h + h' ∘ α'` at the middle
term. Then `HK α α' ≃ HK β β'`. -/
def hkEquivOfRetract (i₀ : B₀ →ₗ[R] A₀) (i₁ : B₁ →ₗ[R] A₁) (i₂ : B₂ →ₗ[R] A₂)
    (p₀ : A₀ →ₗ[R] B₀) (p₁ : A₁ →ₗ[R] B₁) (p₂ : A₂ →ₗ[R] B₂)
    (hi : α ∘ₗ i₀ = i₁ ∘ₗ β) (hi' : α' ∘ₗ i₁ = i₂ ∘ₗ β')
    (hp : β ∘ₗ p₀ = p₁ ∘ₗ α) (hp' : β' ∘ₗ p₁ = p₂ ∘ₗ α')
    (hpi : p₁ ∘ₗ i₁ = LinearMap.id) (h : A₁ →ₗ[R] A₀) (h' : A₂ →ₗ[R] A₁)
    (hhtpy : i₁ ∘ₗ p₁ - LinearMap.id = α ∘ₗ h + h' ∘ₗ α') : HK α α' ≃ₗ[R] HK β β' where
  toLinearMap := hkMap p₀ p₁ p₂ hp hp'
  invFun := hkMap i₀ i₁ i₂ hi hi'
  left_inv z := by
    obtain ⟨x, hx, rfl⟩ := hk_induction z
    show hkMap i₀ i₁ i₂ hi hi' (hkMap p₀ p₁ p₂ hp hp' _) = _
    rw [hkMap_mk, hkMap_mk, hk_mk_eq_mk]
    refine ⟨h x, ?_⟩
    have e := LinearMap.congr_fun hhtpy x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.add_apply, LinearMap.mem_ker.mp hx, map_zero, add_zero] at e
    exact e.symm
  right_inv z := by
    obtain ⟨x, hx, rfl⟩ := hk_induction z
    show hkMap p₀ p₁ p₂ hp hp' (hkMap i₀ i₁ i₂ hi hi' _) = _
    rw [hkMap_mk, hkMap_mk]
    congr 2
    exact LinearMap.congr_fun hpi x

end Retract

section Disk

variable {k : Type} [Fintype k] [DecidableEq k]

/-- The cokernel of a matrix has rank zero once its reductions have bounded length. -/
theorem finrank_coker_eq_zero_of_bound (M : Matrix k k ℤ_[2]) {c : ℕ}
    (hb : ∀ N : ℕ, ∃ n, N ≤ n ∧ length ℤ_[2] ((k → Zn n) ⧸ LinearMap.range (linZ n M)) ≤ c) :
    finrank ℤ_[2] ((k → ℤ_[2]) ⧸ LinearMap.range (lin M)) = 0 ∧
      length ℤ_[2] ((k → ℤ_[2]) ⧸ LinearMap.range (lin M)) ≤ c := by
  set Q := (k → ℤ_[2]) ⧸ LinearMap.range (lin M)
  obtain ⟨N, hN⟩ := length_cokerZ_eventually M
  obtain ⟨n, hn, hc⟩ := hb (N + c + 1)
  have e := hN n (by omega)
  rw [e] at hc
  have hr : finrank ℤ_[2] Q = 0 := by
    by_contra hne
    have : (c : ℕ∞) < (n * finrank ℤ_[2] Q : ℕ) := by
      have h1 : 1 ≤ finrank ℤ_[2] Q := Nat.one_le_iff_ne_zero.mpr hne
      have : c < n * finrank ℤ_[2] Q := by nlinarith
      exact_mod_cast this
    exact absurd (le_trans le_self_add hc) (not_le.mpr this)
  refine ⟨hr, ?_⟩
  rw [hr, mul_zero, Nat.cast_zero, zero_add] at hc
  -- `Q` is its own torsion
  have hT : torsion ℤ_[2] Q = ⊤ := by
    have hfree := Submodule.finrank_quotient_add_finrank (torsion ℤ_[2] Q)
    rw [hr] at hfree
    have h0 : finrank ℤ_[2] (Q ⧸ torsion ℤ_[2] Q) = 0 := by omega
    have hsub : Subsingleton (Q ⧸ torsion ℤ_[2] Q) := Module.finrank_zero_iff.mp h0
    exact Submodule.Quotient.subsingleton_iff.mp hsub
  rw [← length_top (R := ℤ_[2]) (M := Q), ← hT]
  exact hc

/-- **Square disks over `ℤ_[2]`.** Under the stage bound, the matrix is injective (no `H¹`) and
its cokernel (the `H²`) has length at most `c`. -/
theorem disk_of_stage_bound (M : Matrix k k ℤ_[2]) {c : ℕ}
    (hb : ∀ N : ℕ, ∃ n, N ≤ n ∧ length ℤ_[2] ((k → Zn n) ⧸ LinearMap.range (linZ n M)) ≤ c) :
    LinearMap.ker (lin M) = ⊥ ∧ length ℤ_[2] ((k → ℤ_[2]) ⧸ LinearMap.range (lin M)) ≤ c := by
  obtain ⟨hr, hc⟩ := finrank_coker_eq_zero_of_bound M hb
  refine ⟨?_, hc⟩
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (lin M))
  have h2 := LinearMap.finrank_range_add_finrank_ker (lin M)
  rw [hr, zero_add, Module.finrank_fintype_fun_eq_card] at h1
  rw [h1, Module.finrank_fintype_fun_eq_card] at h2
  have hk0 : finrank ℤ_[2] (LinearMap.ker (lin M)) = 0 := by omega
  -- a rank-zero submodule of a free module over a domain is zero
  have hsub : Subsingleton (LinearMap.ker (lin M)) := Module.finrank_zero_iff.mp hk0
  exact Submodule.subsingleton_iff_eq_bot.mp hsub

end Disk

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
