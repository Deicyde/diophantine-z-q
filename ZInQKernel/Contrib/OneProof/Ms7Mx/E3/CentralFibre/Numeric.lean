import Mathlib

/-!
# Central fibre lane, D2′: the budget existential from numerical invariants

Pure `ℤ_[2]`-module algebra, no project input.

* `exists_submodule_length_eq`: a module of finite length `ℓ` has a submodule of every
  length `k ≤ ℓ`.
* `budget_tail_of_numeric`: for a finitely generated `ℤ_[2]`-module `M2` of rank one with
  torsion length `ℓ2 ≥ hK`, and a module `M3` of length `ℓ3 ≤ tK`, there is an exact sequence
  `0 → H2C → M2 → J → H3C → M3 → 0` with `finrank H2C = 1`, torsion length of `H2C` equal to
  `hK`, `length H3C = tK` and `length J = (ℓ2 - hK) + (tK - ℓ3)`.

This is the shape of the (5.7) existential of `Ms7Mx.E3.BudgetSrc` in degrees two and three.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Module

section SubLength

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The length of a submodule and of the quotient add up. -/
theorem length_eq_add_quotient (N : Submodule R M) :
    length R M = length R N + length R (M ⧸ N) :=
  length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
    (LinearMap.exact_subtype_mkQ N)

/-- A module of finite length has a submodule of every smaller length. -/
theorem exists_submodule_length_eq (hM : length R M ≠ ⊤) :
    ∀ k : ℕ, (k : ℕ∞) ≤ length R M → ∃ N : Submodule R M, length R N = k := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨⊥, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨N, hN⟩ := ih (le_trans (by exact_mod_cast Nat.le_succ k) hk)
    have hlen := length_eq_add_quotient N
    have hQne : length R (M ⧸ N) ≠ ⊤ := by
      intro h
      rw [h] at hlen
      simp at hlen
      exact hM hlen
    have hQ : Nontrivial (M ⧸ N) := by
      rw [← length_pos_iff (R := R)]
      by_contra h
      have h0 : length R (M ⧸ N) = 0 := le_antisymm (not_lt.mp h) bot_le
      rw [h0, add_zero, hN] at hlen
      rw [hlen] at hk
      exact absurd hk (by norm_cast; omega)
    have hfin : IsFiniteLength R (M ⧸ N) := length_ne_top_iff.mp hQne
    have hart : IsArtinian R (M ⧸ N) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
    have hatom : IsAtomic (Submodule R (M ⧸ N)) := IsStronglyAtomic.isAtomic _
    obtain ⟨S, hS, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule R (M ⧸ N))).resolve_left
      (top_ne_bot : (⊤ : Submodule R (M ⧸ N)) ≠ ⊥)
    have hSs : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr hS
    refine ⟨S.comap N.mkQ, ?_⟩
    -- `N → comap S → S` is short exact
    have hle : N ≤ S.comap N.mkQ := fun x hx => by
      simp [Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero N).mpr hx]
    let f : N →ₗ[R] S.comap N.mkQ := Submodule.inclusion hle
    let g : S.comap N.mkQ →ₗ[R] S :=
      (N.mkQ.comp (S.comap N.mkQ).subtype).codRestrict S (fun x => x.2)
    have hf : Function.Injective f := Submodule.inclusion_injective hle
    have hg : Function.Surjective g := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := N.mkQ_surjective y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hfg : Function.Exact f g := by
      intro x
      constructor
      · intro hx
        have : N.mkQ (x : M) = 0 := congrArg Subtype.val hx
        refine ⟨⟨x, (Submodule.Quotient.mk_eq_zero N).mp this⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        apply Subtype.ext
        show N.mkQ ((y : N) : M) = 0
        exact (Submodule.Quotient.mk_eq_zero N).mpr y.2
    rw [length_eq_add_of_exact f g hf hg hfg, hN, length_eq_one_iff.mpr hSs]
    norm_cast

end SubLength

section Budget

open Submodule

/-- The residue field of `ℤ_[2]`, as a module of length one. -/
abbrev Kres : Type := ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]

theorem length_kres : length ℤ_[2] Kres = 1 :=
  length_eq_one_iff.mpr
    (isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).out)

/-- A module of every finite length `d`. -/
theorem length_kres_pi (d : ℕ) : length ℤ_[2] (Fin d → Kres) = d := by
  rw [length_pi, length_kres, ENat.card_eq_coe_fintype_card, Fintype.card_fin, mul_one]

variable {M2 M3 : Type} [AddCommGroup M2] [Module ℤ_[2] M2] [Module.Finite ℤ_[2] M2]
  [AddCommGroup M3] [Module ℤ_[2] M3]

omit [Module.Finite ℤ_[2] M2] in
/-- The torsion submodule has rank zero. -/
theorem finrank_torsion_eq_zero (N : Submodule ℤ_[2] (torsion ℤ_[2] M2)) :
    finrank ℤ_[2] N = 0 := by
  apply IsTorsion.finrank_eq_zero
  intro x
  have hT : IsTorsion ℤ_[2] (torsion ℤ_[2] M2) := torsion_isTorsion
  obtain ⟨a, ha⟩ := @hT (x : torsion ℤ_[2] M2)
  exact ⟨a, Subtype.ext ha⟩

/-- **The (5.7) tail from numerical invariants.** For a finitely generated `ℤ_[2]`-module `M2`
of rank one with torsion length `ℓ2 ≥ hK` and a module `M3` of length `ℓ3 ≤ tK`, there is an exact
sequence `0 → H2C → M2 → J → H3C → M3 → 0` with `finrank H2C = 1`, torsion length of `H2C` equal
to `hK`, `length H3C = tK` and `length J = (ℓ2 - hK) + (tK - ℓ3)`. -/
theorem budget_tail_of_numeric {hK tK ℓ2 ℓ3 : ℕ} (h2 : finrank ℤ_[2] M2 = 1)
    (hℓ2 : length ℤ_[2] (torsion ℤ_[2] M2) = ℓ2) (hℓ3 : length ℤ_[2] M3 = ℓ3)
    (hh : hK ≤ ℓ2) (ht : ℓ3 ≤ tK) :
    ∃ (H2C J H3C : Type) (_ : AddCommGroup H2C) (_ : Module ℤ_[2] H2C) (_ : AddCommGroup J)
      (_ : Module ℤ_[2] J) (_ : AddCommGroup H3C) (_ : Module ℤ_[2] H3C)
      (i : H2C →ₗ[ℤ_[2]] M2) (j : M2 →ₗ[ℤ_[2]] J) (δ : J →ₗ[ℤ_[2]] H3C) (l : H3C →ₗ[ℤ_[2]] M3),
      (Function.Injective i ∧ Function.Exact i j ∧ Function.Exact j δ ∧ Function.Exact δ l ∧
        Function.Surjective l) ∧
      length ℤ_[2] H3C = tK ∧ length ℤ_[2] (torsion ℤ_[2] H2C) = hK ∧
      length ℤ_[2] J = ((ℓ2 - hK + (tK - ℓ3) : ℕ) : ℕ∞) ∧ finrank ℤ_[2] H2C = 1 := by
  obtain ⟨T', hT'⟩ := exists_submodule_length_eq (R := ℤ_[2]) (M := torsion ℤ_[2] M2)
    (by rw [hℓ2]; exact ENat.natCast_ne_top _) hK (by rw [hℓ2]; exact_mod_cast hh)
  have hfree : Module.Free ℤ_[2] (M2 ⧸ torsion ℤ_[2] M2) := free_of_finite_type_torsion_free'
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective (torsion ℤ_[2] M2).mkQ
    (range_mkQ _)
  have hσx : ∀ f, (torsion ℤ_[2] M2).mkQ (σ f) = f := fun f => LinearMap.congr_fun hσ f
  let ι : T' →ₗ[ℤ_[2]] M2 := (torsion ℤ_[2] M2).subtype ∘ₗ T'.subtype
  let i : T' × (M2 ⧸ torsion ℤ_[2] M2) →ₗ[ℤ_[2]] M2 :=
    ι ∘ₗ LinearMap.fst _ _ _ + σ ∘ₗ LinearMap.snd _ _ _
  have hιT : ∀ t : T', (torsion ℤ_[2] M2).mkQ (ι t) = 0 := fun t =>
    (Submodule.Quotient.mk_eq_zero _).mpr (t : torsion ℤ_[2] M2).2
  have hi : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨t, f⟩ h0
    have hf : f = 0 := by
      have := congrArg (torsion ℤ_[2] M2).mkQ h0
      simpa [i, map_add, hιT, hσx] using this
    subst hf
    have ht0 : ι t = 0 := by simpa [i] using h0
    have : t = 0 := by
      apply Subtype.ext; apply Subtype.ext
      simpa [ι] using ht0
    simp [this]
  -- the cokernel of `i` is `T / T'`
  set Q := M2 ⧸ LinearMap.range i
  let φ : torsion ℤ_[2] M2 →ₗ[ℤ_[2]] Q := (LinearMap.range i).mkQ ∘ₗ (torsion ℤ_[2] M2).subtype
  have hφs : Function.Surjective φ := by
    intro q
    obtain ⟨m, rfl⟩ := (LinearMap.range i).mkQ_surjective q
    let f := (torsion ℤ_[2] M2).mkQ m
    have hmem : m - σ f ∈ torsion ℤ_[2] M2 := by
      rw [← Submodule.Quotient.mk_eq_zero]
      show (torsion ℤ_[2] M2).mkQ (m - σ f) = 0
      rw [map_sub, hσx]; exact sub_self _
    refine ⟨⟨m - σ f, hmem⟩, ?_⟩
    show (LinearMap.range i).mkQ (m - σ f) = (LinearMap.range i).mkQ m
    rw [map_sub, sub_eq_self, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨(0, f), by simp [i]⟩
  have hφe : Function.Exact T'.subtype φ := by
    intro x
    constructor
    · intro hx
      have hx' : (x : M2) ∈ LinearMap.range i := (Submodule.Quotient.mk_eq_zero _).mp hx
      obtain ⟨⟨t, f⟩, htf⟩ := hx'
      have hf : f = 0 := by
        have := congrArg (torsion ℤ_[2] M2).mkQ htf
        simpa [i, map_add, hιT, hσx, (Submodule.Quotient.mk_eq_zero _).mpr x.2] using this
      subst hf
      refine ⟨t, ?_⟩
      apply Subtype.ext
      simpa [i, ι] using htf
    · rintro ⟨t, rfl⟩
      show (LinearMap.range i).mkQ (ι t) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨(t, 0), by simp [i]⟩
  have hlenT := length_eq_add_of_exact T'.subtype φ T'.injective_subtype hφs hφe
  rw [hℓ2, hT'] at hlenT
  have hQ : length ℤ_[2] Q = ((ℓ2 - hK : ℕ) : ℕ∞) := by
    have hfin : length ℤ_[2] Q ≠ ⊤ := by
      intro h; rw [h] at hlenT; simp at hlenT
    obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hq] at hlenT ⊢
    norm_cast at hlenT ⊢
    omega
  -- the tail
  let d := tK - ℓ3
  let j : M2 →ₗ[ℤ_[2]] Q × (Fin d → Kres) :=
    LinearMap.inl ℤ_[2] _ _ ∘ₗ (LinearMap.range i).mkQ
  let δ : Q × (Fin d → Kres) →ₗ[ℤ_[2]] M3 × (Fin d → Kres) :=
    LinearMap.inr ℤ_[2] _ _ ∘ₗ LinearMap.snd _ _ _
  let l : M3 × (Fin d → Kres) →ₗ[ℤ_[2]] M3 := LinearMap.fst _ _ _
  refine ⟨T' × (M2 ⧸ torsion ℤ_[2] M2), Q × (Fin d → Kres), M3 × (Fin d → Kres),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    i, j, δ, l, ⟨hi, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    change ((LinearMap.range i).mkQ x, (0 : Fin d → Kres)) = 0 ↔ x ∈ Set.range i
    rw [Prod.mk_eq_zero, and_iff_left rfl, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range
  · rintro ⟨q, k⟩
    simp only [δ, LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
      LinearMap.inr_apply, Prod.mk_eq_zero, true_and, Set.mem_range]
    constructor
    · rintro rfl
      obtain ⟨m, rfl⟩ := (LinearMap.range i).mkQ_surjective q
      exact ⟨m, rfl⟩
    · rintro ⟨m, hm⟩
      exact (congrArg Prod.snd hm).symm
  · rintro ⟨m, k⟩
    simp only [l, δ, LinearMap.fst_apply, Set.mem_range, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.snd_apply, LinearMap.inr_apply]
    constructor
    · rintro rfl
      exact ⟨(0, k), rfl⟩
    · rintro ⟨⟨q, k'⟩, hk⟩
      exact (congrArg Prod.fst hk).symm
  · intro m
    exact ⟨(m, 0), rfl⟩
  · rw [length_prod, hℓ3, length_kres_pi]
    norm_cast
    omega
  · -- torsion of `T' × F` is `T'`
    have hT : IsTorsion ℤ_[2] (torsion ℤ_[2] M2) := torsion_isTorsion
    let e : T' →ₗ[ℤ_[2]] torsion ℤ_[2] (T' × (M2 ⧸ torsion ℤ_[2] M2)) :=
      (LinearMap.inl ℤ_[2] _ _).codRestrict _ (fun t => by
        obtain ⟨a, ha⟩ := @hT (t : torsion ℤ_[2] M2)
        refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
        simp only [LinearMap.inl_apply, Prod.smul_mk, smul_zero, Prod.mk_eq_zero, and_true]
        apply Subtype.ext
        exact ha)
    have he : Function.Bijective e := by
      constructor
      · intro a b hab
        have := congrArg Prod.fst (Subtype.ext_iff.mp hab)
        simpa [e] using this
      · rintro ⟨⟨t, f⟩, htf⟩
        obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp htf
        have hf : f = 0 := by
          have h2' : (a : ℤ_[2]) • f = 0 := congrArg Prod.snd ha
          obtain ⟨m, rfl⟩ := (torsion ℤ_[2] M2).mkQ_surjective f
          have hm : (a : ℤ_[2]) • m ∈ torsion ℤ_[2] M2 := by
            rw [← Submodule.Quotient.mk_eq_zero]
            simpa using h2'
          obtain ⟨b, hb⟩ := (Submodule.mem_torsion_iff _).mp hm
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          refine (Submodule.mem_torsion_iff _).mpr ⟨b * a, ?_⟩
          rw [mul_smul]
          exact hb
        subst hf
        exact ⟨t, rfl⟩
    rw [← (LinearEquiv.ofBijective e he).length_eq, hT']
  · rw [length_prod, hQ, length_kres_pi]
    norm_cast
  · have hF : finrank ℤ_[2] (M2 ⧸ torsion ℤ_[2] M2) = 1 := by
      have := Submodule.finrank_quotient_add_finrank (torsion ℤ_[2] M2)
      rw [h2, IsTorsion.finrank_eq_zero (torsion_isTorsion (R := ℤ_[2]) (M := M2))] at this
      omega
    have := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.snd ℤ_[2] T' (M2 ⧸ torsion ℤ_[2] M2))
    rw [LinearMap.range_eq_top.mpr LinearMap.snd_surjective, finrank_top, hF] at this
    have hker : finrank ℤ_[2] (LinearMap.ker (LinearMap.snd ℤ_[2] T' (M2 ⧸ torsion ℤ_[2] M2)))
        = 0 := by
      rw [LinearMap.ker_snd]
      have e2 : T' ≃ₗ[ℤ_[2]] LinearMap.range (LinearMap.inl ℤ_[2] T' (M2 ⧸ torsion ℤ_[2] M2)) :=
        LinearEquiv.ofInjective _ LinearMap.inl_injective
      rw [← e2.finrank_eq]
      exact finrank_torsion_eq_zero T'
    omega

end Budget

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
