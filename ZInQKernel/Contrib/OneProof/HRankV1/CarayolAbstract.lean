import ZInQKernel.Contrib.OneProof.HRankV1.CompletionEmbedding
import ZInQKernel.Contrib.OneProof.CarayolRefold
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.NumberField

set_option autoImplicit false

/-!
# hRank V1, Phase 1: `CarayolAbstract` from `carayolThmAFrob`

`carayolAbstract_holds` proves the package statement `CarayolAbstract` (a Carayol representation
of a weight-two newform `g` of trivial character over `K' = ℚ_ℓ(ιL(α_n))`, read in `ℚ̄_ℓ`) from
the row `CarayolRefold.CarayolThmAFrob` (a representation over the completion `K_{f,λ}` of the
coefficient field at a place `λ ∣ ℓ`).

Route, for `g`, `ℓ`, embeddings `ιC : ℚ̄ → ℂ`, `ιL : ℚ̄ → ℚ̄_ℓ` and `ιC(α_n) = a_n(g)`:

1. the coefficient field `K_f = ℚ(a_n(g))` is Tau Ceti's `CoefficientField g`
   (`coeffField_eq_coefficientField`; `a_0 = 0`), so it is a number field (Tau Ceti's
   `numberField_CoefficientField`, weight `2`): this is the row's instance argument;
2. `τ = ιL ∘ ιC⁻¹ : K_f → ℚ̄_ℓ` sends `a_n(g)` to `ιL(α_n)`; the place
   `λ = {x ∈ 𝓞_{K_f} : ‖τ x‖ < 1}` contains `ℓ`, and `τ` extends to a continuous embedding
   `e : K_{f,λ} → ℚ̄_ℓ` whose image is the closure of `τ(K_f)` (package L6);
3. that image is exactly `K' = Kprime ⊥ ιL α`: it lies in the complete field `ℚ_ℓ(τ(K_f))`, which
   lies in `K'`; conversely it is a field containing `ℚ_ℓ` (density of `ℚ`) and every `ιL(α_n)`;
4. `ρ' = e ∘ ρ` has entries in `K'`; irreducibility over `K_{f,λ}` becomes irreducibility over
   `K' = e(K_{f,λ})`; the inertia and Frobenius-trace clauses transport along `e`; the local
   conductor is unchanged, because the dimension of a space of fixed vectors of `2 × 2` matrices
   does not change under an embedding of the coefficient field (`finrank_invariants_map`).

The row's determinant clause is not used. The file also gives `isIntegral_of_eq_coeffN`: an
algebraic `a` with `ιC(a) = a_n(g)` is an algebraic integer (Tau Ceti's
`Newform.isIntegral_qExpansion_coeff`, along the injective `ιC`).
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankV1

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane NumberField IsDedekindDomain Module

namespace CarayolAsm

/-! ## Extension of scalars of a `2`-dimensional representation -/

section MapGL

variable {G : Type*} [Monoid G]

/-- `ψ` read through a ring map `φ` on the matrix entries. -/
abbrev mapGL {k k' : Type*} [CommRing k] [CommRing k'] (φ : k →+* k') (ψ : G →* GL (Fin 2) k) :
    G →* GL (Fin 2) k' :=
  (Units.map (φ.mapMatrix : Matrix (Fin 2) (Fin 2) k →+*
    Matrix (Fin 2) (Fin 2) k').toMonoidHom).comp ψ

theorem coe_mapGL {k k' : Type*} [CommRing k] [CommRing k'] (φ : k →+* k')
    (ψ : G →* GL (Fin 2) k) (σ : G) :
    ((mapGL φ ψ σ : GL (Fin 2) k') : Matrix (Fin 2) (Fin 2) k') =
      (ψ σ : Matrix (Fin 2) (Fin 2) k).map φ :=
  rfl

theorem map_eq_one_iff {k k' : Type*} [Field k] [Field k'] (φ : k →+* k')
    (M : Matrix (Fin 2) (Fin 2) k) : M.map φ = 1 ↔ M = 1 := by
  constructor
  · intro h
    apply Matrix.map_injective φ.injective
    show M.map φ = (1 : Matrix (Fin 2) (Fin 2) k).map φ
    rw [h, Matrix.map_one φ (map_zero φ) (map_one φ)]
  · intro h
    rw [h, Matrix.map_one φ (map_zero φ) (map_one φ)]

end MapGL

/-- `ψ : G_ℚ → GL₂(A)` with entries extended along a continuous `φ : A → ℚ̄_ℓ`. -/
def mapRep {ℓ : ℕ} [Fact ℓ.Prime] {A : Type*} [CommRing A] [TopologicalSpace A]
    (φ : A →+* PadicAlgCl ℓ) (hφ : Continuous φ) (ψ : GQ →* GL (Fin 2) A) (hψ : Continuous ψ) :
    GaloisRep ℓ 2 where
  toHom := mapGL φ ψ
  continuous_toHom := (Units.continuous_map (continuous_id.matrix_map hφ)).comp hψ

theorem mapRep_mat {ℓ : ℕ} [Fact ℓ.Prime] {A : Type*} [CommRing A] [TopologicalSpace A]
    (φ : A →+* PadicAlgCl ℓ) (hφ : Continuous φ) (ψ : GQ →* GL (Fin 2) A) (hψ : Continuous ψ)
    (σ : GQ) : (mapRep φ hφ ψ hψ).mat σ = (ψ σ : Matrix (Fin 2) (Fin 2) A).map φ :=
  rfl

theorem mapRep_restrictLocal {ℓ : ℕ} [Fact ℓ.Prime] {A : Type*} [CommRing A]
    [TopologicalSpace A] (φ : A →+* PadicAlgCl ℓ) (hφ : Continuous φ) (ψ : GQ →* GL (Fin 2) A)
    (hψ : Continuous ψ) (p : ℕ) [Fact p.Prime] :
    (mapRep φ hφ ψ hψ).restrictLocal p = mapGL φ (ψ.comp (decomp p)) :=
  rfl

/-! ## Fixed vectors under an embedding of the coefficient field -/

section Invariants

variable {p : ℕ} [Fact p.Prime]

theorem mem_invariants_iff {k : Type*} [Field k] {ψ : GQp p →* GL (Fin 2) k}
    {S : Set (GQp p)} {v : Fin 2 → k} :
    v ∈ invariants ψ S ↔ ∀ σ ∈ S, (ψ σ : Matrix (Fin 2) (Fin 2) k).mulVec v = v :=
  Iff.rfl

theorem invariants_eq_top_iff {k : Type*} [Field k] (ψ : GQp p →* GL (Fin 2) k)
    (S : Set (GQp p)) : invariants ψ S = ⊤ ↔ ∀ σ ∈ S, (ψ σ : Matrix (Fin 2) (Fin 2) k) = 1 := by
  constructor
  · intro h σ hσ
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv : v ∈ invariants ψ S := by rw [h]; exact Submodule.mem_top
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.one_mulVec]
    exact (mem_invariants_iff.mp hv) σ hσ
  · intro h
    rw [eq_top_iff]
    intro v _
    exact mem_invariants_iff.mpr fun σ hσ => by rw [h σ hσ, Matrix.one_mulVec]

theorem map_mem_invariants {k k' : Type*} [Field k] [Field k'] (φ : k →+* k')
    (ψ : GQp p →* GL (Fin 2) k) (S : Set (GQp p)) {v : Fin 2 → k} (hv : v ∈ invariants ψ S) :
    (φ ∘ v) ∈ invariants (mapGL φ ψ) S := by
  refine mem_invariants_iff.mpr fun σ hσ => ?_
  funext i
  rw [coe_mapGL, ← RingHom.map_mulVec, (mem_invariants_iff.mp hv) σ hσ]
  rfl

/-- A nonzero vector of `k'²` fixed by the matrices `φ(ψ(σ))`, `σ ∈ S`, gives a nonzero vector
of `k²` fixed by the `ψ(σ)`: if some `ψ(σ₀) − 1` has a nonzero row `(b₀, b₁)`, every fixed
vector is a multiple of `(−b₁, b₀)`. -/
theorem invariants_ne_bot_of_map {k k' : Type*} [Field k] [Field k'] (φ : k →+* k')
    (ψ : GQp p →* GL (Fin 2) k) (S : Set (GQp p)) (h : invariants (mapGL φ ψ) S ≠ ⊥) :
    invariants ψ S ≠ ⊥ := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  by_cases hall : ∀ σ ∈ S, (ψ σ : Matrix (Fin 2) (Fin 2) k) = 1
  · rw [(invariants_eq_top_iff ψ S).mpr hall]
    exact top_ne_bot
  push Not at hall
  obtain ⟨σ₀, hσ₀, hne⟩ := hall
  set B : Matrix (Fin 2) (Fin 2) k := (ψ σ₀ : Matrix (Fin 2) (Fin 2) k) - 1 with hBdef
  have hB : B ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨i, hi⟩ : ∃ i, B i 0 ≠ 0 ∨ B i 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hB
    ext a b
    fin_cases b
    · exact (hcon a).1
    · exact (hcon a).2
  set u : Fin 2 → k := ![-(B i 1), B i 0] with hudef
  have hu0 : u ≠ 0 := by
    intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [hudef, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      neg_eq_zero] at h0 h1
    rcases hi with h | h
    · exact h h1
    · exact h h0
  have hwB : ∀ σ ∈ S, ((ψ σ : Matrix (Fin 2) (Fin 2) k).map φ).mulVec w = w :=
    fun σ hσ => (mem_invariants_iff.mp hw) σ hσ
  have hrow : φ (B i 0) * w 0 + φ (B i 1) * w 1 = 0 := by
    have h1 := congrFun (hwB σ₀ hσ₀) i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply] at h1
    have hB0 : φ (B i 0) = φ ((ψ σ₀ : Matrix (Fin 2) (Fin 2) k) i 0) - φ ((1 : Matrix
        (Fin 2) (Fin 2) k) i 0) := by rw [hBdef, Matrix.sub_apply, map_sub]
    have hB1 : φ (B i 1) = φ ((ψ σ₀ : Matrix (Fin 2) (Fin 2) k) i 1) - φ ((1 : Matrix
        (Fin 2) (Fin 2) k) i 1) := by rw [hBdef, Matrix.sub_apply, map_sub]
    rw [hB0, hB1]
    fin_cases i <;> simp [Matrix.one_apply] at h1 ⊢ <;> linear_combination h1
  obtain ⟨c, hc0, hc⟩ : ∃ c : k', c ≠ 0 ∧ w = c • (φ ∘ u) := by
    by_cases hb0 : φ (B i 0) = 0
    · have hb1 : φ (B i 1) ≠ 0 := by
        intro hb1
        rcases hi with h | h
        · exact h ((map_eq_zero φ).mp hb0)
        · exact h ((map_eq_zero φ).mp hb1)
      have hw1 : w 1 = 0 := by
        rw [hb0, zero_mul, zero_add] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left hb1
      refine ⟨-(w 0) / φ (B i 1), ?_, ?_⟩
      · intro h
        have hw0' : w 0 = 0 := by
          rw [div_eq_zero_iff, neg_eq_zero] at h
          exact h.resolve_right hb1
        apply hw0
        funext j
        fin_cases j
        · exact hw0'
        · exact hw1
      · funext j
        fin_cases j
        · simp [hudef]
          field_simp
        · simp [hudef, hb0, hw1]
    · refine ⟨w 1 / φ (B i 0), ?_, ?_⟩
      · intro h
        have hw1 : w 1 = 0 := (div_eq_zero_iff.mp h).resolve_right hb0
        have hw0' : w 0 = 0 := by
          rw [hw1, mul_zero, add_zero] at hrow
          exact (mul_eq_zero.mp hrow).resolve_left hb0
        apply hw0
        funext j
        fin_cases j
        · exact hw0'
        · exact hw1
      · funext j
        fin_cases j
        · simp [hudef]
          field_simp
          linear_combination hrow
        · simp [hudef]
          field_simp
  refine fun hbot => hu0 ?_
  have hu : u ∈ invariants ψ S := by
    refine mem_invariants_iff.mpr fun σ hσ => ?_
    have h1 := hwB σ hσ
    rw [hc, Matrix.mulVec_smul] at h1
    have h2 : ((ψ σ : Matrix (Fin 2) (Fin 2) k).map φ).mulVec (φ ∘ u) = φ ∘ u :=
      smul_right_injective _ hc0 h1
    funext j
    apply φ.injective
    have h3 := congrFun h2 j
    rw [← RingHom.map_mulVec] at h3
    exact h3
  rw [hbot] at hu
  exact (Submodule.mem_bot k).mp hu

theorem finrank_eq_two_iff {k : Type*} [Field k] (W : Submodule k (Fin 2 → k)) :
    finrank k W = 2 ↔ W = ⊤ :=
  ⟨fun h => Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun]),
    fun h => by rw [h, finrank_top, Module.finrank_fin_fun]⟩

theorem finrank_le_two {k : Type*} [Field k] (W : Submodule k (Fin 2 → k)) :
    finrank k W ≤ 2 :=
  (Submodule.finrank_le W).trans (Module.finrank_fin_fun k).le

/-- The dimension of the space of vectors fixed by `ψ(S)` does not change when the entries are
read through a field embedding `φ`. -/
theorem finrank_invariants_map {k k' : Type*} [Field k] [Field k'] (φ : k →+* k')
    (ψ : GQp p →* GL (Fin 2) k) (S : Set (GQp p)) :
    finrank k' (invariants (mapGL φ ψ) S) = finrank k (invariants ψ S) := by
  have hT : invariants ψ S = ⊤ ↔ invariants (mapGL φ ψ) S = ⊤ := by
    rw [invariants_eq_top_iff, invariants_eq_top_iff]
    refine forall₂_congr fun σ _ => ?_
    rw [coe_mapGL, map_eq_one_iff]
  have hB : invariants ψ S = ⊥ ↔ invariants (mapGL φ ψ) S = ⊥ := by
    constructor
    · intro h
      by_contra h'
      exact invariants_ne_bot_of_map φ ψ S h' h
    · intro h
      by_contra h'
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h'
      have hm := map_mem_invariants φ ψ S hv
      rw [h] at hm
      apply hv0
      funext j
      apply φ.injective
      simpa using congrFun ((Submodule.mem_bot k').mp hm) j
  have hd := finrank_le_two (invariants ψ S)
  have hd' := finrank_le_two (invariants (mapGL φ ψ) S)
  rcases (by omega : finrank k (invariants ψ S) = 0 ∨ finrank k (invariants ψ S) = 1 ∨
      finrank k (invariants ψ S) = 2) with h | h | h
  · rw [h, Submodule.finrank_eq_zero]
    exact hB.mp (Submodule.finrank_eq_zero.mp h)
  · have hn0 : finrank k' (invariants (mapGL φ ψ) S) ≠ 0 := fun h' => by
      have := Submodule.finrank_eq_zero.mpr (hB.mpr (Submodule.finrank_eq_zero.mp h'))
      omega
    have hn2 : finrank k' (invariants (mapGL φ ψ) S) ≠ 2 := fun h' => by
      have := (finrank_eq_two_iff _).mpr (hT.mpr ((finrank_eq_two_iff _).mp h'))
      omega
    omega
  · rw [h]
    exact (finrank_eq_two_iff _).mpr (hT.mp ((finrank_eq_two_iff _).mp h))

theorem codimInv_map {k k' : Type*} [Field k] [Field k'] (φ : k →+* k')
    (ψ : GQp p →* GL (Fin 2) k) (S : Set (GQp p)) :
    codimInv (mapGL φ ψ) S = codimInv ψ S := by
  unfold codimInv
  rw [finrank_invariants_map]

end Invariants

/-! ## Irreducibility over the image of the coefficient field -/

/-- Irreducibility over `A` gives irreducibility over a subfield `L` of `B` with `φ(A) = L`:
a common eigenvector with entries in `L` pulls back to `A²`, and its line would be stable. -/
theorem irreducible_map {A B : Type*} [Field A] [Field B] (φ : A →+* B) (L : Subfield B)
    (hφL : ∀ x, φ x ∈ L) (hL : ∀ y ∈ L, ∃ x, φ x = y) (ψ : GQ →* GL (Fin 2) A)
    (hirr : ∀ W : Submodule A (Fin 2 → A),
      (∀ σ : GQ, ∀ v ∈ W, (ψ σ : Matrix (Fin 2) (Fin 2) A).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (w : Fin 2 → B) (hw : w ≠ 0) (hwL : ∀ i, w i ∈ L) :
    ∃ σ : GQ, ∀ c : B, ((ψ σ : Matrix (Fin 2) (Fin 2) A).map φ).mulVec w ≠ c • w := by
  by_contra hcon
  push Not at hcon
  choose w₀ hw₀ using fun i => hL (w i) (hwL i)
  have hw₀' : φ ∘ w₀ = w := funext hw₀
  have hw₀ne : w₀ ≠ 0 := by
    intro h
    apply hw
    rw [← hw₀', h]
    funext i
    simp
  obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hstab : ∀ σ : GQ, ∃ c₀ : A, (ψ σ : Matrix (Fin 2) (Fin 2) A).mulVec w₀ = c₀ • w₀ := by
    intro σ
    obtain ⟨c, hc⟩ := hcon σ
    have hcL : c ∈ L := by
      have h1 : ((ψ σ : Matrix (Fin 2) (Fin 2) A).map φ).mulVec w i₀ = c * w i₀ := by
        rw [hc]
        rfl
      have h2 : ((ψ σ : Matrix (Fin 2) (Fin 2) A).map φ).mulVec w i₀ ∈ L := by
        rw [← hw₀', ← RingHom.map_mulVec]
        exact hφL _
      have h3 : c = ((ψ σ : Matrix (Fin 2) (Fin 2) A).map φ).mulVec w i₀ / w i₀ := by
        rw [h1]
        field_simp
      rw [h3]
      exact div_mem h2 (hwL i₀)
    obtain ⟨c₀, rfl⟩ := hL c hcL
    refine ⟨c₀, funext fun i => φ.injective ?_⟩
    rw [RingHom.map_mulVec, hw₀', hc]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    rw [← hw₀ i]
  have hW : ∀ σ : GQ, ∀ v ∈ (A ∙ w₀), (ψ σ : Matrix (Fin 2) (Fin 2) A).mulVec v ∈ (A ∙ w₀) := by
    intro σ v hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨c₀, hc₀⟩ := hstab σ
    rw [Matrix.mulVec_smul, hc₀, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨a * c₀, rfl⟩
  rcases hirr _ hW with h | h
  · apply hw₀ne
    have : w₀ ∈ (A ∙ w₀) := Submodule.mem_span_singleton_self w₀
    rw [h] at this
    exact (Submodule.mem_bot A).mp this
  · have h1 := finrank_span_singleton (K := A) hw₀ne
    rw [h, finrank_top, Module.finrank_fin_fun] at h1
    omega

/-- `ℚ_ℓ` lies in the closure of the image of a field of characteristic zero in `ℚ̄_ℓ`
(density of `ℚ` in `ℚ_ℓ`). -/
theorem algebraMap_mem_closure_range {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [Field K] [CharZero K]
    (τ : K →+* PadicAlgCl ℓ) (c : ℚ_[ℓ]) :
    algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c ∈ closure (Set.range τ) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr⟩ := Padic.rat_dense ℓ c hε
  refine ⟨τ (r : K), ⟨(r : K), rfl⟩, ?_⟩
  rw [map_ratCast, dist_eq_norm, ← map_ratCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) r, ← map_sub,
    PadicAlgCl.norm_extends]
  exact hr

/-! ## The coefficient field of a newform -/

section CoeffField

variable {M : ℕ} [NeZero M]

/-- The coefficient field of the row (`ℚ(a_n(g) : n ≥ 0)`) is Tau Ceti's coefficient field
(`ℚ(a_n(g) : n ≥ 1)`): `a_0(g) = 0`. -/
theorem coeffField_eq_coefficientField (g : Newform M 2) :
    DSCoeffExt.coeffField (g.toCuspForm : CF M 2) = TauCeti.CoefficientField g := by
  apply le_antisymm
  · show IntermediateField.adjoin ℚ _ ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : (qExpansion 1 g.toCuspForm).coeff 0 = 0 :=
        CuspFormClass.qExpansion_coeff_zero g.toCuspForm one_pos
          (TauCeti.one_mem_strictPeriods_Gamma1_map M)
      show (qExpansion 1 g.toCuspForm).coeff 0 ∈ TauCeti.CoefficientField g
      rw [h0]
      exact zero_mem _
    · exact TauCeti.coeff_mem_CoefficientField g ⟨n, hn⟩
  · rw [TauCeti.CoefficientField_le_iff]
    intro n
    exact DSCoeffExt.coeff_mem_coeffField _ (n : ℕ)

/-- **The row's instance argument.** The coefficient field of a newform of weight two is a
number field (Tau Ceti's `numberField_CoefficientField`). -/
theorem numberField_coeffField (g : Newform M 2) :
    NumberField (DSCoeffExt.coeffField (g.toCuspForm : CF M 2)) := by
  rw [coeffField_eq_coefficientField g]
  exact TauCeti.numberField_CoefficientField g le_rfl

/-- **Integrality adapter.** If `ιC(a) = a_n(g)` for a newform `g` of weight two, then `a` is an
algebraic integer: `a_n(g)` is one (Tau Ceti), and `ιC` is injective. -/
theorem isIntegral_of_eq_coeffN (g : Newform M 2) (ιC : Qbar →ₐ[ℚ] ℂ) {a : Qbar} {n : ℕ}
    (ha : ιC a = coeffN g n) : IsIntegral ℤ a := by
  have h : IsIntegral ℤ (coeffN g n) := g.isIntegral_qExpansion_coeff (by norm_num) n
  rw [← ha] at h
  exact (isIntegral_algHom_iff ιC.toRingHom.toIntAlgHom ιC.toRingHom.injective).mp h

variable (ιC : Qbar →ₐ[ℚ] ℂ) {ℓ : ℕ} [Fact ℓ.Prime] (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ)

/-- `τ = ιL ∘ ιC⁻¹` sends `a_n(g)` to `ιL(α_n)`. -/
theorem emb_coeffN (g : Newform M 2)
    [NumberField (DSCoeffExt.coeffField (g.toCuspForm : CF M 2))] {α : ℕ → Qbar}
    (hα : ∀ n, ιC (α n) = coeffN g n) (n : ℕ) :
    DSCoeffExt.emb ιC (DSCoeffExt.coeffField (g.toCuspForm : CF M 2)) ιL
      ⟨coeffN g n, DSCoeffExt.coeff_mem_coeffField _ n⟩ = ιL (α n) := by
  rw [DSCoeffExt.emb_apply,
    DSCoeffExt.pre_eq ιC _ (x := ⟨coeffN g n, DSCoeffExt.coeff_mem_coeffField _ n⟩) (hα n)]

/-- `τ(K_f) ⊆ K' = Kprime ⊥ ιL α`: the preimage of `K'` is a subfield of `K_f` containing the
generators `a_n(g)`. -/
theorem emb_mem_Kprime (g : Newform M 2)
    [NumberField (DSCoeffExt.coeffField (g.toCuspForm : CF M 2))] {α : ℕ → Qbar}
    (hα : ∀ n, ιC (α n) = coeffN g n) (x : DSCoeffExt.coeffField (g.toCuspForm : CF M 2)) :
    DSCoeffExt.emb ιC (DSCoeffExt.coeffField (g.toCuspForm : CF M 2)) ιL x ∈ Kprime ⊥ ιL α := by
  let K := DSCoeffExt.coeffField (g.toCuspForm : CF M 2)
  let τ : K →+* PadicAlgCl ℓ := DSCoeffExt.emb ιC K ιL
  let S : IntermediateField ℚ K := ((Kprime ⊥ ιL α).toSubfield.comap τ).toIntermediateField
    (fun q => by
      rw [Subfield.mem_comap, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
      exact SubfieldClass.ratCast_mem _ q)
  have hle : K ≤ S.map K.val := by
    show IntermediateField.adjoin ℚ _ ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_map]
    refine ⟨⟨coeffN g n, DSCoeffExt.coeff_mem_coeffField _ n⟩, ?_, rfl⟩
    exact (congrArg (· ∈ Kprime ⊥ ιL α) (emb_coeffN ιC ιL g hα n)).mpr
      (IntermediateField.subset_adjoin _ _ (Or.inr ⟨n, rfl⟩))
  have h1 := hle x.2
  rw [IntermediateField.mem_map] at h1
  obtain ⟨y, hy, hyx⟩ := h1
  have hxy : y = x := Subtype.ext hyx
  rw [← hxy]
  exact hy

end CoeffField

end CarayolAsm

open CarayolAsm in
/-- **`CarayolAbstract` holds**, from the row `carayolThmAFrob`. The row's representation over
the completion `K_{f,λ}` of the coefficient field at `λ = {‖τ x‖ < 1}` (`τ = ιL ∘ ιC⁻¹`), read in
`ℚ̄_ℓ` through the continuous embedding of package L6, is a Carayol representation over
`K' = Kprime ⊥ ιL α`, which is the image of `K_{f,λ}`. -/
theorem carayolAbstract_holds (hCar : CarayolRefold.CarayolThmAFrob) : CarayolAbstract := by
  intro M _ g ℓ _ ιC ιL α β _ hα _
  have hNF : NumberField (DSCoeffExt.coeffField (g.toCuspForm : CF M 2)) :=
    numberField_coeffField g
  let K := DSCoeffExt.coeffField (g.toCuspForm : CF M 2)
  let τ : K →+* PadicAlgCl ℓ := DSCoeffExt.emb ιC K ιL
  obtain ⟨ρ, hρc, hirr, hatt, hcond⟩ :=
    hCar M g ℓ (L6.embPlace τ) (L6.natCast_mem_embIdeal τ)
  -- the image of `K_{f,λ}` is `K'`
  have hcoe : ∀ x : K, L6.emb τ (algebraMap K ((L6.embPlace τ).adicCompletion K) x) = τ x :=
    fun x => L6.emb_coe τ x
  have hInto : ∀ z, L6.emb τ z ∈ Kprime ⊥ ιL α := by
    have htgt : L6.target τ ≤ Kprime ⊥ ιL α := by
      show IntermediateField.adjoin ℚ_[ℓ] {τ (L6.gen K)} ≤ _
      rw [IntermediateField.adjoin_simple_le_iff]
      exact emb_mem_Kprime ιC ιL g hα (L6.gen K)
    have hcl : IsClosed (L6.target τ : Set (PadicAlgCl ℓ)) := by
      have := L6.completeSpace_target τ
      exact (completeSpace_coe_iff_isComplete.mp this).isClosed
    intro z
    have h1 : L6.emb τ z ∈ closure (Set.range τ) := by
      rw [← L6.range_emb τ]
      exact ⟨z, rfl⟩
    have h2 : closure (Set.range τ) ⊆ L6.target τ :=
      closure_minimal (fun _ ⟨y, hy⟩ => hy ▸ L6.mem_target τ y) hcl
    exact htgt (h2 h1)
  have hOnto : ∀ y ∈ Kprime ⊥ ιL α, ∃ z, L6.emb τ z = y := by
    have hQ : ∀ c : ℚ_[ℓ], algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c ∈ (L6.emb τ).fieldRange := by
      intro c
      rw [RingHom.mem_fieldRange]
      have h := algebraMap_mem_closure_range τ c
      rw [← L6.range_emb τ] at h
      exact h
    let T : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := (L6.emb τ).fieldRange.toIntermediateField hQ
    have hle : Kprime ⊥ ιL α ≤ T := by
      show IntermediateField.adjoin ℚ_[ℓ] _ ≤ _
      rw [IntermediateField.adjoin_le_iff]
      rintro y (hy | ⟨n, rfl⟩)
      · rw [SetLike.mem_coe, IntermediateField.mem_bot] at hy
        obtain ⟨c, rfl⟩ := hy
        exact hQ c
      · show ιL (α n) ∈ (L6.emb τ).fieldRange
        rw [RingHom.mem_fieldRange]
        refine ⟨algebraMap K ((L6.embPlace τ).adicCompletion K)
          ⟨coeffN g n, DSCoeffExt.coeff_mem_coeffField _ n⟩, ?_⟩
        exact (hcoe _).trans (emb_coeffN ιC ιL g hα n)
    intro y hy
    have h := hle hy
    exact RingHom.mem_fieldRange.mp h
  refine ⟨mapRep (L6.emb τ) (L6.continuous_emb τ) ρ hρc, ?_⟩
  unfold IsCarayolRep
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- entries in `K'`
    intro σ i j
    rw [mapRep_mat, Matrix.map_apply]
    exact hInto _
  · -- irreducible over `K'`
    intro w hw hwL
    obtain ⟨σ, hσ⟩ := irreducible_map (L6.emb τ) (Kprime ⊥ ιL α).toSubfield hInto hOnto ρ hirr
      w hw hwL
    exact ⟨σ, fun c => by rw [mapRep_mat]; exact hσ c⟩
  · -- unramified at `p ∤ Mℓ`, trace `ιL(α_p)` at Frobenius
    intro p hp hpN
    obtain ⟨hun, htr⟩ := hatt p hp hpN
    refine ⟨?_, fun v σ hv hσ => ?_⟩
    · intro v hv σ hσ
      show Units.map _ (ρ ((σ : v.decompositionSubgroup ℚ) : GQ)) = 1
      rw [hun v hv σ hσ, map_one]
    · rw [mapRep_mat, Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply, ← map_add,
        ← Matrix.trace_fin_two, (htr v σ hv hσ).1]
      exact (hcoe _).trans (emb_coeffN ιC ιL g hα p)
  · -- local conductor `v_p(M)` at `p ≠ ℓ`
    intro p _ hpℓ
    unfold localCond
    rw [mapRep_restrictLocal]
    simp only [codimInv_map]
    exact hcond p hpℓ

end ZInQ.Manuscript.PoleS12.HRankV1
