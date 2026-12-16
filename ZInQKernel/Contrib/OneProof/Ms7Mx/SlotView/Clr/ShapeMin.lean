import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeSmith

/-!
# clrIn-univ, chain-built transfer (γ): minimality of retained models

A retract `X ⇄ Y` (main's `GRetract`) onto a free model whose ranks are the residual cohomology
dimensions of `X` has residually zero differentials, i.e. all matrix entries in the maximal ideal:

* `finrank_subquotient` (PROVED): `dim (ker g / im f) + rk f + rk g = dim V` over a field;
* `finrank_subquotient_le` (PROVED): an induced surjection bounds subquotient dimensions;
* `finrank_residual_le` (PROVED): `dim Hⁿ(k ⊗ X) ≤ dim Hⁿ(k ⊗ Y)` for a retract `X ⇄ Y`;
* **`residualDiff_eq_zero_of_rank`** (PROVED): if `Yⁿ` is free of rank `dim Hⁿ(k ⊗ X)`, the residual
  differential out of `Yⁿ` vanishes;
* **`matIn_mem_maximalIdeal_of_rank`** (PROVED): hence the model matrix entries lie in `𝔪`;
* `aug_mem_map_maximalIdeal` (PROVED): the augmentation `FamRing s b → A_s` carries the maximal ideal
  into the image of the maximal ideal of `Λ`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Module IsLocalRing TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Manuscript.RC.Limits (GRetract residualDiff residualCohomologyAt subquotientOf StageA
  stageMap stageMap_surjective Lambda)
open ZInQ.Manuscript.RC.Wiring (matIn)

section Lin

variable {k : Type} [Field k] {U V W : Type} [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W]

/-- **Dimension of a subquotient.** PROVED. -/
theorem finrank_subquotient [FiniteDimensional k V] (f : U →ₗ[k] V) (g : V →ₗ[k] W)
    (hgf : ∀ u, g (f u) = 0) :
    finrank k (subquotientOf f g) + finrank k (LinearMap.range f) +
      finrank k (LinearMap.range g) = finrank k V := by
  have hle : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨u, rfl⟩
    exact hgf u
  have h1 := Submodule.finrank_quotient_add_finrank
    (Submodule.comap (LinearMap.ker g).subtype (LinearMap.range f))
  have h2 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker g
  show finrank k (LinearMap.ker g ⧸ Submodule.comap (LinearMap.ker g).subtype
    (LinearMap.range f)) + _ + _ = _
  omega

variable {U' V' W' : Type} [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V']
  [AddCommGroup W'] [Module k W']

/-- **An induced surjection bounds subquotient dimensions.** PROVED. -/
theorem finrank_subquotient_le [FiniteDimensional k V'] (f : U →ₗ[k] V) (g : V →ₗ[k] W)
    (f' : U' →ₗ[k] V') (g' : V' →ₗ[k] W') (φ : V' →ₗ[k] V)
    (hker : ∀ y, g' y = 0 → g (φ y) = 0)
    (hran : ∀ u, ∃ u₀, φ (f' u) = f u₀)
    (hsur : ∀ z, g z = 0 → ∃ y, g' y = 0 ∧ ∃ u, z - φ y = f u) :
    finrank k (subquotientOf f g) ≤ finrank k (subquotientOf f' g') := by
  let Φ : LinearMap.ker g' →ₗ[k] LinearMap.ker g :=
    φ.restrict (p := LinearMap.ker g') (q := LinearMap.ker g) fun y hy => hker y hy
  have hle : Submodule.comap (LinearMap.ker g').subtype (LinearMap.range f') ≤
      Submodule.comap Φ (Submodule.comap (LinearMap.ker g).subtype (LinearMap.range f)) := by
    rintro y ⟨u, hu⟩
    obtain ⟨u₀, hu₀⟩ := hran u
    exact ⟨u₀, by rw [← hu₀, hu]; rfl⟩
  let Q := Submodule.mapQ _ _ Φ hle
  have hQ : Function.Surjective Q := by
    intro c
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨y, hy, u, hu⟩ := hsur z.1 z.2
    refine ⟨Submodule.mkQ _ ⟨y, hy⟩, ?_⟩
    show Submodule.mkQ _ (Φ ⟨y, hy⟩) = Submodule.mkQ _ z
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-u, ?_⟩
    rw [map_neg, ← hu, neg_sub]
    rfl
  have h1 := LinearMap.finrank_range_le Q
  rw [LinearMap.range_eq_top.2 hQ, finrank_top] at h1
  exact h1

end Lin

section Model

variable {A : Type} [CommRing A] [IsLocalRing A] {X Y : GCx A}

omit [IsLocalRing A] in
/-- A chain map's components commute with the differential, as linear maps. PROVED. -/
theorem ghom_comm_lin {P Q : GCx A} (φ : GHom P Q) (a b : ℤ) (h : a + 1 = b) :
    φ.f b b rfl ∘ₗ P.d a b h = Q.d a b h ∘ₗ φ.f a a rfl :=
  LinearMap.ext fun x => ghom_comm φ a b h x

/-- Base change of a chain-map square. PROVED. -/
theorem residual_comm {P Q : GCx A} (φ : GHom P Q) (a b : ℤ) (h : a + 1 = b)
    (x : ResidueField A ⊗[A] P.X a) :
    (φ.f b b rfl).baseChange (ResidueField A) (residualDiff P a b h x) =
      residualDiff Q a b h ((φ.f a a rfl).baseChange (ResidueField A) x) := by
  have := congrArg (LinearMap.baseChange (ResidueField A)) (ghom_comm_lin φ a b h)
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at this
  exact LinearMap.congr_fun this x

/-- **The residual cohomology of a retract model bounds that of the complex.** PROVED. -/
theorem finrank_residual_le (R : GRetract X Y) (n : ℤ)
    [FiniteDimensional (ResidueField A) (ResidueField A ⊗[A] Y.X n)] :
    finrank (ResidueField A) (residualCohomologyAt X n) ≤
      finrank (ResidueField A) (residualCohomologyAt Y n) := by
  refine finrank_subquotient_le _ _ _ _ ((R.i.f n n rfl).baseChange (ResidueField A))
    (fun y hy => ?_) (fun u => ?_) (fun z hz => ?_)
  · rw [← residual_comm R.i n (n + 1) rfl, hy, map_zero]
  · exact ⟨(R.i.f (n - 1) (n - 1) rfl).baseChange (ResidueField A) u,
      (residual_comm R.i (n - 1) n (by omega) u)⟩
  · refine ⟨(R.p.f n n rfl).baseChange (ResidueField A) z, ?_,
      (R.h n (n - 1) (by omega)).baseChange (ResidueField A) z, ?_⟩
    · rw [← residual_comm R.p n (n + 1) rfl, hz, map_zero]
    · have hlin : LinearMap.id - R.i.f n n rfl ∘ₗ R.p.f n n rfl =
          X.d (n - 1) n (by omega) ∘ₗ R.h n (n - 1) (by omega) +
            R.h (n + 1) n rfl ∘ₗ X.d n (n + 1) rfl :=
        LinearMap.ext fun x => R.homotopy n x
      have hbc := congrArg (LinearMap.baseChange (ResidueField A)) hlin
      rw [LinearMap.baseChange_sub, LinearMap.baseChange_id, LinearMap.baseChange_comp,
        LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hbc
      have := LinearMap.congr_fun hbc z
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        LinearMap.add_apply] at this
      rw [this]
      have hz' : residualDiff X n (n + 1) rfl z = 0 := hz
      show _ + (R.h (n + 1) n rfl).baseChange (ResidueField A) (residualDiff X n (n + 1) rfl z) = _
      rw [hz', map_zero, add_zero]

/-- The residual base change of a free module of rank `ι`. Definition. -/
def residualFree {M : Type} [AddCommGroup M] [Module A M] {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : M ≃ₗ[A] (ι → A)) : ResidueField A ⊗[A] M ≃ₗ[ResidueField A] (ι → ResidueField A) :=
  (LinearEquiv.baseChange A (ResidueField A) M (ι → A) e).trans
    (TensorProduct.piScalarRight A (ResidueField A) (ResidueField A) ι)

/-- **Ranks equal to the residual dimensions force the residual differential to vanish.** PROVED. -/
theorem residualDiff_eq_zero_of_rank (R : GRetract X Y) (n : ℤ) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (e : Y.X n ≃ₗ[A] (ι → A))
    (hr : finrank (ResidueField A) (residualCohomologyAt X n) = Fintype.card ι) :
    residualDiff Y n (n + 1) rfl = 0 := by
  have hfd : FiniteDimensional (ResidueField A) (ResidueField A ⊗[A] Y.X n) :=
    LinearEquiv.finiteDimensional (residualFree e).symm
  have hdim : finrank (ResidueField A) (ResidueField A ⊗[A] Y.X n) = Fintype.card ι := by
    rw [(residualFree e).finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hle : finrank (ResidueField A) (residualCohomologyAt X n) ≤
      finrank (ResidueField A) (subquotientOf (residualDiff Y (n - 1) n (by omega))
        (residualDiff Y n (n + 1) rfl)) := finrank_residual_le R n
  have hsq := finrank_subquotient (residualDiff Y (n - 1) n (by omega))
    (residualDiff Y n (n + 1) rfl) (fun u => by
      have hdd : Y.d n (n + 1) rfl ∘ₗ Y.d (n - 1) n (by omega) = 0 :=
        LinearMap.ext fun x => Y.d_d (n - 1) n (n + 1) (by omega) rfl x
      have := congrArg (LinearMap.baseChange (ResidueField A)) hdd
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_zero] at this
      exact LinearMap.congr_fun this u)
  have h0 : finrank (ResidueField A) (LinearMap.range (residualDiff Y n (n + 1) rfl)) = 0 := by
    omega
  have hk := LinearMap.finrank_range_add_finrank_ker (residualDiff Y n (n + 1) rfl)
  have htop : LinearMap.ker (residualDiff Y n (n + 1) rfl) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  exact LinearMap.ker_eq_top.1 htop

/-- **The model matrix entries lie in the maximal ideal.** PROVED. -/
theorem matIn_mem_maximalIdeal_of_rank (R : GRetract X Y) (n : ℤ) {ι κ : Type} [Fintype ι]
    [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : Y.X n ≃ₗ[A] (ι → A)) (e' : Y.X (n + 1) ≃ₗ[A] (κ → A))
    (hr : finrank (ResidueField A) (residualCohomologyAt X n) = Fintype.card ι) (r : κ) (c : ι) :
    matIn e e' (Y.d n (n + 1) rfl) r c ∈ maximalIdeal A := by
  have h0 := residualDiff_eq_zero_of_rank R n e hr
  have h1 := LinearMap.congr_fun h0 ((1 : ResidueField A) ⊗ₜ[A] e.symm (Pi.single c 1))
  rw [LinearMap.zero_apply, LinearMap.baseChange_tmul] at h1
  have h2 := congrFun (congrArg (residualFree e') h1) r
  rw [map_zero] at h2
  simp only [residualFree, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul] at h2
  rw [← residue_eq_zero_iff]
  have h3 : (e' (Y.d n (n + 1) rfl (e.symm (Pi.single c 1)))) r • (1 : ResidueField A) = 0 := h2
  rw [Algebra.smul_def, mul_one] at h3
  show residue A (LinearMap.toMatrix' (e'.toLinearMap ∘ₗ Y.d n (n + 1) rfl ∘ₗ
    e.symm.toLinearMap) r c) = 0
  rw [LinearMap.toMatrix'_apply]
  exact h3

end Model

section Aug

open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing)

/-- **The augmentation carries the maximal ideal into the image of that of `Λ`.** PROVED. -/
theorem aug_mem_map_maximalIdeal {s b : ℕ} [NeZero s] (x : FamRing s b)
    (hx : x ∈ maximalIdeal (FamRing s b)) :
    augS b s (ZInQ.Contrib.OneProof.Ms2Retained.famToStageA s b x) ∈
      Ideal.map (stageMap s) (maximalIdeal Lambda) := by
  let f := (augS b s).comp (ZInQ.Contrib.OneProof.Ms2Retained.famToStageA s b)
  have hsurj : Function.Surjective f := fun y =>
    ⟨(ZInQ.Manuscript.RC.MsFamilySelmer.famRingEquiv s b).symm (MonoidAlgebra.single 1 y),
      by simp [f, augS]⟩
  have hmax : (Ideal.comap f (maximalIdeal (StageA s))).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hsurj
  have hx' : f x ∈ maximalIdeal (StageA s) := by
    have := IsLocalRing.eq_maximalIdeal (R := FamRing s b) hmax
    rw [← this] at hx
    exact hx
  obtain ⟨y, hy⟩ := stageMap_surjective s (f x)
  show f x ∈ _
  rw [← hy]
  refine Ideal.mem_map_of_mem _ ?_
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  rw [mem_maximalIdeal, mem_nonunits_iff, ← hy] at hx'
  exact hx' (hu.map _)

end Aug

section Retained

open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing)
open ZInQ.Manuscript.RC.Wiring (RetainedModel)

/-- **Stage minimality of a retained model**: if the model ranks are the residual dimensions, the
augmented model matrix entries lie in the image of the maximal ideal of `Λ`. PROVED. -/
theorem retained_aug_mem {s b : ℕ} [NeZero s] {X : GCx (FamRing s b)} {r : Fin 4 → ℕ}
    (RM : RetainedModel X (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3)))
    (hrk : ∀ j : Fin 4, finrank (ResidueField (FamRing s b))
      (residualCohomologyAt X ((j : ℕ) : ℤ)) = r j) :
    (∀ p q, augS b s (ZInQ.Contrib.OneProof.Ms2Retained.famToStageA s b
        (matIn RM.b.e0 RM.b.e1 (RM.Y.d 0 1 rfl) p q)) ∈
          Ideal.map (stageMap s) (maximalIdeal Lambda)) ∧
    (∀ p q, augS b s (ZInQ.Contrib.OneProof.Ms2Retained.famToStageA s b
        (matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 rfl) p q)) ∈
          Ideal.map (stageMap s) (maximalIdeal Lambda)) ∧
    (∀ p q, augS b s (ZInQ.Contrib.OneProof.Ms2Retained.famToStageA s b
        (matIn RM.b.e2 RM.b.e3 (RM.Y.d 2 3 rfl) p q)) ∈
          Ideal.map (stageMap s) (maximalIdeal Lambda)) := by
  refine ⟨fun p q => aug_mem_map_maximalIdeal _
      (matIn_mem_maximalIdeal_of_rank RM.R 0 RM.b.e0 RM.b.e1 ?_ p q),
    fun p q => aug_mem_map_maximalIdeal _
      (matIn_mem_maximalIdeal_of_rank RM.R 1 RM.b.e1 RM.b.e2 ?_ p q),
    fun p q => aug_mem_map_maximalIdeal _
      (matIn_mem_maximalIdeal_of_rank RM.R 2 RM.b.e2 RM.b.e3 ?_ p q)⟩
  · rw [Fintype.card_fin]; exact hrk 0
  · rw [Fintype.card_fin]; exact hrk 1
  · rw [Fintype.card_fin]; exact hrk 2

end Retained

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
