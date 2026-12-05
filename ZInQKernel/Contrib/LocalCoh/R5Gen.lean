import ZInQKernel.Contrib.LocalCoh.R4

/-!
# Generic R5 assembly (lane C)

* `explicitH1AbsEquiv_coeff`, `h1ChainG`, `h1ChainG_smul`: the degree-one chain
  `H¹(G_F, M) ≃ A_i ⊗ H¹(G_F^{TC}, T)` from the dictionary and R3, `A_i`-compatible.
* `coordAdd_lTensor`, `kerBaseChangeEquiv`: `A ⊗ ker f ≃ₗ[A] ker(1 ⊗ f)` (`A` free over `ℤ/n`,
  `n`-torsion groups), by coordinates.
* `tensorQuotEquivA`: `A ⊗ (H ⧸ N) ≃ₗ[A] (A ⊗ H) ⧸ (A ⊗ N)`.
* **`exists_quot_equiv_ker`** (PROVED): from an `A_i`-compatible `L ≃ H¹(G_F, M)`, a submodule
  `Kim ⊆ L` carried to `A_i ⊗ Kum` by the chain, `φ` carried to `1 ⊗ f` by the dictionary and an
  additive `H¹(G_F^{TC}, T) ⧸ Kum ≃ ker f`: `L ⧸ Kim ≃ₗ[A_i] ker φ`.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open NumberField IsDedekindDomain TensorProduct TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)

section Naturality1

variable {F : Type} [Field F] {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  {N : Type} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction (AbsoluteGaloisGroup F) N] [ContinuousSMul (AbsoluteGaloisGroup F) N]

/-- **`explicitH1AbsEquiv` commutes with coefficient maps.** PROVED. -/
theorem explicitH1AbsEquiv_coeff (e : M ≃+ N)
    (he : ∀ (σ : Field.absoluteGaloisGroup F) (m : M),
      e (σ • m) = absoluteGaloisGroupRestrictEquiv F σ • e m)
    (f : M →+[Field.absoluteGaloisGroup F] M) (g : N →+[AbsoluteGaloisGroup F] N)
    (hfg : ∀ m, e (f m) = g (e m)) (x : H1 (Field.absoluteGaloisGroup F) M) :
    explicitH1AbsEquiv e he (explicitCoeff1 _ M f continuous_of_discreteTopology x) =
      explicitCoeff1 _ N g continuous_of_discreteTopology (explicitH1AbsEquiv e he x) := by
  have hρ : ∀ (k : AbsoluteGaloisGroup F) (n : M),
      e ((absoluteGaloisGroupRestrictEquiv F).symm k • n) = k • e n := fun k n => by
    rw [he, ContinuousMulEquiv.apply_symm_apply]
  have h1 := explicitMap1_comp (Field.absoluteGaloisGroup F) M (Field.absoluteGaloisGroup F) M
    (ContinuousMonoidHom.id _) (f : M →+ M) continuous_of_discreteTopology
    (fun g m => f.map_smul g m) (AbsoluteGaloisGroup F) N
    ((absoluteGaloisGroupRestrictEquiv F).symm : AbsoluteGaloisGroup F →ₜ* Field.absoluteGaloisGroup F)
    e.toAddMonoidHom continuous_of_discreteTopology hρ
  have h2 := explicitMap1_comp (Field.absoluteGaloisGroup F) M (AbsoluteGaloisGroup F) N
    ((absoluteGaloisGroupRestrictEquiv F).symm : AbsoluteGaloisGroup F →ₜ* Field.absoluteGaloisGroup F)
    e.toAddMonoidHom continuous_of_discreteTopology hρ (AbsoluteGaloisGroup F) N
    (ContinuousMonoidHom.id _) (g : N →+ N) continuous_of_discreteTopology
    (fun k n => g.map_smul k n)
  simp only [explicitH1AbsEquiv, explicitMap1Equiv_apply, explicitCoeff1_eq_explicitMap1]
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← h1, ← h2]
  congr 2
  ext m
  exact hfg m

end Naturality1

section Chain1

variable {F : Type} [Field F] (i : ℕ)
  {T : Type} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
  [DistribMulAction (AbsoluteGaloisGroup F) T] [ContinuousSMul (AbsoluteGaloisGroup F) T]
  (hT : ∀ t : T, (2 ^ i) • t = 0)
  {M : Type} [AddCommGroup M] [Module (Acoef i) M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) (Acoef i) M]
  (e : M ≃ₗ[Acoef i] Acoef i ⊗[ℤ] T)
  (he : ∀ (σ : Field.absoluteGaloisGroup F) (m : M),
    e (σ • m) = ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct (Acoef i) T
      (absoluteGaloisGroupRestrictEquiv F σ) (e m))

include hT he in
/-- **The `H¹` chain** `H¹(G_F, M) ≃ A_i ⊗ H¹(G_F^{TC}, T)` (the dictionary and R3). -/
def h1ChainG : H1 (Field.absoluteGaloisGroup F) M ≃+ Acoef i ⊗[ℤ] H1 (AbsoluteGaloisGroup F) T :=
  haveI : NeZero (2 ^ i) := ⟨pow_ne_zero _ two_ne_zero⟩
  haveI := hasOpenStabilizers_of_discrete (G := AbsoluteGaloisGroup F) T
  (explicitH1AbsEquiv (dictCoefG (F := F) i e) (dictCoefG_smul i e he)).trans
    (coefH1Equiv (acoefBasis i) _ hT)

/-- **The `H¹` chain is `A_i`-linear.** PROVED. -/
theorem h1ChainG_smul (a : Acoef i) (x : H1 (Field.absoluteGaloisGroup F) M) :
    h1ChainG i hT e he (explicitCoeff1 _ M (smulHom a) continuous_of_discreteTopology x) =
      a • h1ChainG i hT e he x := by
  have : NeZero (2 ^ i) := ⟨pow_ne_zero _ two_ne_zero⟩
  have := hasOpenStabilizers_of_discrete (G := AbsoluteGaloisGroup F) T
  simp only [h1ChainG, AddEquiv.trans_apply]
  rw [explicitH1AbsEquiv_coeff (dictCoefG (F := F) i e) (dictCoefG_smul i e he)
    (smulHom a) (smulHom a) (dictCoefG_smul_coef i e a), coefH1Equiv_smul]

omit [SMulCommClass (Field.absoluteGaloisGroup F) (Acoef i) M] in
/-- **The chain on cocycle classes**: if `e(z(ρ⁻¹τ)) = 1 ⊗ w(τ)` for all `τ`, then
`[z] ↦ 1 ⊗ [w]`. PROVED. -/
theorem h1ChainG_H1pi_eq_tmul (z : Z1 (Field.absoluteGaloisGroup F) M)
    (w : Z1 (AbsoluteGaloisGroup F) T)
    (hzw : ∀ τ : AbsoluteGaloisGroup F,
      e ((z : Field.absoluteGaloisGroup F → M) ((absoluteGaloisGroupRestrictEquiv F).symm τ)) =
        (1 : Acoef i) ⊗ₜ (w : AbsoluteGaloisGroup F → T) τ) :
    h1ChainG i hT e he (H1pi _ _ z) = (1 : Acoef i) ⊗ₜ H1pi _ _ w := by
  have : NeZero (2 ^ i) := ⟨pow_ne_zero _ two_ne_zero⟩
  have := hasOpenStabilizers_of_discrete (G := AbsoluteGaloisGroup F) T
  rw [h1ChainG, AddEquiv.trans_apply, ← AddEquiv.eq_symm_apply, coefH1Equiv_symm_tmul]
  erw [explicitMap1Equiv_apply, explicitMap1_mk, explicitCoeff1_mk]
  congr 1
  apply Subtype.ext
  funext τ
  erw [cocyclesMap1_apply, cocyclesMap1_apply]
  exact congrArg (CoefMod.equiv (Acoef i) (1 : AbsoluteGaloisGroup F →* (Acoef i)ˣ) T) (hzw τ)

end Chain1

section Flat

variable {n : ℕ} [NeZero n] {A : Type} [CommRing A] [Module (ZMod n) A]
  {ι : Type} [Fintype ι] (b : Module.Basis ι (ZMod n) A)
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (hX : ∀ x : X, n • x = 0)
  (hY : ∀ y : Y, n • y = 0)

omit [Fintype ι] in
/-- Coordinates are natural. PROVED. -/
theorem coordAdd_lTensor (g : X →+ Y) (l : ι) (y : A ⊗[ℤ] X) :
    coordAdd b hY l (LinearMap.lTensor A g.toIntLinearMap y) = g (coordAdd b hX l y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.lTensor_tmul, coordAdd_tmul, coordAdd_tmul, AddMonoidHom.coe_toIntLinearMap,
      map_nsmul]
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]

include hX in
/-- A tensor vanishes iff its coordinates do. PROVED. -/
theorem eq_zero_of_coordAdd (y : A ⊗[ℤ] X) (h : ∀ l, coordAdd b hX l y = 0) : y = 0 := by
  rw [← sum_tmul_coordAdd b hX y]
  simp [h]

variable (A) in
/-- **`A ⊗ ker f ≃ₗ[A] ker(1 ⊗ f)`** for `A` free over `ℤ/n` and `n`-torsion groups. -/
def kerBaseChangeEquiv (f : X →+ Y) :
    A ⊗[ℤ] f.ker ≃ₗ[A] LinearMap.ker (LinearMap.baseChange A f.toIntLinearMap) := by
  have hK : ∀ k : f.ker, n • k = 0 := fun k => Subtype.ext (by simp [hX k])
  have hinj : Function.Injective (LinearMap.baseChange A f.ker.subtype.toIntLinearMap) := by
    intro y y' hyy
    rw [← sub_eq_zero]
    apply eq_zero_of_coordAdd b hK
    intro l
    have h := congrArg (coordAdd b hX l) hyy
    rw [LinearMap.baseChange_eq_lTensor, coordAdd_lTensor b hK hX, coordAdd_lTensor b hK hX] at h
    rw [map_sub, Subtype.ext h, sub_self]
  refine (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ ?_)
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨z, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have : f.toIntLinearMap ∘ₗ f.ker.subtype.toIntLinearMap = 0 := by
      ext k; exact k.2
    rw [this, LinearMap.baseChange_zero, LinearMap.zero_apply]
  · intro hy
    have hl : ∀ l, coordAdd b hX l y ∈ f.ker := fun l => by
      rw [AddMonoidHom.mem_ker, ← coordAdd_lTensor b hX hY, ← LinearMap.baseChange_eq_lTensor, hy,
        map_zero]
    refine ⟨∑ l, b l ⊗ₜ[ℤ] (⟨coordAdd b hX l y, hl l⟩ : f.ker), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← sum_tmul_coordAdd b hX y]
    rfl

end Flat

section QuotInt

variable {H : Type} [AddCommGroup H] (K : AddSubgroup H)

/-- The quotient by a subgroup and by the corresponding `ℤ`-submodule. -/
def quotIntEquiv : (H ⧸ AddSubgroup.toIntSubmodule K) ≃+ H ⧸ K where
  toFun := (AddSubgroup.toIntSubmodule K).liftQ (QuotientAddGroup.mk' K).toIntLinearMap
    (fun x hx => by
      rw [LinearMap.mem_ker]
      exact (QuotientAddGroup.eq_zero_iff x).mpr hx)
  invFun := QuotientAddGroup.lift K (AddSubgroup.toIntSubmodule K).mkQ.toAddMonoidHom
    (fun x hx => by
      change Submodule.Quotient.mk x = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx)
  left_inv y := by
    induction y using Submodule.Quotient.induction_on with
    | _ x => rfl
  right_inv y := by
    induction y using QuotientAddGroup.induction_on with
    | _ x => rfl
  map_add' x y := map_add _ x y

variable (A : Type) [CommRing A] (N : Submodule ℤ H)

/-- The additive right-exactness iso, onto the `A`-submodule `A ⊗ N`. -/
def tensorQuotAdd : A ⊗[ℤ] (H ⧸ N) ≃+
    (A ⊗[ℤ] H) ⧸ LinearMap.range (LinearMap.baseChange A N.subtype) :=
  (TensorProduct.tensorQuotientEquiv A N).toAddEquiv.trans
    (QuotientAddGroup.quotientAddEquivOfEq (by ext y; rfl))

theorem tensorQuotAdd_tmul (b : A) (t : H) :
    tensorQuotAdd A N (b ⊗ₜ Submodule.Quotient.mk t) = Submodule.Quotient.mk (b ⊗ₜ t) := rfl

/-- **`A ⊗ (H ⧸ N) ≃ₗ[A] (A ⊗ H) ⧸ (A ⊗ N)`.** -/
def tensorQuotEquivA : A ⊗[ℤ] (H ⧸ N) ≃ₗ[A]
    (A ⊗[ℤ] H) ⧸ LinearMap.range (LinearMap.baseChange A N.subtype) :=
  (tensorQuotAdd A N).toLinearEquiv (fun c x => by
    induction x using TensorProduct.inductionOn with
    | tmul a y =>
      induction y using Submodule.Quotient.induction_on with
      | _ t =>
        rw [TensorProduct.smul_tmul', tensorQuotAdd_tmul, tensorQuotAdd_tmul,
          ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul']
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add])

end QuotInt

section Assembly

variable {F : Type} [Field F] (i : ℕ)
  {T : Type} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
  [DistribMulAction (AbsoluteGaloisGroup F) T] [ContinuousSMul (AbsoluteGaloisGroup F) T]
  (hT : ∀ t : T, (2 ^ i) • t = 0)
  {M : Type} [AddCommGroup M] [Module (Acoef i) M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) (Acoef i) M]
  (e : M ≃ₗ[Acoef i] Acoef i ⊗[ℤ] T)
  (he : ∀ (σ : Field.absoluteGaloisGroup F) (m : M),
    e (σ • m) = ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct (Acoef i) T
      (absoluteGaloisGroupRestrictEquiv F σ) (e m))

include hT he in
/-- **Generic R5 assembly**: `L ⧸ Kim ≃ₗ[A_i] ker φ`. PROVED. -/
theorem exists_quot_equiv_ker {L : Type} [AddCommGroup L] [Module (Acoef i) L]
    (lam : L ≃+ H1 (Field.absoluteGaloisGroup F) M)
    (hlam : ∀ (a : Acoef i) x, lam (a • x) =
      explicitCoeff1 _ M (smulHom a) continuous_of_discreteTopology (lam x))
    (Kim : Submodule (Acoef i) L) (Kum : AddSubgroup (H1 (AbsoluteGaloisGroup F) T))
    (hKim : ∀ x, x ∈ Kim ↔ h1ChainG i hT e he (lam x) ∈
      LinearMap.range (LinearMap.baseChange (Acoef i) Kum.subtype.toIntLinearMap))
    (f : T →+ T) (φ : M →ₗ[Acoef i] M)
    (hφ : ∀ x, e (φ x) = LinearMap.lTensor (Acoef i) f.toIntLinearMap (e x))
    (c : H1 (AbsoluteGaloisGroup F) T ⧸ Kum ≃+ f.ker) :
    Nonempty ((L ⧸ Kim) ≃ₗ[Acoef i] LinearMap.ker φ) := by
  have : NeZero (2 ^ i) := ⟨pow_ne_zero _ two_ne_zero⟩
  let Ψ : L ≃ₗ[Acoef i] Acoef i ⊗[ℤ] H1 (AbsoluteGaloisGroup F) T :=
    (lam.trans (h1ChainG i hT e he)).toLinearEquiv (fun a x => by
      rw [AddEquiv.trans_apply, AddEquiv.trans_apply, hlam, h1ChainG_smul])
  let R := LinearMap.range (LinearMap.baseChange (Acoef i) Kum.subtype.toIntLinearMap)
  have hR : Kim.map Ψ.toLinearMap = R := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hKim x).mp hx
    · intro hy
      refine ⟨Ψ.symm y, (hKim _).mpr ?_, Ψ.apply_symm_apply y⟩
      change Ψ (Ψ.symm y) ∈ R
      rw [Ψ.apply_symm_apply]
      exact hy
  let e1 : (L ⧸ Kim) ≃ₗ[Acoef i] (Acoef i ⊗[ℤ] H1 (AbsoluteGaloisGroup F) T) ⧸ R :=
    Submodule.Quotient.equiv Kim R Ψ hR
  let N := AddSubgroup.toIntSubmodule Kum
  let e2 := tensorQuotEquivA (Acoef i) N
  let c' : (H1 (AbsoluteGaloisGroup F) T ⧸ N) ≃+ f.ker := (quotIntEquiv Kum).trans c
  let e3 : Acoef i ⊗[ℤ] (H1 (AbsoluteGaloisGroup F) T ⧸ N) ≃ₗ[Acoef i] Acoef i ⊗[ℤ] f.ker :=
    LinearEquiv.baseChange ℤ (Acoef i) _ _ c'.toIntLinearEquiv
  let e4 := kerBaseChangeEquiv (Acoef i) (acoefBasis i) hT hT f
  have h5 : (LinearMap.ker (LinearMap.baseChange (Acoef i) f.toIntLinearMap)).map
      e.symm.toLinearMap = LinearMap.ker φ := by
    ext x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, LinearMap.mem_ker, LinearMap.mem_ker,
      LinearMap.baseChange_eq_lTensor, ← hφ, LinearEquiv.map_eq_zero_iff]
  let e5 := LinearEquiv.ofSubmodules e.symm _ _ h5
  exact ⟨e1.trans (e2.symm.trans (e3.trans (e4.trans e5)))⟩

include hT he in
/-- **A spanned condition in coordinates**: if `Kim` is spanned by classes carried by the chain to
`1 ⊗ κ(P)`, then `x ∈ Kim ↔ chain(x) ∈ A_i ⊗ range κ`. PROVED. -/
theorem mem_iff_of_span {L : Type} [AddCommGroup L] [Module (Acoef i) L]
    (lam : L ≃+ H1 (Field.absoluteGaloisGroup F) M)
    (hlam : ∀ (a : Acoef i) x, lam (a • x) =
      explicitCoeff1 _ M (smulHom a) continuous_of_discreteTopology (lam x))
    {Pt : Type} [AddCommGroup Pt] (κ : Pt →+ H1 (AbsoluteGaloisGroup F) T) (aK : Pt → L)
    (Kim : Submodule (Acoef i) L) (hKim : Kim = Submodule.span (Acoef i) (Set.range aK))
    (haK : ∀ P, h1ChainG i hT e he (lam (aK P)) = (1 : Acoef i) ⊗ₜ κ P) (x : L) :
    x ∈ Kim ↔ h1ChainG i hT e he (lam x) ∈
      LinearMap.range (LinearMap.baseChange (Acoef i) κ.range.subtype.toIntLinearMap) := by
  let Ψ : L ≃ₗ[Acoef i] Acoef i ⊗[ℤ] H1 (AbsoluteGaloisGroup F) T :=
    (lam.trans (h1ChainG i hT e he)).toLinearEquiv (fun a x => by
      rw [AddEquiv.trans_apply, AddEquiv.trans_apply, hlam, h1ChainG_smul])
  have hR : LinearMap.range (LinearMap.baseChange (Acoef i) κ.range.subtype.toIntLinearMap) =
      Submodule.span (Acoef i) (Set.range fun P => (1 : Acoef i) ⊗ₜ[ℤ] κ P) := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul a k =>
        obtain ⟨P, hP⟩ := k.2
        rw [LinearMap.baseChange_tmul]
        have : a ⊗ₜ[ℤ] (κ.range.subtype.toIntLinearMap k) = a • ((1 : Acoef i) ⊗ₜ[ℤ] κ P) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          congr 1
          exact hP.symm
        rw [this]
        exact Submodule.smul_mem _ a (Submodule.subset_span ⟨P, rfl⟩)
      | add z z' hz hz' => rw [map_add]; exact Submodule.add_mem _ hz hz'
    · rw [Submodule.span_le]
      rintro _ ⟨P, rfl⟩
      exact ⟨(1 : Acoef i) ⊗ₜ[ℤ] (⟨κ P, ⟨P, rfl⟩⟩ : κ.range), rfl⟩
  have hmap : Kim.map Ψ.toLinearMap =
      LinearMap.range (LinearMap.baseChange (Acoef i) κ.range.subtype.toIntLinearMap) := by
    rw [hR, hKim, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨P, rfl⟩, rfl⟩
      exact ⟨P, (haK P).symm⟩
    · rintro ⟨P, rfl⟩
      exact ⟨_, ⟨P, rfl⟩, haK P⟩
  rw [← hmap]
  change x ∈ Kim ↔ Ψ x ∈ Kim.map Ψ.toLinearMap
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

end Assembly

end ZInQ.Contrib.LocalCoh
