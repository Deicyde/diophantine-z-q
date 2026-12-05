import ZInQKernel.Contrib.LocalCoh.LocH

/-!
# R3: `A`-linear base change of explicit continuous cohomology (lane C)

Let `A` be a commutative ring with a basis `b` over `ℤ/n`, and `T` a discrete `G`-module killed by
`n`. The module `A ⊗_ℤ T` with `G` acting on the second factor (`CoefMod A 1 T`, the trivial
coefficient character) has explicit continuous cohomology
`Hʲ(G, A ⊗_ℤ T) ≅ A ⊗_ℤ Hʲ(G, T)` in degrees `j = 1, 2`, compatibly with `A`: multiplication by
`a ∈ A` on the coefficients (`explicitCoeff1 (smulHom a)`, `explicitCoeff2 (smulHom a)`) is
multiplication by `a` on the first factor. The isomorphism sends the class of a cocycle `c` to
`∑ₗ bₗ ⊗ [πₗ ∘ c]`, `πₗ` the `l`-th coordinate; its inverse sends `a ⊗ [c]` to `[a ⊗ c]`.

* `explicitCoeff1_finset_sum`, `explicitCoeff2_finset_sum` (PROVED): coefficient maps on explicit
  `H¹`, `H²` are additive in the map; `explicitCoeff1_congr`, `explicitCoeff2_congr` (PROVED).
* `coordAdd b hT l` (definition): the `l`-th coordinate `A ⊗_ℤ T → T`, `a ⊗ t ↦ (b.repr a l) · t`;
  `sum_tmul_coordAdd` (PROVED): `∑ₗ bₗ ⊗ πₗ y = y`; `coordHom`, `inclHom` (definitions): the
  coordinate and `t ↦ a ⊗ t` as equivariant maps.
* **`coefH1Equiv`**, **`coefH2Equiv`** (definitions): `H¹(G, A ⊗ T) ≃+ A ⊗ H¹(G, T)`,
  `H²(G, A ⊗ T) ≃+ A ⊗ H²(G, T)`; **`coefH1Equiv_smul`**, **`coefH2Equiv_smul`** (PROVED): the
  `A`-compatibility; `coefH1Equiv_symm_tmul`, `coefH2Equiv_symm_tmul` (PROVED): the inverse on
  pure tensors.
* `hasOpenStabilizers_of_discrete` (PROVED): the instance hypothesis of the coefficient module,
  discharged for a discrete continuous `G`-module (the trivial character's open kernel is main's
  `CoefModules.isOpenKer_one`).

Kinds: definitions and PROVED theorems. No arithmetic input.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open TensorProduct TauCeti.ContCohomology
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)

/-! ### Additivity of coefficient maps -/

section Additivity

variable {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction G N] [ContinuousSMul G N]

/-- **Coefficient maps on explicit `H¹` are additive in the map.** PROVED. -/
theorem explicitCoeff1_finset_sum {ι : Type} (s : Finset ι) (f : ι → (M →+[G] N))
    (h : M →+[G] N) (hh : ∀ m, h m = ∑ l ∈ s, f l m) (x : H1 G M) :
    explicitCoeff1 G M h continuous_of_discreteTopology x =
      ∑ l ∈ s, explicitCoeff1 G M (f l) continuous_of_discreteTopology x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    simp only [explicitCoeff1_mk]
    rw [← QuotientAddGroup.mk_sum]
    congr 1
    apply Subtype.ext
    funext g
    rw [AddSubgroup.val_finsetSum, Finset.sum_apply]
    exact hh _

/-- Coefficient maps on explicit `H¹` only depend on the map. PROVED. -/
theorem explicitCoeff1_congr (f f' : M →+[G] N) (hff : ∀ m, f m = f' m) (x : H1 G M) :
    explicitCoeff1 G M f continuous_of_discreteTopology x =
      explicitCoeff1 G M f' continuous_of_discreteTopology x := by
  obtain rfl : f = f' := DistribMulActionHom.ext hff
  rfl

variable [ContinuousMul G]

/-- **Coefficient maps on explicit `H²` are additive in the map.** PROVED. -/
theorem explicitCoeff2_finset_sum {ι : Type} (s : Finset ι) (f : ι → (M →+[G] N))
    (h : M →+[G] N) (hh : ∀ m, h m = ∑ l ∈ s, f l m) (x : H2 G M) :
    explicitCoeff2 G M h continuous_of_discreteTopology x =
      ∑ l ∈ s, explicitCoeff2 G M (f l) continuous_of_discreteTopology x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    simp only [explicitCoeff2_mk]
    rw [← QuotientAddGroup.mk_sum]
    congr 1
    apply Subtype.ext
    funext p
    rw [AddSubgroup.val_finsetSum, Finset.sum_apply]
    exact hh _

/-- Coefficient maps on explicit `H²` only depend on the map. PROVED. -/
theorem explicitCoeff2_congr (f f' : M →+[G] N) (hff : ∀ m, f m = f' m) (x : H2 G M) :
    explicitCoeff2 G M f continuous_of_discreteTopology x =
      explicitCoeff2 G M f' continuous_of_discreteTopology x := by
  obtain rfl : f = f' := DistribMulActionHom.ext hff
  rfl

end Additivity

/-! ### Coordinates of `A ⊗_ℤ T` -/

section Coordinates

variable {n : ℕ} {A : Type} [CommRing A] [Module (ZMod n) A]
  {ι : Type} (b : Module.Basis ι (ZMod n) A)
  {T : Type} [AddCommGroup T] (hT : ∀ t : T, n • t = 0)

include hT in
/-- On an `n`-torsion group, `k • t` only depends on `k` modulo `n`. -/
theorem nsmul_mod (k : ℕ) (t : T) : (k % n) • t = k • t := by
  conv_rhs => rw [← Nat.mod_add_div k n, add_nsmul, mul_nsmul, hT, nsmul_zero, add_zero]

include hT in
/-- `ZMod n` acts on an `n`-torsion group through `ZMod.val`, additively. -/
theorem val_add_nsmul [NeZero n] (x y : ZMod n) (t : T) :
    (x + y).val • t = x.val • t + y.val • t := by
  rw [ZMod.val_add, nsmul_mod hT, add_nsmul]

/-- The scalar `(b.repr a l).val`, as an additive map `A → End(T)`. -/
def coordScalar [NeZero n] (l : ι) : A →+ (T →+ T) where
  toFun a := (b.repr a l).val • AddMonoidHom.id T
  map_zero' := by simp
  map_add' a a' := by
    ext t
    simp only [map_add, Finsupp.add_apply, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
      AddMonoidHom.id_apply]
    exact val_add_nsmul hT _ _ t

/-- The `l`-th coordinate `A ⊗_ℤ T → T`, `a ⊗ t ↦ (b.repr a l) · t`. -/
def coordAdd [NeZero n] (l : ι) : A ⊗[ℤ] T →+ T :=
  TensorProduct.liftAddHom (coordScalar b hT l) fun z a t => by
    rw [map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul]

theorem coordAdd_tmul [NeZero n] (l : ι) (a : A) (t : T) :
    coordAdd b hT l (a ⊗ₜ t) = (b.repr a l).val • t := rfl

omit [Module (ZMod n) A] in
/-- `(r.val) • a = r • a` in a `ZMod n`-module. -/
theorem val_nsmul_eq_smul [NeZero n] [Module (ZMod n) A] (r : ZMod n) (a : A) : r.val • a = r • a := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val]

omit [Module (ZMod n) A] in
/-- `a ⊗ (k • x) = (k • a) ⊗ x`. -/
theorem tmul_nsmul_eq {X : Type} [AddCommGroup X] (a : A) (k : ℕ) (x : X) :
    a ⊗ₜ[ℤ] (k • x) = (k • a) ⊗ₜ[ℤ] x := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, TensorProduct.tmul_add, TensorProduct.add_tmul, ih]

/-- **Reconstruction from coordinates**: `∑ₗ bₗ ⊗ πₗ y = y`. PROVED. -/
theorem sum_tmul_coordAdd [NeZero n] [Fintype ι] (y : A ⊗[ℤ] T) :
    ∑ l, b l ⊗ₜ[ℤ] coordAdd b hT l y = y := by
  induction y using TensorProduct.inductionOn with
  | tmul a t =>
    simp only [coordAdd_tmul, tmul_nsmul_eq, val_nsmul_eq_smul]
    rw [← TensorProduct.sum_tmul, b.sum_repr]
  | add y y' hy hy' =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hy, hy']

end Coordinates

/-! ### The equivariant coordinates and inclusions -/

section Equivariant

variable {n : ℕ} [NeZero n] {A : Type} [CommRing A] [Module (ZMod n) A]
  {ι : Type} (b : Module.Basis ι (ZMod n) A)
  {G : Type} [Group G] {T : Type} [AddCommGroup T] [DistribMulAction G T]
  (hT : ∀ t : T, n • t = 0)

/-- The trivial character acts trivially on `A ⊗_ℤ T`'s first factor. -/
theorem coefMod_one_smul_tmul (g : G) (a : A) (t : T) :
    g • (CoefMod.equiv A (1 : G →* Aˣ) T (a ⊗ₜ t)) =
      CoefMod.equiv A (1 : G →* Aˣ) T (a ⊗ₜ (g • t)) := by
  rw [CoefMod.smul_tmul, MonoidHom.one_apply, Units.val_one, one_mul]

/-- The coordinates commute with the action. -/
theorem coordAdd_act (l : ι) (g : G) (y : A ⊗[ℤ] T) :
    coordAdd b hT l (((((1 : G →* Aˣ) g : Aˣ) : A)) • (ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct
      A T g y)) = g • coordAdd b hT l y := by
  rw [MonoidHom.one_apply, Units.val_one, one_smul]
  induction y using TensorProduct.inductionOn with
  | tmul a t =>
    rw [ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct_tmul, coordAdd_tmul, coordAdd_tmul,
      smul_comm]
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, smul_add]

/-- The `l`-th coordinate as an equivariant map `CoefMod A 1 T → T`. -/
def coordHom (l : ι) : CoefMod A (1 : G →* Aˣ) T →+[G] T :=
  { coordAdd b hT l with
    map_smul' := fun g y => by
      change coordAdd b hT l (CoefMod.act A (1 : G →* Aˣ) T g y) = g • coordAdd b hT l y
      rw [CoefMod.act_apply]
      exact coordAdd_act b hT l g y }

/-- The inclusion `t ↦ a ⊗ t`, an equivariant map `T → CoefMod A 1 T`. -/
def inclHom (a : A) : T →+[G] CoefMod A (1 : G →* Aˣ) T where
  toFun t := CoefMod.equiv A (1 : G →* Aˣ) T (a ⊗ₜ t)
  map_smul' g t := (coefMod_one_smul_tmul (A := A) g a t).symm
  map_zero' := TensorProduct.tmul_zero T a
  map_add' t t' := TensorProduct.tmul_add a t t'

omit [NeZero n] in
/-- `inclHom (a a') = a • inclHom a'`. -/
theorem inclHom_mul (a a' : A) (t : T) :
    inclHom (G := G) (a * a') t = a • inclHom (G := G) a' t := by
  change (a * a') ⊗ₜ[ℤ] t = a • (a' ⊗ₜ[ℤ] t)
  rw [TensorProduct.smul_tmul', smul_eq_mul]

end Equivariant

/-! ### Instances of the coefficient module -/

section Instances

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A discrete module with continuous action has open stabilizers. PROVED. -/
theorem hasOpenStabilizers_of_discrete [IsTopologicalGroup G] (T : Type) [AddCommGroup T]
    [DistribMulAction G T]
    [TopologicalSpace T] [DiscreteTopology T] [ContinuousSMul G T] : HasOpenStabilizers G T :=
  ⟨fun t => continuousSMul_iff_stabilizer_isOpen.mp inferInstance t⟩

end Instances

/-! ### The base change isomorphism -/

section BaseChange

variable {n : ℕ} [NeZero n] {A : Type} [CommRing A] [Module (ZMod n) A]
  {ι : Type} [Fintype ι] (b : Module.Basis ι (ZMod n) A)
  (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {T : Type} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
  [DistribMulAction G T] [ContinuousSMul G T] [HasOpenStabilizers G T] [IsOpenKer (1 : G →* Aˣ)]
  (hT : ∀ t : T, n • t = 0)

/-! #### Degree one -/

/-- **Degree one, forward**: `[c] ↦ ∑ₗ bₗ ⊗ [πₗ ∘ c]`. -/
def coefH1Fwd : H1 G (CoefMod A (1 : G →* Aˣ) T) →+ A ⊗[ℤ] H1 G T :=
  ∑ l, ((TensorProduct.mk ℤ A (H1 G T) (b l)).toAddMonoidHom).comp
    (explicitCoeff1 G _ (coordHom b hT l) continuous_of_discreteTopology)

/-- The coefficient map of `t ↦ a ⊗ t`, additive in `a`. -/
def inclH1 : A →+ (H1 G T →+ H1 G (CoefMod A (1 : G →* Aˣ) T)) where
  toFun a := explicitCoeff1 G T (inclHom (G := G) (T := T) a) continuous_of_discreteTopology
  map_zero' := by
    refine AddMonoidHom.ext fun x => ?_
    rw [AddMonoidHom.zero_apply,
      explicitCoeff1_finset_sum (∅ : Finset Unit) (fun _ => inclHom 0) (inclHom 0)]
    · rfl
    · intro t
      exact TensorProduct.zero_tmul A t
  map_add' a a' := by
    refine AddMonoidHom.ext fun x => ?_
    rw [AddMonoidHom.add_apply,
      explicitCoeff1_finset_sum Finset.univ (fun j : Fin 2 => inclHom (![a, a'] j))
        (inclHom (a + a'))]
    · rw [Fin.sum_univ_two]
      rfl
    · intro t
      rw [Fin.sum_univ_two]
      exact TensorProduct.add_tmul a a' t

/-- **Degree one, inverse**: `a ⊗ [c] ↦ [a ⊗ c]`. -/
def coefH1Inv : A ⊗[ℤ] H1 G T →+ H1 G (CoefMod A (1 : G →* Aˣ) T) :=
  TensorProduct.liftAddHom (inclH1 G (A := A) (T := T)) fun z a x => by
    rw [map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul]

theorem coefH1Inv_tmul (a : A) (x : H1 G T) :
    coefH1Inv G (A := A) (T := T) (a ⊗ₜ x) =
      explicitCoeff1 G T (inclHom (G := G) (T := T) a) continuous_of_discreteTopology x := rfl

theorem coefH1Inv_fwd (x : H1 G (CoefMod A (1 : G →* Aˣ) T)) :
    coefH1Inv G (A := A) (T := T) (coefH1Fwd b G hT x) = x := by
  simp only [coefH1Fwd, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, map_sum]
  have h1 : ∀ l, coefH1Inv G (A := A) (T := T)
      ((TensorProduct.mk ℤ A (H1 G T) (b l)).toAddMonoidHom
        (explicitCoeff1 G _ (coordHom b hT l) continuous_of_discreteTopology x)) =
      explicitCoeff1 G _ ((inclHom (b l)).comp (coordHom b hT l)) continuous_of_discreteTopology x := by
    intro l
    rw [explicitCoeff1_comp]
    rfl
  simp only [h1]
  rw [← explicitCoeff1_finset_sum Finset.univ _ (DistribMulActionHom.id G)]
  · exact congrArg (fun f => f x) (explicitCoeff1_id G _)
  · intro y
    exact (sum_tmul_coordAdd b hT y).symm

theorem coefH1Fwd_inv (z : A ⊗[ℤ] H1 G T) :
    coefH1Fwd b G hT (coefH1Inv G (A := A) (T := T) z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [coefH1Inv_tmul]
    simp only [coefH1Fwd, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply]
    have h1 : ∀ l, explicitCoeff1 G _ (coordHom b hT l) continuous_of_discreteTopology
        (explicitCoeff1 G T (inclHom (G := G) (T := T) a) continuous_of_discreteTopology x) =
        (b.repr a l).val • x := by
      intro l
      rw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
      exact explicitCoeff1_eq_nsmul G T _ _ (fun t => rfl) x
    simp only [h1, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, tmul_nsmul_eq,
      val_nsmul_eq_smul]
    rw [← TensorProduct.sum_tmul, b.sum_repr]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']

/-- **R3, degree one: `H¹(G, A ⊗_ℤ T) ≃+ A ⊗_ℤ H¹(G, T)`.** -/
def coefH1Equiv : H1 G (CoefMod A (1 : G →* Aˣ) T) ≃+ A ⊗[ℤ] H1 G T where
  toFun := coefH1Fwd b G hT
  invFun := coefH1Inv G
  left_inv := coefH1Inv_fwd b G hT
  right_inv := coefH1Fwd_inv b G hT
  map_add' := map_add _

theorem coefH1Equiv_symm_tmul (a : A) (x : H1 G T) :
    (coefH1Equiv b G hT).symm (a ⊗ₜ x) =
      explicitCoeff1 G T (inclHom (G := G) (T := T) a) continuous_of_discreteTopology x := rfl

theorem coefH1Inv_smul (a : A) (z : A ⊗[ℤ] H1 G T) :
    coefH1Inv G (A := A) (T := T) (a • z) =
      explicitCoeff1 G _ (smulHom a) continuous_of_discreteTopology (coefH1Inv G z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a' x =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, coefH1Inv_tmul, coefH1Inv_tmul,
      ← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
    exact explicitCoeff1_congr _ _ (fun t => inclHom_mul a a' t) x
  | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, map_add]

/-- **R3, degree one, `A`-compatibility**: multiplication by `a` on the coefficients is
multiplication by `a` on `A ⊗ H¹(G, T)`. PROVED. -/
theorem coefH1Equiv_smul (a : A) (x : H1 G (CoefMod A (1 : G →* Aˣ) T)) :
    coefH1Equiv b G hT (explicitCoeff1 G _ (smulHom a) continuous_of_discreteTopology x) =
      a • coefH1Equiv b G hT x := by
  obtain ⟨z, rfl⟩ : ∃ z, coefH1Inv G (A := A) (T := T) z = x :=
    ⟨coefH1Fwd b G hT x, coefH1Inv_fwd b G hT x⟩
  rw [← coefH1Inv_smul]
  exact (coefH1Fwd_inv b G hT _).trans (congrArg (a • ·) (coefH1Fwd_inv b G hT z).symm)

/-! #### Degree two -/

/-- **Degree two, forward**: `[c] ↦ ∑ₗ bₗ ⊗ [πₗ ∘ c]`. -/
def coefH2Fwd : H2 G (CoefMod A (1 : G →* Aˣ) T) →+ A ⊗[ℤ] H2 G T :=
  ∑ l, ((TensorProduct.mk ℤ A (H2 G T) (b l)).toAddMonoidHom).comp
    (explicitCoeff2 G _ (coordHom b hT l) continuous_of_discreteTopology)

/-- The degree-two coefficient map of `t ↦ a ⊗ t`, additive in `a`. -/
def inclH2 : A →+ (H2 G T →+ H2 G (CoefMod A (1 : G →* Aˣ) T)) where
  toFun a := explicitCoeff2 G T (inclHom (G := G) (T := T) a) continuous_of_discreteTopology
  map_zero' := by
    refine AddMonoidHom.ext fun x => ?_
    rw [AddMonoidHom.zero_apply,
      explicitCoeff2_finset_sum (∅ : Finset Unit) (fun _ => inclHom 0) (inclHom 0)]
    · rfl
    · intro t
      exact TensorProduct.zero_tmul A t
  map_add' a a' := by
    refine AddMonoidHom.ext fun x => ?_
    rw [AddMonoidHom.add_apply,
      explicitCoeff2_finset_sum Finset.univ (fun j : Fin 2 => inclHom (![a, a'] j))
        (inclHom (a + a'))]
    · rw [Fin.sum_univ_two]
      rfl
    · intro t
      rw [Fin.sum_univ_two]
      exact TensorProduct.add_tmul a a' t

/-- **Degree two, inverse**: `a ⊗ [c] ↦ [a ⊗ c]`. -/
def coefH2Inv : A ⊗[ℤ] H2 G T →+ H2 G (CoefMod A (1 : G →* Aˣ) T) :=
  TensorProduct.liftAddHom (inclH2 G (A := A) (T := T)) fun z a x => by
    rw [map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul]

theorem coefH2Inv_tmul (a : A) (x : H2 G T) :
    coefH2Inv G (A := A) (T := T) (a ⊗ₜ x) =
      explicitCoeff2 G T (inclHom (G := G) (T := T) a) continuous_of_discreteTopology x := rfl

theorem coefH2Inv_fwd (x : H2 G (CoefMod A (1 : G →* Aˣ) T)) :
    coefH2Inv G (A := A) (T := T) (coefH2Fwd b G hT x) = x := by
  simp only [coefH2Fwd, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, map_sum]
  have h1 : ∀ l, coefH2Inv G (A := A) (T := T)
      ((TensorProduct.mk ℤ A (H2 G T) (b l)).toAddMonoidHom
        (explicitCoeff2 G _ (coordHom b hT l) continuous_of_discreteTopology x)) =
      explicitCoeff2 G _ ((inclHom (b l)).comp (coordHom b hT l)) continuous_of_discreteTopology x := by
    intro l
    rw [explicitCoeff2_comp]
    rfl
  simp only [h1]
  rw [← explicitCoeff2_finset_sum Finset.univ _ (DistribMulActionHom.id G)]
  · exact congrArg (fun f => f x) (explicitCoeff2_id G _)
  · intro y
    exact (sum_tmul_coordAdd b hT y).symm

theorem coefH2Fwd_inv (z : A ⊗[ℤ] H2 G T) :
    coefH2Fwd b G hT (coefH2Inv G (A := A) (T := T) z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [coefH2Inv_tmul]
    simp only [coefH2Fwd, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply]
    have h1 : ∀ l, explicitCoeff2 G _ (coordHom b hT l) continuous_of_discreteTopology
        (explicitCoeff2 G T (inclHom (G := G) (T := T) a) continuous_of_discreteTopology x) =
        (b.repr a l).val • x := by
      intro l
      rw [← AddMonoidHom.comp_apply, ← explicitCoeff2_comp]
      exact explicitCoeff2_eq_nsmul G T _ _ (fun t => rfl) x
    simp only [h1, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, tmul_nsmul_eq,
      val_nsmul_eq_smul]
    rw [← TensorProduct.sum_tmul, b.sum_repr]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']

/-- **R3, degree two: `H²(G, A ⊗_ℤ T) ≃+ A ⊗_ℤ H²(G, T)`.** -/
def coefH2Equiv : H2 G (CoefMod A (1 : G →* Aˣ) T) ≃+ A ⊗[ℤ] H2 G T where
  toFun := coefH2Fwd b G hT
  invFun := coefH2Inv G
  left_inv := coefH2Inv_fwd b G hT
  right_inv := coefH2Fwd_inv b G hT
  map_add' := map_add _

theorem coefH2Equiv_symm_tmul (a : A) (x : H2 G T) :
    (coefH2Equiv b G hT).symm (a ⊗ₜ x) =
      explicitCoeff2 G T (inclHom (G := G) (T := T) a) continuous_of_discreteTopology x := rfl

theorem coefH2Inv_smul (a : A) (z : A ⊗[ℤ] H2 G T) :
    coefH2Inv G (A := A) (T := T) (a • z) =
      explicitCoeff2 G _ (smulHom a) continuous_of_discreteTopology (coefH2Inv G z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a' x =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, coefH2Inv_tmul, coefH2Inv_tmul,
      ← AddMonoidHom.comp_apply, ← explicitCoeff2_comp]
    exact explicitCoeff2_congr _ _ (fun t => inclHom_mul a a' t) x
  | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, map_add]

/-- **R3, degree two, `A`-compatibility.** PROVED. -/
theorem coefH2Equiv_smul (a : A) (x : H2 G (CoefMod A (1 : G →* Aˣ) T)) :
    coefH2Equiv b G hT (explicitCoeff2 G _ (smulHom a) continuous_of_discreteTopology x) =
      a • coefH2Equiv b G hT x := by
  obtain ⟨z, rfl⟩ : ∃ z, coefH2Inv G (A := A) (T := T) z = x :=
    ⟨coefH2Fwd b G hT x, coefH2Inv_fwd b G hT x⟩
  rw [← coefH2Inv_smul]
  exact (coefH2Fwd_inv b G hT _).trans (congrArg (a • ·) (coefH2Fwd_inv b G hT z).symm)

end BaseChange

/-! ### The coefficient ring of the calibration -/

open Polynomial in
/-- **The power basis of `A_i = (ℤ/2^i)[t]/t^i` over `ℤ/2^i`**: the instance of the basis `b` at the
calibration's coefficient ring. -/
def acoefBasis (i : ℕ) :
    Module.Basis (Fin ((X : (ZMod (2 ^ i))[X]) ^ i).natDegree) (ZMod (2 ^ i)) (Acoef i) :=
  (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ZMod (2 ^ i)) i)).basis

/-- A torsion subgroup `P[m]` is killed by `m` (the hypothesis `hT`). -/
theorem nsmul_torsionBy_eq_zero {P : Type} [AddCommGroup P] (m : ℕ)
    (t : AddSubgroup.torsionBy P (m : ℤ)) : m • t = 0 :=
  Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp t.2)

end ZInQ.Contrib.LocalCoh
