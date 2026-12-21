import Mathlib

/-!
# Counting lemmas for abelian groups

Used by `ZInQBridge/SelmerCount/Main.lean`; this file needs only Mathlib.

* `torsion_card_bounds`: the `2^n`-torsion of a group isomorphic to `(ℚ₂/ℤ₂)^r × F`, `F` finite, has between
  `2^(n r)` and `2^(n r) |F|` elements.
* `quotient_card_bounds`: for a finitely generated abelian group `A` of rank `r`, `A / 2^n A` has between
  `2^(n r)` and `2^(n r) |A_tors|` elements.
* `finite_two_power_torsion`: the `2`-power torsion of a finitely generated abelian group is finite.
* `le_of_forall_two_pow_le`, `rank_eq_one_of_bounds`: comparing the growth of two such counts in `n`.
-/

namespace ZInQ.Bridge

/-- `ℚ₂/ℤ₂`, the same term as `ZInQ.Manuscript.SelmerTwoPower.Q2Z2`, so that the two unfold to each other. -/
abbrev Q2Z2 : Type := ℚ_[2] ⧸ (PadicInt.subring 2).toAddSubgroup

/-! ### The `2^n`-torsion of `ℚ₂/ℤ₂` -/

/-- Two homomorphisms out of `G` with the same kernel, the second surjective: the range of the
first has the cardinality of the codomain of the second. -/
theorem card_range_eq_of_ker_eq {G H K : Type*} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup K] (φ : G →+ H) (ψ : G →+ K) (hψ : Function.Surjective ψ)
    (h : φ.ker = ψ.ker) : Nat.card φ.range = Nat.card K :=
  Nat.card_congr ((QuotientAddGroup.quotientKerEquivRange φ).symm.toEquiv.trans
    ((QuotientAddGroup.quotientAddEquivOfEq h).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ).toEquiv))

/-- The map `ℤ₂ → ℚ₂/ℤ₂`, `z ↦ [z / 2^n]`. -/
noncomputable def divPow (n : ℕ) : ℤ_[2] →+ Q2Z2 where
  toFun z := ((((2 : ℚ_[2]) ^ n)⁻¹ * (z : ℚ_[2]) : ℚ_[2]) : Q2Z2)
  map_zero' := by simp
  map_add' x y := by rw [PadicInt.coe_add, mul_add, QuotientAddGroup.mk_add]

theorem coe_two_padicInt : (((2 : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) = 2 := by
  rfl

theorem divPow_ker (n : ℕ) :
    (divPow n).ker = (PadicInt.toZModPow (p := 2) n).toAddMonoidHom.ker := by
  have h2 : ((2 : ℚ_[2]) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  ext z
  have hR : z ∈ (PadicInt.toZModPow (p := 2) n).toAddMonoidHom.ker ↔ ((2 : ℤ_[2]) ^ n) ∣ z := by
    rw [AddMonoidHom.mem_ker]
    show PadicInt.toZModPow n z = 0 ↔ _
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simp
  rw [hR, AddMonoidHom.mem_ker]
  show ((((2 : ℚ_[2]) ^ n)⁻¹ * (z : ℚ_[2]) : ℚ_[2]) : Q2Z2) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · intro h
    obtain ⟨c, hc⟩ : ∃ c : ℤ_[2], (c : ℚ_[2]) = ((2 : ℚ_[2]) ^ n)⁻¹ * (z : ℚ_[2]) :=
      ⟨⟨_, h⟩, rfl⟩
    have key : (z : ℚ_[2]) = (((2 : ℤ_[2]) ^ n * c : ℤ_[2]) : ℚ_[2]) := by
      rw [PadicInt.coe_mul, PadicInt.coe_pow, coe_two_padicInt, hc, mul_inv_cancel_left₀ h2]
    exact ⟨c, PadicInt.ext key⟩
  · rintro ⟨c, rfl⟩
    have hc : ((2 : ℚ_[2]) ^ n)⁻¹ * (((2 : ℤ_[2]) ^ n * c : ℤ_[2]) : ℚ_[2]) = c := by
      rw [PadicInt.coe_mul, PadicInt.coe_pow, coe_two_padicInt, inv_mul_cancel_left₀ h2]
    rw [hc]
    exact c.2

theorem two_pow_nsmul_eq_zero_iff_mem_range (n : ℕ) (x : Q2Z2) :
    2 ^ n • x = 0 ↔ x ∈ (divPow n).range := by
  have h2 : ((2 : ℚ_[2]) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  constructor
  · intro h
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h
    refine ⟨⟨2 ^ n • q, h⟩, ?_⟩
    show ((((2 : ℚ_[2]) ^ n)⁻¹ * (2 ^ n • q) : ℚ_[2]) : Q2Z2) = QuotientAddGroup.mk q
    rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ h2]
  · rintro ⟨z, hz⟩
    rw [← hz]
    show 2 ^ n • ((((2 : ℚ_[2]) ^ n)⁻¹ * (z : ℚ_[2]) : ℚ_[2]) : Q2Z2) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_inv_cancel_left₀ h2]
    exact z.2

/-- The `2^n`-torsion of `ℚ₂/ℤ₂` has exactly `2^n` elements. -/
theorem card_two_pow_torsion_Q2Z2 (n : ℕ) : Nat.card {x : Q2Z2 // 2 ^ n • x = 0} = 2 ^ n := by
  have h := card_range_eq_of_ker_eq (divPow n) (PadicInt.toZModPow (p := 2) n).toAddMonoidHom
    (ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) n)) (divPow_ker n)
  rw [Nat.card_zmod] at h
  exact (Nat.card_congr (Equiv.subtypeEquivRight (two_pow_nsmul_eq_zero_iff_mem_range n))).trans h

/-- If `M ≃+ (Fin r → Q2Z2) × F` with `F` finite, the `2^n`-torsion of `M` is finite with
between `2^(n*r)` and `2^(n*r) * |F|` elements. -/
theorem torsion_card_bounds {M F : Type*} [AddCommGroup M] [AddCommGroup F] [Finite F] {r : ℕ}
    (e : M ≃+ (Fin r → Q2Z2) × F) (n : ℕ) :
    Finite {x : M // 2 ^ n • x = 0} ∧
    2 ^ (n * r) ≤ Nat.card {x : M // 2 ^ n • x = 0} ∧
    Nat.card {x : M // 2 ^ n • x = 0} ≤ 2 ^ (n * r) * Nat.card F := by
  classical
  have hQ : Nat.card {q : Q2Z2 // 2 ^ n • q = 0} = 2 ^ n := card_two_pow_torsion_Q2Z2 n
  have : Finite {q : Q2Z2 // 2 ^ n • q = 0} :=
    Nat.finite_of_card_ne_zero (by rw [hQ]; positivity)
  have hiff : ∀ x : M, 2 ^ n • x = 0 ↔
      (∀ i, 2 ^ n • (e x).1 i = 0) ∧ 2 ^ n • (e x).2 = 0 := by
    intro x
    constructor
    · intro h
      have h2 : 2 ^ n • e x = 0 := by rw [← map_nsmul, h, map_zero]
      exact ⟨fun i => congrFun (congrArg Prod.fst h2) i, congrArg Prod.snd h2⟩
    · rintro ⟨h1, h2⟩
      apply e.injective
      rw [map_nsmul, map_zero]
      exact Prod.ext (funext fun i => h1 i) h2
  let E : {x : M // 2 ^ n • x = 0} ≃
      (Fin r → {q : Q2Z2 // 2 ^ n • q = 0}) × {f : F // 2 ^ n • f = 0} :=
    (e.toEquiv.subtypeEquiv
      (q := fun c : (Fin r → Q2Z2) × F => (∀ i, 2 ^ n • c.1 i = 0) ∧ 2 ^ n • c.2 = 0) hiff).trans
      ((Equiv.subtypeProdEquivProd (p := fun a : Fin r → Q2Z2 => ∀ i, 2 ^ n • a i = 0)
        (q := fun b : F => 2 ^ n • b = 0)).trans
        (Equiv.prodCongr (Equiv.subtypePiEquivPi (p := fun _ (b : Q2Z2) => 2 ^ n • b = 0))
          (Equiv.refl _)))
  have : Finite {x : M // 2 ^ n • x = 0} := Finite.of_equiv _ E.symm
  have hcard : Nat.card {x : M // 2 ^ n • x = 0} =
      2 ^ (n * r) * Nat.card {f : F // 2 ^ n • f = 0} := by
    rw [Nat.card_congr E, Nat.card_prod, Nat.card_fun, hQ, Nat.card_fin, pow_mul]
  have : Nonempty {f : F // 2 ^ n • f = 0} := ⟨⟨0, smul_zero _⟩⟩
  have hpos : 0 < Nat.card {f : F // 2 ^ n • f = 0} := Nat.card_pos
  have hle : Nat.card {f : F // 2 ^ n • f = 0} ≤ Nat.card F :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [hcard]; exact Nat.le_mul_of_pos_right _ hpos
  · rw [hcard]; exact Nat.mul_le_mul_left _ hle

/-! ### Finitely generated abelian groups -/

section fg

variable {A F : Type*} [AddCommGroup A] [AddCommGroup F] [Finite F] {r : ℕ}

theorem mem_torsion_iff_fst_eq_zero (e : A ≃+ (Fin r → ℤ) × F) (x : A) :
    x ∈ AddCommGroup.torsion A ↔ (e x).1 = 0 := by
  constructor
  · intro hx
    have hx' : IsOfFinAddOrder x := hx
    obtain ⟨k, hk, hkx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx'
    have h : k • e x = 0 := by rw [← map_nsmul, hkx, map_zero]
    funext i
    have hi : k • (e x).1 i = 0 := congrFun (congrArg Prod.fst h) i
    rw [nsmul_eq_mul] at hi
    rcases mul_eq_zero.mp hi with h0 | h0
    · exact absurd (by exact_mod_cast h0) hk.ne'
    · exact h0
  · intro h
    obtain ⟨k, hk, hk2⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite (e x).2)
    have : IsOfFinAddOrder x := by
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, e.injective ?_⟩
      rw [map_nsmul, map_zero]
      refine Prod.ext ?_ hk2
      show k • (e x).1 = 0
      rw [h, smul_zero]
    exact this

/-- The torsion subgroup of `ℤ^r × F` (`F` finite) is in bijection with `F`. -/
noncomputable def torsionEquiv (e : A ≃+ (Fin r → ℤ) × F) : AddCommGroup.torsion A ≃ F where
  toFun x := (e x.1).2
  invFun f := ⟨e.symm (0, f), (mem_torsion_iff_fst_eq_zero e _).mpr (by simp)⟩
  left_inv x := by
    apply Subtype.ext
    apply e.injective
    have := (mem_torsion_iff_fst_eq_zero e x.1).mp x.2
    simp only [AddEquiv.apply_symm_apply]
    exact Prod.ext this.symm rfl
  right_inv f := by simp

theorem finrank_eq_of_equiv [Module.Finite ℤ A] (e : A ≃+ (Fin r → ℤ) × F) :
    Module.finrank ℤ A = r := by
  let π : A →ₗ[ℤ] (Fin r → ℤ) :=
    ((AddMonoidHom.fst _ _).comp e.toAddMonoidHom).toIntLinearMap
  have hπ : ∀ x, π x = (e x).1 := fun x => rfl
  have hsurj : Function.Surjective π := fun c => ⟨e.symm (c, 0), by rw [hπ]; simp⟩
  have h1 := (LinearMap.ker π).finrank_quotient_add_finrank
  have h2 : Module.finrank ℤ (A ⧸ LinearMap.ker π) = r := by
    rw [(π.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_fin_fun]
  have h3 : Module.finrank ℤ (LinearMap.ker π) = 0 := by
    rw [Module.finrank_eq_zero_iff]
    intro x
    have hx : (x : A) ∈ AddCommGroup.torsion A :=
      (mem_torsion_iff_fst_eq_zero e _).mpr (by rw [← hπ]; exact LinearMap.mem_ker.mp x.2)
    have hx' : IsOfFinAddOrder (x : A) := hx
    obtain ⟨k, hk, hkx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx'
    exact ⟨(k : ℤ), by exact_mod_cast hk.ne', Subtype.ext (by simpa using hkx)⟩
  omega

theorem quotient_card_bounds_of_equiv (e : A ≃+ (Fin r → ℤ) × F) (n : ℕ) :
    Finite (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range) ∧
    2 ^ (n * r) ≤ Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range) ∧
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range) ≤ 2 ^ (n * r) * Nat.card F := by
  classical
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  -- a surjection `(ℤ/2^n)^r × F → A / 2^n A`
  let g : (Fin r → ZMod (2 ^ n)) × F → A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range :=
    fun cf => QuotientAddGroup.mk (e.symm (fun i => ((cf.1 i).val : ℤ), cf.2))
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hdiv : ∀ i, ((2 ^ n : ℕ) : ℤ) ∣
        (e x).1 i - ((((e x).1 i : ℤ) : ZMod (2 ^ n)).val : ℤ) := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    choose k hk using hdiv
    refine ⟨(fun i => (((e x).1 i : ℤ) : ZMod (2 ^ n)), (e x).2), ?_⟩
    show (QuotientAddGroup.mk _ : A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range) =
      QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq]
    refine AddMonoidHom.mem_range.mpr ⟨e.symm (k, 0), ?_⟩
    apply e.injective
    show e ((2 ^ n) • e.symm (k, 0)) = _
    rw [map_nsmul, map_add, map_neg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    refine Prod.ext (funext fun i => ?_) ?_
    · have := hk i
      simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_neg, Pi.smul_apply, Pi.add_apply,
        Pi.neg_apply, nsmul_eq_mul]
      push_cast at this ⊢
      linarith
    · simp
  -- a surjection `A / 2^n A → (ℤ/2^n)^r`
  let ψ : A →+ (Fin r → ZMod (2 ^ n)) :=
    { toFun := fun x i => (((e x).1 i : ℤ) : ZMod (2 ^ n))
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hψN : (nsmulAddMonoidHom (α := A) (2 ^ n)).range ≤ ψ.ker := by
    rintro _ ⟨y, rfl⟩
    rw [AddMonoidHom.mem_ker]
    ext i
    show (((e ((2 ^ n) • y)).1 i : ℤ) : ZMod (2 ^ n)) = 0
    rw [map_nsmul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨(e y).1 i, by simp⟩
  have hψ : Function.Surjective ψ := by
    intro c
    refine ⟨e.symm (fun i => ((c i).val : ℤ), 0), ?_⟩
    ext i
    show (((e (e.symm _)).1 i : ℤ) : ZMod (2 ^ n)) = c i
    rw [AddEquiv.apply_symm_apply]
    simp
  have : Finite (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range) := Finite.of_surjective g hg
  have hlow := Nat.card_le_card_of_surjective _
    (QuotientAddGroup.lift_surjective_of_surjective _ ψ hψ hψN)
  have hup := Nat.card_le_card_of_surjective g hg
  have hc : Nat.card (Fin r → ZMod (2 ^ n)) = 2 ^ (n * r) := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_mul]
  rw [hc] at hlow
  rw [Nat.card_prod, hc] at hup
  exact ⟨inferInstance, hlow, hup⟩

end fg

/-- For a finitely generated abelian group `A` of rank `r`, `A/2^n A` is finite with between
`2^(n*r)` and `2^(n*r) * |A_tors|` elements, where the torsion subgroup is finite. -/
theorem quotient_card_bounds {A : Type*} [AddCommGroup A] [AddGroup.FG A] (n : ℕ) :
    Finite (AddCommGroup.torsion A) ∧
    Finite (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range) ∧
    2 ^ (n * Module.finrank ℤ A) ≤ Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range) ∧
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (2 ^ n)).range)
      ≤ 2 ^ (n * Module.finrank ℤ A) * Nat.card (AddCommGroup.torsion A) := by
  classical
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨r, ι, _, p, hp, k, ⟨e0⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have : ∀ i, NeZero (p i ^ k i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite (DirectSum ι fun i => ZMod (p i ^ k i)) :=
    Finite.of_equiv _ (DFinsupp.equivFunOnFintype (ι := ι) (β := fun i => ZMod (p i ^ k i))).symm
  let e : A ≃+ (Fin r → ℤ) × (DirectSum ι fun i => ZMod (p i ^ k i)) :=
    e0.trans (AddEquiv.prodCongr (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv
      (AddEquiv.refl _))
  have hr : Module.finrank ℤ A = r := finrank_eq_of_equiv e
  have hT : Nat.card (AddCommGroup.torsion A) = Nat.card (DirectSum ι fun i => ZMod (p i ^ k i)) :=
    Nat.card_congr (torsionEquiv e)
  have : Finite (AddCommGroup.torsion A) := Finite.of_equiv _ (torsionEquiv e).symm
  obtain ⟨h1, h2, h3⟩ := quotient_card_bounds_of_equiv e n
  rw [hr, hT]
  exact ⟨inferInstance, h1, h2, h3⟩

/-- The `2`-power torsion points of a finitely generated abelian group form a finite set. -/
theorem finite_two_power_torsion {A : Type*} [AddCommGroup A] [AddGroup.FG A] :
    Finite {x : A // ∃ k : ℕ, 2 ^ k • x = 0} := by
  have : Finite (AddCommGroup.torsion A) := (quotient_card_bounds (A := A) 0).1
  exact Finite.of_injective
    (fun x : {x : A // ∃ k : ℕ, 2 ^ k • x = 0} => (⟨x.1, by
      obtain ⟨k, hk⟩ := x.2
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2 ^ k, by positivity, hk⟩⟩ :
        AddCommGroup.torsion A))
    (fun x y h => Subtype.ext (congrArg (fun t : AddCommGroup.torsion A => (t : A)) h))

/-! ### Growth comparisons -/

/-- If `2^(n r) ≤ C 2^(n s)` for every `n`, then `r ≤ s`. -/
theorem le_of_forall_two_pow_le {r s C : ℕ} (h : ∀ n : ℕ, 2 ^ (n * r) ≤ C * 2 ^ (n * s)) :
    r ≤ s := by
  by_contra hlt
  obtain ⟨d, rfl⟩ : ∃ d, r = s + (d + 1) := ⟨r - s - 1, by omega⟩
  have h2 : 2 ^ (C * (s + (d + 1))) = 2 ^ (C * s) * 2 ^ (C * (d + 1)) := by
    rw [← pow_add, mul_add]
  have h1 : 2 ^ (C * s) * 2 ^ (C * (d + 1)) ≤ 2 ^ (C * s) * C := by
    rw [← h2, mul_comm (2 ^ (C * s)) C]
    exact h C
  have h3 : 2 ^ (C * (d + 1)) ≤ C := Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos _)
  have h4 : C < 2 ^ C := by
    exact Nat.lt_two_pow_self
  have h5 : 2 ^ C ≤ 2 ^ (C * (d + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
  omega

/-- If a sequence `a n` is within constant factors of both `2^(n r)` and `2^n`, then `r = 1`. -/
theorem rank_eq_one_of_bounds {r C₁ C₂ : ℕ} (a : ℕ → ℕ)
    (h1 : ∀ n, 2 ^ (n * r) ≤ C₁ * a n) (h2 : ∀ n, a n ≤ C₂ * 2 ^ (n * r))
    (h3 : ∀ n, 2 ^ n ≤ C₂ * a n) (h4 : ∀ n, a n ≤ C₁ * 2 ^ n) : r = 1 := by
  have hle : r ≤ 1 := le_of_forall_two_pow_le (C := C₁ * C₁) (fun n => by
    calc 2 ^ (n * r) ≤ C₁ * a n := h1 n
      _ ≤ C₁ * (C₁ * 2 ^ n) := Nat.mul_le_mul_left _ (h4 n)
      _ = C₁ * C₁ * 2 ^ (n * 1) := by rw [mul_one, mul_assoc])
  have hge : 1 ≤ r := le_of_forall_two_pow_le (C := C₂ * C₂) (fun n => by
    calc 2 ^ (n * 1) = 2 ^ n := by rw [mul_one]
      _ ≤ C₂ * a n := h3 n
      _ ≤ C₂ * (C₂ * 2 ^ (n * r)) := Nat.mul_le_mul_left _ (h2 n)
      _ = C₂ * C₂ * 2 ^ (n * r) := by rw [mul_assoc])
  omega

end ZInQ.Bridge
