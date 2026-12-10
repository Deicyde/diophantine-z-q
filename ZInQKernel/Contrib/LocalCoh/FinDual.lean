import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Finite duality for a Frobenius-twisted perfect pairing (lane C, generic part of R4/R5)

Let `T` be a finite abelian group killed by `n`, with a pairing `w : T × T → ℤ/n` that is perfect
on the left (`t ↦ w t` is a bijection `T ≃ Hom(T, ℤ/n)`), and an automorphism `σ` of `T` with
`w (σ x) (σ y) = q · w x y` for a unit `q` of `ℤ/n` (the Weil pairing and an arithmetic Frobenius,
which acts on `μ_n` by `q`). Then

* `natCard_hom_zmod` (PROVED): `|Hom(X, ℤ/n)| = |X|` for every finite `X` killed by `n` (from
  Mathlib's finite Pontryagin duality `AddChar.card_eq`);
* `natCard_annL` (PROVED): the left annihilator of a subgroup `S` has `|T ⧸ S|` elements;
* `ker_sub_q_eq_annL_range_sub_one` (PROVED): `ker(σ − q)` is the left annihilator of
  `range(σ − 1)`, hence `natCard_ker_sub_q` (PROVED): `|ker(σ − q)| = |ker(σ − 1)|`;
* **`quotRangeSubQEquiv`** (definition): `T ⧸ (σ − q)T ≃+ Hom(ker(σ − 1), ℤ/n)`, `t ↦ w t |_{ker}`.

Kinds: definitions and PROVED theorems. No arithmetic input.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

/-! ### Counting characters -/

section Count

variable {n : ℕ} [NeZero n] {X : Type} [AddCommGroup X] [Finite X]

/-- `Hom(X, ℤ/n)` is finite. -/
theorem finite_hom_zmod : Finite (X →+ ZMod n) :=
  Finite.of_injective (fun f : X →+ ZMod n => (f : X → ZMod n)) DFunLike.coe_injective

/-- A homomorphism to `ℤ/n`, read as a complex character. -/
def homToChar (f : X →+ ZMod n) : AddChar X ℂ :=
  Circle.coeHom.compAddChar (ZMod.toCircle.compAddMonoidHom f)

omit [Finite X] in
theorem homToChar_apply (f : X →+ ZMod n) (x : X) :
    homToChar f x = ((ZMod.toCircle (f x) : Circle) : ℂ) := rfl

omit [Finite X] in
theorem homToChar_injective : Function.Injective (homToChar (n := n) (X := X)) := by
  intro f g h
  ext x
  have h1 := congrArg (fun ψ : AddChar X ℂ => ψ x) h
  simp only [homToChar_apply] at h1
  exact ZMod.injective_toCircle (Circle.ext h1)

omit [Finite X] in
theorem homToChar_surjective (hX : ∀ x : X, n • x = 0) :
    Function.Surjective (homToChar (n := n) (X := X)) := by
  intro ψ
  have hroot : ∀ x : X, ψ x ^ n = 1 := fun x => by
    rw [← AddChar.map_nsmul_eq_pow, hX, AddChar.map_zero_eq_one]
  have hne : ∀ x : X, ψ x ≠ 0 := fun x h0 => by
    have := hroot x
    rw [h0, zero_pow (NeZero.ne n)] at this
    exact zero_ne_one this
  have hunit : ∀ x : X, ∃ u : rootsOfUnity n ℂ, ((u : ℂˣ) : ℂ) = ψ x := fun x =>
    ⟨⟨Units.mk0 (ψ x) (hne x), by
      rw [mem_rootsOfUnity]; ext; simp [hroot x]⟩, rfl⟩
  have hk : ∀ x : X, ∃ k : ZMod n, ((ZMod.toCircle k : Circle) : ℂ) = ψ x := fun x => by
    obtain ⟨u, hu⟩ := hunit x
    obtain ⟨k, hk⟩ := (bijective_rootsOfUnityAddChar n).2 ((rootsOfUnityCircleEquiv n).symm u)
    refine ⟨k, ?_⟩
    rw [← ZMod.rootsOfUnityAddChar_val, hk, ← hu]
    have := rootsOfUnityCircleEquiv_apply n ((rootsOfUnityCircleEquiv n).symm u)
    rw [MulEquiv.apply_symm_apply] at this
    rw [this]
  choose k hk using hk
  have hadd : ∀ x y, k (x + y) = k x + k y := fun x y => by
    apply ZMod.injective_toCircle
    apply Circle.ext
    rw [hk, AddChar.map_add_eq_mul, ← hk x, ← hk y, AddChar.map_add_eq_mul, Circle.coe_mul]
  let f : X →+ ZMod n :=
    { toFun := k
      map_zero' := by
        have := hadd 0 0
        rw [add_zero] at this
        exact (add_eq_left.mp this.symm)
      map_add' := hadd }
  exact ⟨f, by ext x; exact hk x⟩

/-- **`|Hom(X, ℤ/n)| = |X|`** for a finite group `X` killed by `n`. PROVED. -/
theorem natCard_hom_zmod (hX : ∀ x : X, n • x = 0) : Nat.card (X →+ ZMod n) = Nat.card X := by
  have := Fintype.ofFinite X
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨homToChar_injective, homToChar_surjective hX⟩),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]

end Count

/-! ### Restriction of characters to a subgroup -/

section Restriction

variable {n : ℕ} [NeZero n] {T : Type} [AddCommGroup T] [Finite T]

/-- Restriction of characters to a subgroup. -/
def resHom (S : AddSubgroup T) : (T →+ ZMod n) →+ (S →+ ZMod n) where
  toFun f := f.comp S.subtype
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Characters vanishing on `S` are the characters of `T ⧸ S`. -/
def kerResEquiv (S : AddSubgroup T) : (resHom (n := n) S).ker ≃ (T ⧸ S →+ ZMod n) where
  toFun f := QuotientAddGroup.lift S f.1 (fun s hs => by
    have := congrArg (fun g : S →+ ZMod n => g ⟨s, hs⟩) f.2
    simpa [resHom] using this)
  invFun g := ⟨g.comp (QuotientAddGroup.mk' S), by
    refine AddMonoidHom.ext fun s => ?_
    show g (QuotientAddGroup.mk (s : T)) = 0
    rw [(QuotientAddGroup.eq_zero_iff _).mpr s.2, map_zero]⟩
  left_inv f := by ext; rfl
  right_inv g := by ext t; rfl

omit [NeZero n] [Finite T] in
theorem natCard_ker_resHom (S : AddSubgroup T) :
    Nat.card (resHom (n := n) S).ker = Nat.card (T ⧸ S →+ ZMod n) :=
  Nat.card_congr (kerResEquiv S)

/-- **Restriction of characters to a subgroup is surjective** (for groups killed by `n`). -/
theorem resHom_surjective (hT : ∀ t : T, n • t = 0) (S : AddSubgroup T) :
    Function.Surjective (resHom (n := n) S) := by
  have : Finite (T →+ ZMod n) := finite_hom_zmod
  have : Finite (S →+ ZMod n) := finite_hom_zmod
  have hQ : ∀ x : T ⧸ S, n • x = 0 := fun x => by
    induction x using QuotientAddGroup.induction_on with
    | _ t => rw [← QuotientAddGroup.mk_nsmul, hT, QuotientAddGroup.mk_zero]
  have hS : ∀ s : S, n • s = 0 := fun s => Subtype.ext (by simpa using hT s)
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (resHom (n := n) S).ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (resHom (n := n) S)).toEquiv,
    natCard_hom_zmod hT, natCard_ker_resHom, natCard_hom_zmod hQ,
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S] at h1
  have hpos : 0 < Nat.card (T ⧸ S) := Nat.card_pos
  have h2 : Nat.card (resHom (n := n) S).range = Nat.card (S →+ ZMod n) := by
    rw [natCard_hom_zmod hS]
    have h3 : Nat.card (T ⧸ S) * Nat.card S = Nat.card (T ⧸ S) * Nat.card (resHom (n := n) S).range := by
      rw [h1]; ring
    exact (Nat.eq_of_mul_eq_mul_left hpos h3).symm
  have htop : (resHom (n := n) S).range = ⊤ :=
    AddSubgroup.eq_top_of_card_eq _ (by rw [h2])
  intro g
  have : g ∈ (resHom (n := n) S).range := by rw [htop]; trivial
  exact this

end Restriction

/-! ### A Frobenius-twisted perfect pairing -/

section Pairing

variable {n : ℕ} [NeZero n] {T : Type} [AddCommGroup T] [Finite T] (hT : ∀ t : T, n • t = 0)
  (w : T →+ T →+ ZMod n) (hw : Function.Bijective w)

/-- The left annihilator `{t | w t s = 0 for all s ∈ S}`, the kernel of `t ↦ (w t)|_S`. -/
def annL (S : AddSubgroup T) : AddSubgroup T := ((resHom (n := n) S).comp w).ker

omit [NeZero n] [Finite T] in
theorem mem_annL (S : AddSubgroup T) (t : T) : t ∈ annL w S ↔ ∀ s ∈ S, w t s = 0 := by
  constructor
  · intro h s hs
    have := congrArg (fun g : S →+ ZMod n => g ⟨s, hs⟩) h
    simpa [resHom] using this
  · intro h
    ext ⟨s, hs⟩
    simpa [resHom] using h s hs

include hT hw in
/-- **The left annihilator of `S` has `|T ⧸ S|` elements.** PROVED. -/
theorem natCard_annL (S : AddSubgroup T) : Nat.card (annL w S) = Nat.card (T ⧸ S) := by
  have hQ : ∀ x : T ⧸ S, n • x = 0 := fun x => by
    induction x using QuotientAddGroup.induction_on with
    | _ t => rw [← QuotientAddGroup.mk_nsmul, hT, QuotientAddGroup.mk_zero]
  have e : annL w S ≃ (resHom (n := n) S).ker :=
    { toFun := fun t => ⟨w t, t.2⟩
      invFun := fun f => ⟨(Equiv.ofBijective w hw).symm f, by
        change (resHom S) (w ((Equiv.ofBijective w hw).symm f)) = 0
        have : w ((Equiv.ofBijective w hw).symm f) = f := (Equiv.ofBijective w hw).apply_symm_apply f
        rw [this]
        exact f.2⟩
      left_inv := fun t => Subtype.ext ((Equiv.ofBijective w hw).symm_apply_apply t)
      right_inv := fun f => Subtype.ext ((Equiv.ofBijective w hw).apply_symm_apply f) }
  rw [Nat.card_congr e, natCard_ker_resHom, natCard_hom_zmod hQ]

variable (σ : T ≃+ T) (q : ℕ)

/-- `σ − 1`. -/
def subOne : T →+ T := σ.toAddMonoidHom - AddMonoidHom.id T

/-- `σ − q`. -/
def subQ : T →+ T := σ.toAddMonoidHom - q • AddMonoidHom.id T

omit [NeZero n] [Finite T] in
theorem subOne_apply (t : T) : subOne σ t = σ t - t := rfl

omit [NeZero n] [Finite T] in
theorem subQ_apply (t : T) : subQ σ q t = σ t - q • t := rfl

variable (hσ : ∀ x y, w (σ x) (σ y) = q • w x y)

include hσ in
omit [NeZero n] [Finite T] in
/-- `(σ − q)T` pairs to zero with `ker(σ − 1)`. PROVED. -/
theorem range_subQ_le_annL : (subQ σ q).range ≤ annL w (subOne σ).ker := by
  rintro _ ⟨u, rfl⟩
  rw [mem_annL]
  intro s hs
  have hs' : σ s = s := sub_eq_zero.mp hs
  have h1 : w (σ u) s = q • w u s := by
    calc w (σ u) s = w (σ u) (σ s) := by rw [hs']
      _ = q • w u s := hσ u s
  rw [subQ_apply, map_sub, AddMonoidHom.sub_apply, map_nsmul, AddMonoidHom.nsmul_apply, h1,
    sub_self]

include hw hσ in
omit [NeZero n] [Finite T] in
/-- **`ker(σ − q)` is the left annihilator of `range(σ − 1)`** (for `q` invertible mod `n`).
PROVED. -/
theorem ker_subQ_eq_annL_range_subOne (q' : ℕ) (hqq' : ∀ t : T, (q * q') • t = t)
    (hq'n : ((q * q' : ℕ) : ZMod n) = 1) :
    (subQ σ q).ker = annL w (subOne σ).range := by
  ext t
  rw [AddMonoidHom.mem_ker, subQ_apply, sub_eq_zero, mem_annL]
  constructor
  · rintro ht _ ⟨y, rfl⟩
    rw [subOne_apply, map_sub, sub_eq_zero]
    -- `w t (σ y) = w t y`: write `t = σ (q' t)`.
    have htq : t = σ (q' • t) := by
      rw [map_nsmul, ht, smul_smul, Nat.mul_comm, hqq']
    conv_lhs => rw [htq]
    rw [hσ, map_nsmul, AddMonoidHom.nsmul_apply, smul_smul, ← Nat.cast_smul_eq_nsmul (ZMod n),
      hq'n, one_smul]
  · intro ht
    apply hw.1
    ext z
    have h1 := ht (σ (σ.symm z) - σ.symm z) ⟨σ.symm z, rfl⟩
    rw [map_sub, sub_eq_zero] at h1
    rw [AddEquiv.apply_symm_apply] at h1
    have h2 := hσ t (σ.symm z)
    rw [AddEquiv.apply_symm_apply] at h2
    rw [h2, ← h1, map_nsmul, AddMonoidHom.nsmul_apply]

include hT hw hσ in
/-- **`|ker(σ − q)| = |ker(σ − 1)|`.** PROVED. -/
theorem natCard_ker_subQ (q' : ℕ) (hqq' : ∀ t : T, (q * q') • t = t)
    (hq'n : ((q * q' : ℕ) : ZMod n) = 1) :
    Nat.card (subQ σ q).ker = Nat.card (subOne σ).ker := by
  rw [ker_subQ_eq_annL_range_subOne w hw σ q hσ q' hqq' hq'n, natCard_annL hT w hw]
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (subOne σ).ker
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (subOne σ).range
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (subOne σ)).toEquiv] at h1
  have hpos : 0 < Nat.card (subOne σ).range := Nat.card_pos
  have h3 : Nat.card (T ⧸ (subOne σ).range) * Nat.card (subOne σ).range =
      Nat.card (subOne σ).ker * Nat.card (subOne σ).range := by
    rw [← h2, h1, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos h3

include hT hw hσ in
/-- **`(σ − q)T` is exactly the left annihilator of `ker(σ − 1)`.** PROVED. -/
theorem range_subQ_eq_annL (q' : ℕ) (hqq' : ∀ t : T, (q * q') • t = t)
    (hq'n : ((q * q' : ℕ) : ZMod n) = 1) :
    (subQ σ q).range = annL w (subOne σ).ker := by
  apply AddSubgroup.eq_of_le_of_card_ge (range_subQ_le_annL w σ q hσ)
  rw [natCard_annL hT w hw]
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (subQ σ q).ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (subQ σ q)).toEquiv,
    natCard_ker_subQ hT w hw σ q hσ q' hqq' hq'n] at h1
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (subOne σ).ker
  have hpos : 0 < Nat.card (subOne σ).ker := Nat.card_pos
  have h3 : Nat.card (T ⧸ (subOne σ).ker) * Nat.card (subOne σ).ker =
      Nat.card (subQ σ q).range * Nat.card (subOne σ).ker := by
    rw [← h2, h1]
  exact (Nat.eq_of_mul_eq_mul_right hpos h3).le

/-- The map `t ↦ (w t)|_{ker(σ − 1)}`. -/
def pairRes : T →+ ((subOne σ).ker →+ ZMod n) := (resHom (n := n) (subOne σ).ker).comp w

include hT hw in
theorem pairRes_surjective : Function.Surjective (pairRes w σ) :=
  (resHom_surjective hT _).comp hw.2

/-- **`T ⧸ (σ − q)T ≃+ Hom(ker(σ − 1), ℤ/n)`**, `[t] ↦ (w t)|_{ker(σ−1)}`. -/
def quotRangeSubQEquiv (q' : ℕ) (hqq' : ∀ t : T, (q * q') • t = t)
    (hq'n : ((q * q' : ℕ) : ZMod n) = 1) :
    (T ⧸ (subQ σ q).range) ≃+ ((subOne σ).ker →+ ZMod n) :=
  (QuotientAddGroup.quotientAddEquivOfEq
      (range_subQ_eq_annL hT w hw σ q hσ q' hqq' hq'n)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (pairRes w σ) (pairRes_surjective hT w hw σ))

end Pairing

end ZInQ.Contrib.LocalCoh
