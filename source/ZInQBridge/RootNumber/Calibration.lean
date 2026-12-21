import ZInQBridge.Counting
import ZInQKernel.Contrib.OneProof.PoleCompletenessFromRCGenuine
import ZInQKernel.Contrib.PoleRC.DescentM
import ZInQKernel.Contrib.PoleRC.MordellWeilM

/-!
# Calibration: a curve `E_ℓ` of rank one in each class of `ℓ` modulo 8

`E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` has rank exactly one for `ℓ = 959 = 7 · 137` (`ℓ ≡ 7 mod 8`) and for
`ℓ = 1139 = 17 · 67` (`ℓ ≡ 3 mod 8`): `rank_curve_959`, `rank_curve_1139`.

The argument is a complete 2-descent, with the kernel's tools (`ZInQKernel/Contrib/PoleRC`). Let
`A = E_ℓ(ℚ)`, finitely generated (`PoleRC.mordellWeilM`), of rank `r`. Then `#A[2] = 4`
(`PoleRC.card_ker_two_nsmul_eq_four_M`), `2^r · #A[2] ≤ #(A/2A)`, and when `r = 0` the group `A` is finite with `#(A/2A) = #A[2]`
(`rank_eq_one_of_card_two`).

* `#(A/2A) ≤ 8`: `#(A/2A)` is the number of values of the descent map
  (`PoleRC.card_quotient_two_eq_ncard_range_selRepM`), which lie in the explicit 2-Selmer system
  `PoleRC.SelM ℓ`, and `#SelM ℓ = 8` by the kernel's dimension-three count `PoleS12.dimThreeCount`
  once the matrix conditions of `diophantine_zq.tex` (line 1040) hold for `ℓ` and `β` (`β = 137`,
  resp. `17`). For these `ℓ` the matrix `K` is zero and `λ ≠ 0` (`matrixConditions_of_two`).
* `#(A/2A) ≥ 5`: the descent map takes five different values at `O`, at the three points of order
  two and at one rational point `P` whose class is `(β, 1)` (`rank_eq_one_of_point`):
  `P = (230297/64, 126972285/512)` on `E_959`, `P = (26265833/5776, 154232316315/438976)` on
  `E_1139`.

So `4 · 2^r ≤ 8` and `r ≠ 0`: `r = 1` (`rank_eq_one_of_card_two`).
-/

namespace ZInQ.Bridge.RootNumber

open WeierstrassCurve WeierstrassCurve.Affine ZInQ.Manuscript ZInQ.Manuscript.PoleRC ZInQ.Descent

/-! ### Rank one from the sizes of `A[2]` and `A/2A` -/

section group

/-- A finitely generated abelian group with `#A[2] = 4` and `5 ≤ #(A/2A) ≤ 8` has rank one: with
`A ≅ ℤ^r × T`, `T` finite, `A/2A` maps onto `(ℤ/2)^r × T/2T`, of order `2^r · #T[2] ≥ 2^r · #A[2]`, so
`r ≤ 1`; and `r = 0` would make `A` finite, with `#(A/2A) = #A[2] = 4`. -/
theorem rank_eq_one_of_card_two {A : Type} [AddCommGroup A] [AddGroup.FG A]
    (h4 : Nat.card (nsmulAddMonoidHom 2 : A →+ A).ker = 4)
    (h5 : 5 ≤ Nat.card (A ⧸ (nsmulAddMonoidHom 2 : A →+ A).range))
    (h8 : Nat.card (A ⧸ (nsmulAddMonoidHom 2 : A →+ A).range) ≤ 8) :
    Module.rank ℤ A = 1 := by
  classical
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  set T := DirectSum ι fun i => ZMod (p i ^ e i)
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have : Finite (A ⧸ (nsmulAddMonoidHom 2 : A →+ A).range) :=
    Nat.finite_of_card_ne_zero (by omega)
  -- the elements of order two lie in the torsion part
  have h1 : ∀ c : (nsmulAddMonoidHom 2 : A →+ A).ker, (f c).1 = 0 := fun c => by
    have hc := c.2
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hc
    have := congrArg (fun x => (f x).1) hc
    simp only [map_nsmul, Prod.smul_fst, map_zero, Prod.fst_zero] at this
    exact ZInQ.RouteK.Rank.finsupp_int_eq_zero_of_two_nsmul this
  -- `#A[2] ≤ #T[2]`
  have hcard2 : Nat.card (nsmulAddMonoidHom 2 : A →+ A).ker ≤
      Nat.card (nsmulAddMonoidHom 2 : T →+ T).ker := by
    let g : (nsmulAddMonoidHom 2 : A →+ A).ker → (nsmulAddMonoidHom 2 : T →+ T).ker :=
      fun a => ⟨(f a).2, by
        have ha := a.2
        rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at ha ⊢
        have := congrArg (fun x => (f x).2) ha
        simpa [map_nsmul] using this⟩
    refine Nat.card_le_card_of_injective g fun a b hab => ?_
    have hab' : (f a).2 = (f b).2 := congrArg Subtype.val hab
    apply Subtype.ext
    apply f.injective
    exact Prod.ext (by rw [h1 a, h1 b]) hab'
  -- the surjection `A → (ℤ/2)^n × T/2T`
  set RT := (nsmulAddMonoidHom 2 : T →+ T).range
  let ρ₁ : ((Fin n →₀ ℤ) × T) →+ (Fin n → ZMod 2) :=
    { toFun := fun x i => ((x.1 i : ℤ) : ZMod 2)
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp }
  let ρ₂ : ((Fin n →₀ ℤ) × T) →+ T ⧸ RT := (QuotientAddGroup.mk' RT).comp (AddMonoidHom.snd _ _)
  let ρ : A →+ (Fin n → ZMod 2) × (T ⧸ RT) := (ρ₁.prod ρ₂).comp f.toAddMonoidHom
  have hρ : Function.Surjective ρ := by
    rintro ⟨z, q⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective RT q
    obtain ⟨a, ha⟩ := f.surjective (Finsupp.equivFunOnFinite.symm (fun i => ((z i).val : ℤ)), t)
    refine ⟨a, ?_⟩
    change (ρ₁ (f a), ρ₂ (f a)) = _
    rw [ha]
    refine Prod.ext (funext fun i => ?_) rfl
    change (((Finsupp.equivFunOnFinite.symm (fun i => ((z i).val : ℤ))) i : ℤ) : ZMod 2) = z i
    simp
  have hker : (nsmulAddMonoidHom 2 : A →+ A).range ≤ ρ.ker := by
    rintro _ ⟨a, rfl⟩
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, map_nsmul]
    refine Prod.ext (funext fun i => ?_) ?_
    · rw [Prod.smul_fst, Pi.smul_apply, Prod.fst_zero, Pi.zero_apply]
      exact ZInQ.RouteK.Rank.nsmul_two_eq_zero_of_zmod_two _
    · obtain ⟨t, ht⟩ := QuotientAddGroup.mk'_surjective RT (ρ a).2
      rw [Prod.smul_snd, ← ht, ← map_nsmul, Prod.snd_zero, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff]
      exact ⟨t, rfl⟩
  have hlift : Function.Surjective (QuotientAddGroup.lift _ ρ hker) := by
    intro y
    obtain ⟨a, rfl⟩ := hρ y
    exact ⟨a, rfl⟩
  have hcard1 := Nat.card_le_card_of_surjective _ hlift
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin n),
    Fintype.card_fin, ZInQ.RouteK.Rank.card_quotient_two_eq_card_ker] at hcard1
  have hle : 2 ^ n * 4 ≤ 8 := by
    calc 2 ^ n * 4 = 2 ^ n * Nat.card (nsmulAddMonoidHom 2 : A →+ A).ker := by rw [h4]
      _ ≤ 2 ^ n * Nat.card (nsmulAddMonoidHom 2 : T →+ T).ker := Nat.mul_le_mul_left _ hcard2
      _ ≤ _ := hcard1
      _ ≤ 8 := h8
  have hn1 : n ≤ 1 := by
    by_contra hn
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hsub : ∀ v : Fin 0 →₀ ℤ, v = 0 := fun v => Finsupp.ext fun i => i.elim0
    have : Finite A := Finite.of_injective (fun a => (f a).2) fun a b hab =>
      f.injective (Prod.ext (by rw [hsub (f a).1, hsub (f b).1]) hab)
    have := ZInQ.RouteK.Rank.card_quotient_two_eq_card_ker (T := A)
    omega
  obtain rfl : n = 1 := by omega
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hfr : Module.finrank ℤ A = 1 :=
    ZInQ.Bridge.finrank_eq_of_equiv (f.trans (AddEquiv.prodCongr
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv (AddEquiv.refl T)))
  rw [← Module.finrank_eq_rank, hfr, Nat.cast_one]

end group

/-! ### The descent map at the points of order two -/

section descent

variable {ℓ : ℚ}

theorem deltaM_tPt_zero (hℓ : ℓ ≠ 0) :
    deltaM ℓ (tPt hℓ (isRootM_zero ℓ)) = (sqc (3 * ℓ), sqc (-ℓ)) := by
  have h3 : (0 : ℚ) ≠ -3 * ℓ := by intro h; apply hℓ; linarith
  have h1 : (0 : ℚ) ≠ ℓ := fun h => hℓ h.symm
  simp only [deltaM, tPt]
  rw [kum_some_of_ne _ h3, kum_some_of_ne _ h1, show (0 : ℚ) - -3 * ℓ = 3 * ℓ by ring,
    show (0 : ℚ) - ℓ = -ℓ by ring]

theorem deltaM_tPt_ell (hℓ : ℓ ≠ 0) : deltaM ℓ (tPt hℓ (isRootM_ell ℓ)) = (sqc ℓ, 1) := by
  have h3 : ℓ ≠ -3 * ℓ := by intro h; apply hℓ; linarith
  simp only [deltaM, tPt]
  rw [kum_some_of_ne _ h3, kum_some_eq _ rfl, fd_ell, show ℓ - -3 * ℓ = ℓ * 2 ^ 2 by ring,
    sqc_mul_sq _ two_ne_zero, show (4 : ℚ) * ℓ ^ 2 = (2 * ℓ) ^ 2 by ring, sqc_sq]

theorem deltaM_tPt_neg3 (hℓ : ℓ ≠ 0) :
    deltaM ℓ (tPt hℓ (isRootM_neg3 ℓ)) = (sqc 3, sqc (-ℓ)) := by
  have h1 : -3 * ℓ ≠ ℓ := by intro h; apply hℓ; linarith
  simp only [deltaM, tPt]
  rw [kum_some_eq _ rfl, kum_some_of_ne _ h1, fd_neg3,
    show (12 : ℚ) * ℓ ^ 2 = 3 * (2 * ℓ) ^ 2 by ring, sqc_mul_sq _ (mul_ne_zero two_ne_zero hℓ),
    show -3 * ℓ - ℓ = -ℓ * 2 ^ 2 by ring, sqc_mul_sq _ two_ne_zero]

theorem deltaM_some {x y : ℚ} (h : (curve ℓ).toAffine.Nonsingular x y) (h3 : x ≠ -3 * ℓ)
    (h1 : x ≠ ℓ) : deltaM ℓ (.some x y h) = (sqc (x + 3 * ℓ), sqc (x - ℓ)) := by
  simp only [deltaM]
  rw [kum_some_of_ne _ h3, kum_some_of_ne _ h1, show x - -3 * ℓ = x + 3 * ℓ by ring]

theorem sqc_neg_ne_one (hℓ : 0 < ℓ) : sqc (-ℓ) ≠ 1 := by
  rw [Ne, sqc_eq_one_iff (neg_ne_zero.mpr hℓ.ne')]
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

theorem sqc_ne_sqc_of {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (h : ¬ IsSquare (a * b)) :
    sqc a ≠ sqc b := by
  intro e
  apply h
  rw [← sqc_eq_one_iff (mul_ne_zero ha hb), sqc_mul ha hb, e, SqClass.mul_self]

end descent

/-- `n` is not a square in `ℚ` if it lies strictly between two consecutive squares. -/
theorem not_isSquare_natCast_rat {n k : ℕ} (h1 : k * k < n) (h2 : n < (k + 1) * (k + 1)) :
    ¬ IsSquare (n : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨r, hr⟩
  rcases Nat.lt_or_ge k r with h | h
  · have h' : (k + 1) * (k + 1) ≤ r * r := Nat.mul_le_mul h h
    omega
  · have h' : r * r ≤ k * k := Nat.mul_le_mul h h
    omega

/-! ### Rank one from one more point -/

/-- **Rank one from the matrix conditions and one more point.** Let `ℓ` be positive squarefree,
`ℓ ≡ 11 (mod 12)`, `β ∣ ℓ`, `β ≡ 1 (mod 8)`, with the matrix conditions of
`diophantine_zq.tex` (line 1040), so that `#SelM ℓ = 8`. If `β` and `ℓβ` are not squares and `E_ℓ`
has a rational point `(x, y)` with `x + 3ℓ = β r²` (`r ≠ 0`) and `x − ℓ = s²`, then `E_ℓ(ℚ)` has
rank one. -/
theorem rank_eq_one_of_point {ℓ β : ℕ} (hℓ : 0 < ℓ) (hsf : Squarefree ℓ) (h12 : ℓ % 12 = 11)
    (hβ : β ∣ ℓ) (hβ8 : β % 8 = 1) (hM : MatrixConditions ℓ β)
    (hβsq : ¬ IsSquare (β : ℚ)) (hℓβ : ¬ IsSquare ((ℓ : ℚ) * β))
    {x y r s : ℚ} (hxy : y ^ 2 = x ^ 3 + 2 * ℓ * x ^ 2 - 3 * ℓ ^ 2 * x)
    (hr : x + 3 * ℓ = β * r ^ 2) (hr0 : r ≠ 0) (hs : x - ℓ = s ^ 2) (h3 : x ≠ -3 * ℓ)
    (h1 : x ≠ ℓ) :
    Module.rank ℤ (curve (ℓ : ℚ)).toAffine.Point = 1 := by
  have hℓq : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
  have hℓ0 : (ℓ : ℚ) ≠ 0 := hℓq.ne'
  have hβ0 : (β : ℚ) ≠ 0 := by exact_mod_cast (show β ≠ 0 by omega)
  have hns : ¬ IsSquare (ℓ : ℚ) := not_isSquare_of_mod_four (by omega)
  have := mordellWeilM ℓ hℓ hsf h12
  obtain ⟨h8, -⟩ := PoleS12.dimThreeCount ℓ β hℓ hsf h12 hβ hβ8 hM
  have hcard := card_quotient_two_eq_ncard_range_selRepM hℓ (by omega)
  have hfin : (SelM ℓ).Finite := Set.finite_of_ncard_ne_zero (by rw [h8]; norm_num)
  have hsub : Set.range (selRepM ℓ) ⊆ SelM ℓ := by
    rintro _ ⟨P, rfl⟩
    exact selRepM_mem_selM hℓ.ne' P
  have hle : (Set.range (selRepM ℓ)).ncard ≤ 8 := h8 ▸ Set.ncard_le_ncard hsub hfin
  -- five values of the descent map
  have hP : (curve (ℓ : ℚ)).toAffine.Nonsingular x y :=
    curve_nonsingular hℓ0 ((curve_equation_iff x y).mpr hxy)
  have d0 : deltaM ℓ 0 = (1, 1) := rfl
  have d1 := deltaM_tPt_zero hℓ0
  have d2 := deltaM_tPt_ell hℓ0
  have d3 := deltaM_tPt_neg3 hℓ0
  have d4 : deltaM ℓ (.some x y hP) = (sqc (β : ℚ), 1) := by
    rw [deltaM_some hP h3 h1, hr, hs, sqc_mul_sq _ hr0, sqc_sq]
  have a : sqc (-(ℓ : ℚ)) ≠ 1 := sqc_neg_ne_one hℓq
  have b : sqc (ℓ : ℚ) ≠ 1 := sqc_ne_one_of_not_isSquare hℓ0 hns
  have c : sqc (β : ℚ) ≠ 1 := sqc_ne_one_of_not_isSquare hβ0 hβsq
  have d : sqc (ℓ : ℚ) ≠ sqc (β : ℚ) := sqc_ne_sqc_of hℓ0 hβ0 hℓβ
  have e : sqc (3 * (ℓ : ℚ)) ≠ sqc 3 := by
    refine sqc_ne_sqc_of (mul_ne_zero three_ne_zero hℓ0) three_ne_zero ?_
    rintro ⟨t, ht⟩
    exact hns ⟨t / 3, by field_simp; linear_combination ht⟩
  have key : ∀ Q R : (curve (ℓ : ℚ)).toAffine.Point, deltaM ℓ Q ≠ deltaM ℓ R →
      selRepM ℓ Q ≠ selRepM ℓ R := by
    intro Q R h e'
    apply h
    simp only [selRepM, Prod.mk.injEq] at e'
    exact Prod.ext (ZInQ.RouteK.Rank.sqfRep_injective e'.1)
      (ZInQ.RouteK.Rank.sqfRep_injective e'.2)
  have fst_ne : ∀ {u v : SqClass ℚ × SqClass ℚ}, u.1 ≠ v.1 → u ≠ v :=
    fun h e' => h (congrArg Prod.fst e')
  have snd_ne : ∀ {u v : SqClass ℚ × SqClass ℚ}, u.2 ≠ v.2 → u ≠ v :=
    fun h e' => h (congrArg Prod.snd e')
  set T₀ := tPt hℓ0 (isRootM_zero (ℓ : ℚ))
  set T₁ := tPt hℓ0 (isRootM_ell (ℓ : ℚ))
  set T₂ := tPt hℓ0 (isRootM_neg3 (ℓ : ℚ))
  set P : (curve (ℓ : ℚ)).toAffine.Point := .some x y hP
  have n01 : selRepM ℓ 0 ≠ selRepM ℓ T₀ :=
    key _ _ (by rw [d0, d1]; exact snd_ne (Ne.symm a))
  have n02 : selRepM ℓ 0 ≠ selRepM ℓ T₁ :=
    key _ _ (by rw [d0, d2]; exact fst_ne (Ne.symm b))
  have n03 : selRepM ℓ 0 ≠ selRepM ℓ T₂ :=
    key _ _ (by rw [d0, d3]; exact snd_ne (Ne.symm a))
  have n04 : selRepM ℓ 0 ≠ selRepM ℓ P :=
    key _ _ (by rw [d0, d4]; exact fst_ne (Ne.symm c))
  have n12 : selRepM ℓ T₀ ≠ selRepM ℓ T₁ :=
    key _ _ (by rw [d1, d2]; exact snd_ne a)
  have n13 : selRepM ℓ T₀ ≠ selRepM ℓ T₂ :=
    key _ _ (by rw [d1, d3]; exact fst_ne e)
  have n14 : selRepM ℓ T₀ ≠ selRepM ℓ P :=
    key _ _ (by rw [d1, d4]; exact snd_ne a)
  have n23 : selRepM ℓ T₁ ≠ selRepM ℓ T₂ :=
    key _ _ (by rw [d2, d3]; exact snd_ne (Ne.symm a))
  have n24 : selRepM ℓ T₁ ≠ selRepM ℓ P :=
    key _ _ (by rw [d2, d4]; exact fst_ne d)
  have n34 : selRepM ℓ T₂ ≠ selRepM ℓ P :=
    key _ _ (by rw [d3, d4]; exact snd_ne a)
  have c34 : ({selRepM ℓ T₂, selRepM ℓ P} : Set (ℤ × ℤ)).ncard = 2 := Set.ncard_pair n34
  have c234 : ({selRepM ℓ T₁, selRepM ℓ T₂, selRepM ℓ P} : Set (ℤ × ℤ)).ncard = 3 := by
    have hn : selRepM ℓ T₁ ∉ ({selRepM ℓ T₂, selRepM ℓ P} : Set (ℤ × ℤ)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨n23, n24⟩
    rw [Set.ncard_insert_of_notMem hn, c34]
  have c1234 : ({selRepM ℓ T₀, selRepM ℓ T₁, selRepM ℓ T₂, selRepM ℓ P} :
      Set (ℤ × ℤ)).ncard = 4 := by
    have hn : selRepM ℓ T₀ ∉ ({selRepM ℓ T₁, selRepM ℓ T₂, selRepM ℓ P} : Set (ℤ × ℤ)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨n12, n13, n14⟩
    rw [Set.ncard_insert_of_notMem hn, c234]
  have c01234 : ({selRepM ℓ 0, selRepM ℓ T₀, selRepM ℓ T₁, selRepM ℓ T₂, selRepM ℓ P} :
      Set (ℤ × ℤ)).ncard = 5 := by
    have hn : selRepM ℓ 0 ∉
        ({selRepM ℓ T₀, selRepM ℓ T₁, selRepM ℓ T₂, selRepM ℓ P} : Set (ℤ × ℤ)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨n01, n02, n03, n04⟩
    rw [Set.ncard_insert_of_notMem hn, c1234]
  have hS : ({selRepM ℓ 0, selRepM ℓ T₀, selRepM ℓ T₁, selRepM ℓ T₂, selRepM ℓ P} :
      Set (ℤ × ℤ)) ⊆ Set.range (selRepM ℓ) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have h5 : 5 ≤ (Set.range (selRepM ℓ)).ncard :=
    c01234 ▸ Set.ncard_le_ncard hS (hfin.subset hsub)
  exact rank_eq_one_of_card_two (card_ker_two_nsmul_eq_four_M hℓ0) (hcard ▸ h5) (hcard ▸ hle)

/-! ### The matrix conditions for `ℓ` with two prime factors -/

/-- **The matrix conditions for `ℓ = q₁ q₂`** with `q₁ ∣ β`, `q₂ ∤ β`, each of `q₁, q₂` a square
modulo the other (so the matrix `K` is zero) and `3` not a square modulo one of them (so `λ ≠ 0`). -/
theorem matrixConditions_of_two {ℓ q₁ q₂ β : ℕ} (hpf : ℓ.primeFactors = {q₁, q₂})
    (hβ1 : q₁ ∣ β) (hβ2 : ¬ q₂ ∣ β)
    (h12 : IsSquare ((q₂ : ℤ) : ZMod q₁)) (h21 : IsSquare ((q₁ : ℤ) : ZMod q₂))
    (h3 : ¬ IsSquare ((3 : ℤ) : ZMod q₁) ∨ ¬ IsSquare ((3 : ℤ) : ZMod q₂)) :
    MatrixConditions ℓ β := by
  classical
  have m1 : q₁ ∈ ℓ.primeFactors := by rw [hpf]; simp
  have m2 : q₂ ∈ ℓ.primeFactors := by rw [hpf]; simp
  obtain ⟨i₁, hi₁⟩ : ∃ i : Supp ℓ, (i : ℕ) = q₁ := ⟨⟨q₁, m1⟩, rfl⟩
  obtain ⟨i₂, hi₂⟩ : ∃ i : Supp ℓ, (i : ℕ) = q₂ := ⟨⟨q₂, m2⟩, rfl⟩
  have hi : ∀ i : Supp ℓ, i = i₁ ∨ i = i₂ := by
    rintro ⟨q, hq⟩
    have hq' := hq
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with hq' | hq'
    · exact Or.inl (Subtype.ext (hq'.trans hi₁.symm))
    · exact Or.inr (Subtype.ext (hq'.trans hi₂.symm))
  have hl : ∀ i j : Supp ℓ, i ≠ j → lsym (j : ℕ) i = 0 := by
    intro i j hij
    rcases hi i with rfl | rfl <;> rcases hi j with rfl | rfl
    · exact absurd rfl hij
    · rw [lsym, hi₁, hi₂, ite_eq_left h12]
    · rw [lsym, hi₁, hi₂, ite_eq_left h21]
    · exact absurd rfl hij
  have hK : Kmat ℓ = 0 := by
    ext i j
    simp only [Kmat, Matrix.zero_apply]
    split_ifs with hij
    · exact Finset.sum_eq_zero fun k hk => hl i k (Finset.ne_of_mem_erase hk).symm
    · exact hl i j hij
  have hb1 : oneB ℓ β i₁ = 1 := by rw [oneB, hi₁, ite_eq_left hβ1]
  have hb2 : oneB ℓ β i₂ = 0 := by rw [oneB, hi₂, ite_eq_right hβ2]
  have hlam : lam ℓ ≠ 0 := by
    intro h
    rcases h3 with h3 | h3
    · have := congrFun h i₁
      rw [lam, lsym, hi₁, ite_eq_right h3] at this
      exact one_ne_zero this
    · have := congrFun h i₂
      rw [lam, lsym, hi₂, ite_eq_right h3] at this
      exact one_ne_zero this
  have z2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  refine ⟨fun h => ?_, fun h => ?_, by rw [hK, Matrix.zero_mulVec], fun v _ => ?_, fun u h => ?_⟩
  · have := congrFun h i₁
    rw [hb1] at this
    exact one_ne_zero this
  · have := congrFun h i₂
    rw [hb2] at this
    exact zero_ne_one this
  · rcases z2 (v i₁) with e1 | e1 <;> rcases z2 (v i₂) with e2 | e2
    · left
      funext i
      rcases hi i with rfl | rfl
      · rw [e1, Pi.zero_apply]
      · rw [e2, Pi.zero_apply]
    · right; right; right
      funext i
      rcases hi i with rfl | rfl
      · rw [e1, Pi.add_apply, Pi.one_apply, hb1]; decide
      · rw [e2, Pi.add_apply, Pi.one_apply, hb2]; decide
    · right; right; left
      funext i
      rcases hi i with rfl | rfl
      · rw [e1, hb1]
      · rw [e2, hb2]
    · right; left
      funext i
      rcases hi i with rfl | rfl
      · rw [e1, Pi.one_apply]
      · rw [e2, Pi.one_apply]
  · rw [hK, Matrix.zero_mulVec] at h
    exact hlam h.symm

/-! ### The two curves -/

/-- **`E_959 : y² = x(x − 959)(x + 2877)` has rank one.** `959 = 7 · 137`, `β = 137`, and the point
`(230297/64, 126972285/512)`, with `x + 3ℓ = 137 · (55/8)²` and `x − ℓ = (411/8)²`. -/
theorem rank_curve_959 :
    Module.rank ℤ (ZInQ.Manuscript.curve ((959 : ℕ) : ℚ)).toAffine.Point = 1 := by
  have hpf : (959 : ℕ).primeFactors = {137, 7} := by
    rw [show (959 : ℕ) = 137 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    decide
  have hsf : Squarefree (959 : ℕ) := by
    rw [show (959 : ℕ) = 137 * 7 by norm_num]
    exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.Prime.prime (by norm_num)).squarefree,
      (Nat.Prime.prime (by norm_num)).squarefree⟩
  have hM : MatrixConditions 959 137 :=
    matrixConditions_of_two hpf dvd_rfl (by norm_num) ⟨12, by decide⟩
      ⟨2, by decide⟩ (Or.inr (by decide))
  refine rank_eq_one_of_point (β := 137) (x := 230297 / 64) (y := 126972285 / 512)
    (r := 55 / 8) (s := 411 / 8) (by norm_num) hsf (by norm_num) (by norm_num) (by norm_num) hM
    (not_isSquare_natCast_rat (k := 11) (by norm_num) (by norm_num)) ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show ((959 : ℕ) : ℚ) * ((137 : ℕ) : ℚ) = ((131383 : ℕ) : ℚ) by norm_num]
  exact not_isSquare_natCast_rat (k := 362) (by norm_num) (by norm_num)

/-- **`E_1139 : y² = x(x − 1139)(x + 3417)` has rank one.** `1139 = 17 · 67`, `β = 17`, and the point
`(26265833/5776, 154232316315/438976)`, with `x + 3ℓ = 17 · (1645/76)²` and `x − ℓ = (4437/76)²`. -/
theorem rank_curve_1139 :
    Module.rank ℤ (ZInQ.Manuscript.curve ((1139 : ℕ) : ℚ)).toAffine.Point = 1 := by
  have hpf : (1139 : ℕ).primeFactors = {17, 67} := by
    rw [show (1139 : ℕ) = 17 * 67 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    decide
  have hsf : Squarefree (1139 : ℕ) := by
    rw [show (1139 : ℕ) = 17 * 67 by norm_num]
    exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.Prime.prime (by norm_num)).squarefree,
      (Nat.Prime.prime (by norm_num)).squarefree⟩
  have hM : MatrixConditions 1139 17 :=
    matrixConditions_of_two hpf dvd_rfl (by norm_num) ⟨4, by decide⟩
      ⟨33, by decide⟩ (Or.inl (by decide))
  refine rank_eq_one_of_point (β := 17) (x := 26265833 / 5776) (y := 154232316315 / 438976)
    (r := 1645 / 76) (s := 4437 / 76) (by norm_num) hsf (by norm_num) (by norm_num) (by norm_num)
    hM (not_isSquare_natCast_rat (k := 4) (by norm_num) (by norm_num)) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show ((1139 : ℕ) : ℚ) * ((17 : ℕ) : ℚ) = ((19363 : ℕ) : ℚ) by norm_num]
  exact not_isSquare_natCast_rat (k := 139) (by norm_num) (by norm_num)

end ZInQ.Bridge.RootNumber
