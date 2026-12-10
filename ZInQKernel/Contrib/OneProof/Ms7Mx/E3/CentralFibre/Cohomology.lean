import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.Reduction

/-!
# Central fibre lane, D1′ (part 2): the limit complex read off its reductions

Pure `ℤ_[2]`-module algebra. For matrices `d' : Matrix ι ι' ℤ_[2]`, `d : Matrix κ ι ℤ_[2]` with
`d * d' = 0`, let `HK f g` be the homology at the middle term (the same expression as the tree's
`Ms7Mx.E3.HomAt`).

* `linZ n d` is the reduction of `d` modulo `2^n`, a `ℤ_[2]`-linear map `(ι → Zn n) → (κ → Zn n)`.
* `length_cokerZ_eventually`: `length (coker (linZ n d)) = n * finrank Q + length (torsion Q)`
  for `Q = coker d`, eventually in `n`.
* `finrank_HK_add`, `length_torsion_HK`: rank and torsion of `HK d' d` through the cokernels.
* `limit_read`: **if eventually in `n`, `length (HK (linZ n d') (linZ n d)) = r * n + c`, then
  `finrank (HK d' d) = r` and `length (torsion (HK d' d)) + length (torsion (coker d)) = c`.**
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Module Submodule

section HK

variable {R : Type*} [CommRing R] {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- Homology at the middle term of `M₁ →f M₂ →g M₃` (the expression of `Ms7Mx.E3.HomAt`). -/
abbrev HK (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) : Type _ :=
  ↥(LinearMap.ker g) ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype

/-- The boundaries inside the cycles are the range. -/
def comapRangeEquiv {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (h : g ∘ₗ f = 0) :
    ((LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[R] LinearMap.range f :=
  Submodule.comapSubtypeEquivOfLe (fun _ ⟨x, hx⟩ => by
    rw [LinearMap.mem_ker, ← hx, ← LinearMap.comp_apply, h, LinearMap.zero_apply])

theorem length_HK_add {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (h : g ∘ₗ f = 0) :
    length R (HK f g) + length R (LinearMap.range f) = length R (LinearMap.ker g) := by
  rw [length_eq_add_quotient ((LinearMap.range f).comap (LinearMap.ker g).subtype),
    (comapRangeEquiv h).length_eq, add_comm]

theorem length_ker_add_range (f : M₁ →ₗ[R] M₂) :
    length R M₁ = length R (LinearMap.ker f) + length R (LinearMap.range f) := by
  rw [length_eq_add_quotient (LinearMap.ker f), f.quotKerEquivRange.length_eq]

end HK

section Matrices

variable {ι' ι κ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A matrix as a `ℤ_[2]`-linear map. -/
abbrev lin (d : Matrix κ ι ℤ_[2]) : (ι → ℤ_[2]) →ₗ[ℤ_[2]] (κ → ℤ_[2]) := Matrix.toLin' d

/-- The reduction of a matrix modulo `2^n`, as a `ℤ_[2]`-linear map. -/
def linZ (n : ℕ) (d : Matrix κ ι ℤ_[2]) : (ι → Zn n) →ₗ[ℤ_[2]] (κ → Zn n) :=
  (Matrix.toLin' (d.map (Ideal.Quotient.mk (Ideal.span {(2 : ℤ_[2]) ^ n})))).restrictScalars ℤ_[2]

omit [Fintype κ] in
theorem linZ_redPi (n : ℕ) (d : Matrix κ ι ℤ_[2]) (x : ι → ℤ_[2]) :
    linZ n d (redPi n ι x) = redPi n κ (lin d x) := by
  funext j
  simp only [linZ, LinearMap.restrictScalars_apply, Matrix.toLin'_apply, redPi_apply]
  rw [RingHom.map_mulVec]
  rfl

omit [Fintype κ] in
theorem linZ_comp {d' : Matrix ι ι' ℤ_[2]} {d : Matrix κ ι ℤ_[2]} (h : d * d' = 0) (n : ℕ) :
    linZ n d ∘ₗ linZ n d' = 0 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := redPi_surjective n ι' y
  rw [LinearMap.comp_apply, linZ_redPi, linZ_redPi, LinearMap.zero_apply]
  have h0 : lin d (lin d' x) = 0 := by
    simp only [lin, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  rw [h0, map_zero]

omit [Fintype κ] in
theorem lin_comp {d' : Matrix ι ι' ℤ_[2]} {d : Matrix κ ι ℤ_[2]} (h : d * d' = 0) :
    lin d ∘ₗ lin d' = 0 := by
  rw [lin, lin, ← Matrix.toLin'_mul, h, map_zero]

omit [Fintype κ] in
/-- The cokernel of the reduction is the reduction of the cokernel. -/
theorem length_cokerZ (n : ℕ) (d : Matrix κ ι ℤ_[2]) :
    length ℤ_[2] ((κ → Zn n) ⧸ LinearMap.range (linZ n d)) =
      length ℤ_[2] (((κ → ℤ_[2]) ⧸ LinearMap.range (lin d)) ⧸
        pw n ((κ → ℤ_[2]) ⧸ LinearMap.range (lin d))) := by
  set G := κ → ℤ_[2]
  set Rd := LinearMap.range (lin d)
  let ψ : G →ₗ[ℤ_[2]] (κ → Zn n) ⧸ LinearMap.range (linZ n d) :=
    (LinearMap.range (linZ n d)).mkQ ∘ₗ redPi n κ
  have hψ : Function.Surjective ψ := by
    intro z
    obtain ⟨w, rfl⟩ := (LinearMap.range (linZ n d)).mkQ_surjective z
    obtain ⟨x, rfl⟩ := redPi_surjective n κ w
    exact ⟨x, rfl⟩
  have hker : LinearMap.ker ψ = Rd ⊔ pw n G := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_sup]
    constructor
    · intro hx
      have : redPi n κ x ∈ LinearMap.range (linZ n d) := (Submodule.Quotient.mk_eq_zero _).mp hx
      obtain ⟨y, hy⟩ := this
      obtain ⟨y', rfl⟩ := redPi_surjective n ι y
      rw [linZ_redPi] at hy
      have hpw : x - lin d y' ∈ pw n G := by
        rw [← ker_redPi, LinearMap.mem_ker, map_sub, hy, sub_self]
      exact ⟨lin d y', ⟨y', rfl⟩, x - lin d y', hpw, by abel⟩
    · rintro ⟨a, ⟨y, rfl⟩, b, hb, rfl⟩
      show (LinearMap.range (linZ n d)).mkQ (redPi n κ (lin d y + b)) = 0
      rw [← ker_redPi] at hb
      rw [map_add, LinearMap.mem_ker.mp hb, add_zero, ← linZ_redPi, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨_, rfl⟩
  have hmap : (pw n G).map Rd.mkQ = pw n (G ⧸ Rd) := by
    ext z
    rw [Submodule.mem_map, mem_pw]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := mem_pw.mp hx
      exact ⟨Rd.mkQ y, by simp⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨y, rfl⟩ := Rd.mkQ_surjective w
      exact ⟨(2 : ℤ_[2]) ^ n • y, mem_pw.mpr ⟨y, rfl⟩, by simp⟩
  rw [← (LinearMap.quotKerEquivOfSurjective ψ hψ).length_eq,
    (Submodule.quotEquivOfEq _ _ hker).length_eq,
    ← (Submodule.quotientQuotientEquivQuotientSup Rd (pw n G)).length_eq, hmap]

theorem length_cokerZ_eventually (d : Matrix κ ι ℤ_[2]) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      length ℤ_[2] ((κ → Zn n) ⧸ LinearMap.range (linZ n d)) =
        (n * finrank ℤ_[2] ((κ → ℤ_[2]) ⧸ LinearMap.range (lin d)) : ℕ) +
          length ℤ_[2] (torsion ℤ_[2] ((κ → ℤ_[2]) ⧸ LinearMap.range (lin d))) := by
  obtain ⟨N, hN⟩ := length_quot_pw_eventually (Q := (κ → ℤ_[2]) ⧸ LinearMap.range (lin d))
  exact ⟨N, fun n hn => (length_cokerZ n d).trans (hN n hn)⟩

/-- Every reduction has finite length. -/
theorem length_le_card_mul (n : ℕ) {M : Type} [AddCommGroup M] [Module ℤ_[2] M]
    (f : (κ → Zn n) →ₗ[ℤ_[2]] M) (hf : Function.Surjective f) :
    length ℤ_[2] M ≤ (Fintype.card κ * n : ℕ) :=
  (length_le_of_surjective f hf).trans (length_zn_pi n κ).le

/-- **Lengths of the reduced homology.** -/
theorem length_HKZ_add {d' : Matrix ι ι' ℤ_[2]} {d : Matrix κ ι ℤ_[2]} (h : d * d' = 0) (n : ℕ) :
    length ℤ_[2] (HK (linZ n d') (linZ n d)) + (Fintype.card κ * n : ℕ) =
      length ℤ_[2] ((κ → Zn n) ⧸ LinearMap.range (linZ n d)) +
        length ℤ_[2] ((ι → Zn n) ⧸ LinearMap.range (linZ n d')) := by
  have hA := length_HK_add (linZ_comp h n)
  have hB := length_ker_add_range (linZ n d)
  have hC := length_eq_add_quotient (LinearMap.range (linZ n d))
  have hD := length_eq_add_quotient (LinearMap.range (linZ n d'))
  rw [length_zn_pi] at hB hC hD
  -- all terms are finite
  have fin : ∀ {a b : ℕ∞} {c : ℕ}, (c : ℕ∞) = a + b → ∃ a' b' : ℕ, a = a' ∧ b = b' := by
    intro a b c habc
    have ha : a ≠ ⊤ := fun h' => by rw [h'] at habc; simp at habc
    have hb : b ≠ ⊤ := fun h' => by rw [h'] at habc; simp at habc
    exact ⟨a.toNat, b.toNat, (ENat.natCast_toNat ha).symm, (ENat.natCast_toNat hb).symm⟩
  obtain ⟨k, rg, hk, hrg⟩ := fin hB
  obtain ⟨rg', cd, hrg', hcd⟩ := fin hC
  obtain ⟨rf, cd', hrf, hcd'⟩ := fin hD
  rw [hk, hrg] at hB
  rw [hrg', hcd] at hC
  rw [hrf, hcd'] at hD
  rw [hrf, hk] at hA
  have hH : length ℤ_[2] (HK (linZ n d') (linZ n d)) ≠ ⊤ := fun h' => by
    rw [h'] at hA; simp at hA
  obtain ⟨hh, hhh⟩ : ∃ hh : ℕ, length ℤ_[2] (HK (linZ n d') (linZ n d)) = hh :=
    ⟨_, (ENat.natCast_toNat hH).symm⟩
  rw [hhh] at hA ⊢
  rw [hcd, hcd']
  rw [hrg] at hrg'
  norm_cast at hA hB hC hD hrg' ⊢
  omega

/-- **Rank of the limit homology through the cokernels.** -/
theorem finrank_HK_add {d' : Matrix ι ι' ℤ_[2]} {d : Matrix κ ι ℤ_[2]} (h : d * d' = 0) :
    finrank ℤ_[2] (HK (lin d') (lin d)) + Fintype.card κ =
      finrank ℤ_[2] ((κ → ℤ_[2]) ⧸ LinearMap.range (lin d)) +
        finrank ℤ_[2] ((ι → ℤ_[2]) ⧸ LinearMap.range (lin d')) := by
  have h1 : finrank ℤ_[2] (HK (lin d') (lin d)) + finrank ℤ_[2] (LinearMap.range (lin d')) =
      finrank ℤ_[2] (LinearMap.ker (lin d)) := by
    have hq := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range (lin d')).comap (LinearMap.ker (lin d)).subtype)
    rw [(comapRangeEquiv (lin_comp h)).finrank_eq] at hq
    exact hq
  have h2 := LinearMap.finrank_range_add_finrank_ker (lin d)
  have h3 := Submodule.finrank_quotient_add_finrank (LinearMap.range (lin d))
  have h4 := Submodule.finrank_quotient_add_finrank (LinearMap.range (lin d'))
  simp only [Module.finrank_fintype_fun_eq_card] at h2 h3 h4
  omega

/-- The homology sits in the cokernel of the incoming map. -/
def homToCoker {d' : Matrix ι ι' ℤ_[2]} {d : Matrix κ ι ℤ_[2]} :
    HK (lin d') (lin d) →ₗ[ℤ_[2]] (ι → ℤ_[2]) ⧸ LinearMap.range (lin d') :=
  Submodule.liftQ _ ((LinearMap.range (lin d')).mkQ ∘ₗ (LinearMap.ker (lin d)).subtype)
    (fun x hx => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hx)

omit [Fintype κ] in
/-- **Torsion of the limit homology is the torsion of the incoming cokernel.** -/
theorem length_torsion_HK {d' : Matrix ι ι' ℤ_[2]} {d : Matrix κ ι ℤ_[2]} (h : d * d' = 0) :
    length ℤ_[2] (torsion ℤ_[2] (HK (lin d') (lin d))) =
      length ℤ_[2] (torsion ℤ_[2] ((ι → ℤ_[2]) ⧸ LinearMap.range (lin d'))) := by
  set j := homToCoker (d' := d') (d := d)
  have hj : ∀ x ∈ torsion ℤ_[2] (HK (lin d') (lin d)),
      j x ∈ torsion ℤ_[2] ((ι → ℤ_[2]) ⧸ LinearMap.range (lin d')) := by
    intro x hx
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hx
    exact (Submodule.mem_torsion_iff _).mpr ⟨a, by
      change (a : ℤ_[2]) • j x = 0
      rw [← map_smul]
      change j (a • x) = 0
      rw [ha, map_zero]⟩
  let jt : torsion ℤ_[2] (HK (lin d') (lin d)) →ₗ[ℤ_[2]]
      torsion ℤ_[2] ((ι → ℤ_[2]) ⧸ LinearMap.range (lin d')) :=
    (j ∘ₗ (torsion ℤ_[2] _).subtype).codRestrict _ (fun x => hj x x.2)
  have hjinj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hx' : (LinearMap.range (lin d')).mkQ (y : ι → ℤ_[2]) = 0 := hx
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (lin d'))).mp hx'
  have hbij : Function.Bijective jt := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hjinj (congrArg Subtype.val hxy))
    · rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := (LinearMap.range (lin d')).mkQ_surjective w
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hw
      have haz : (a : ℤ_[2]) • z ∈ LinearMap.range (lin d') := by
        rw [← Submodule.Quotient.mk_eq_zero]
        exact ha
      have hz : z ∈ LinearMap.ker (lin d) := by
        obtain ⟨y, hy⟩ := haz
        have h0 : lin d ((a : ℤ_[2]) • z) = 0 := by
          rw [← hy]
          simp only [lin, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
        rw [map_smul] at h0
        rw [LinearMap.mem_ker]
        funext i
        have := congrFun h0 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left (nonZeroDivisors.coe_ne_zero a)
      let x : HK (lin d') (lin d) := Submodule.Quotient.mk ⟨z, hz⟩
      have hx : x ∈ torsion ℤ_[2] (HK (lin d') (lin d)) := by
        refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
        show Submodule.Quotient.mk ((a : ℤ_[2]) • (⟨z, hz⟩ : LinearMap.ker (lin d))) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact haz
      exact ⟨⟨x, hx⟩, rfl⟩
  exact (LinearEquiv.ofBijective jt hbij).length_eq

/-- Torsion of a finitely generated `ℤ_[2]`-module has finite length. -/
theorem length_torsion_ne_top (Q : Type) [AddCommGroup Q] [Module ℤ_[2] Q]
    [Module.Finite ℤ_[2] Q] : length ℤ_[2] (torsion ℤ_[2] Q) ≠ ⊤ := by
  obtain ⟨N, hN⟩ := exists_two_pow_smul_torsion (Q := Q)
  have h := length_quot_pw (Q := Q) (hN N le_rfl)
  intro htop
  rw [htop] at h
  simp only [add_top] at h
  have hle : length ℤ_[2] (Q ⧸ pw N Q) ≤ length ℤ_[2] Q := length_le_of_surjective _ (mkQ_surjective _)
  -- `Q ⧸ 2^N Q` is a quotient of `Fin r → Zn N`
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[2]) (M := Q)
  let g : (Fin r → ℤ_[2]) →ₗ[ℤ_[2]] Q := Fintype.linearCombination ℤ_[2] s
  have hg : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
  have hle2 : pw N (Fin r → ℤ_[2]) ≤ (pw N Q).comap g := by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_pw.mp hx
    exact mem_pw.mpr ⟨g y, by simp⟩
  let gq := (pw N (Fin r → ℤ_[2])).mapQ (pw N Q) g hle2
  have hgq : Function.Surjective gq := by
    intro z
    obtain ⟨q, rfl⟩ := (pw N Q).mkQ_surjective z
    obtain ⟨x, rfl⟩ := hg q
    exact ⟨(pw N _).mkQ x, rfl⟩
  have hsurj : Function.Surjective
      (gq ∘ₗ ((redPiEquiv N (Fin r)).symm : (Fin r → Zn N) →ₗ[ℤ_[2]] _)) := by
    rw [LinearMap.coe_comp]
    exact hgq.comp (redPiEquiv N (Fin r)).symm.surjective
  have hfin := (length_le_of_surjective _ hsurj).trans (length_zn_pi N (Fin r)).le
  rw [h] at hfin
  exact ENat.natCast_ne_top _ (top_le_iff.mp hfin)

/-- **D1′: the limit complex read off its reductions.** If, eventually in `n`, the reduced homology
at the middle term has length `r * n + c`, then the limit homology has rank `r`, and its torsion
length plus the torsion length of the outgoing cokernel is `c`. -/
theorem limit_read {d' : Matrix ι ι' ℤ_[2]} {d : Matrix κ ι ℤ_[2]} (h : d * d' = 0) {r c : ℕ}
    (hst : ∃ N : ℕ, ∀ n, N ≤ n → length ℤ_[2] (HK (linZ n d') (linZ n d)) = (r * n + c : ℕ)) :
    finrank ℤ_[2] (HK (lin d') (lin d)) = r ∧
      length ℤ_[2] (torsion ℤ_[2] (HK (lin d') (lin d))) +
        length ℤ_[2] (torsion ℤ_[2] ((κ → ℤ_[2]) ⧸ LinearMap.range (lin d))) = c := by
  obtain ⟨N, hN⟩ := hst
  obtain ⟨N1, hN1⟩ := length_cokerZ_eventually d
  obtain ⟨N2, hN2⟩ := length_cokerZ_eventually d'
  have hfr := finrank_HK_add h
  have htor := length_torsion_HK h
  obtain ⟨a, ha⟩ : ∃ a : ℕ,
      length ℤ_[2] (torsion ℤ_[2] ((κ → ℤ_[2]) ⧸ LinearMap.range (lin d))) = a :=
    ⟨_, (ENat.natCast_toNat (length_torsion_ne_top _)).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ,
      length ℤ_[2] (torsion ℤ_[2] ((ι → ℤ_[2]) ⧸ LinearMap.range (lin d'))) = b :=
    ⟨_, (ENat.natCast_toNat (length_torsion_ne_top _)).symm⟩
  set M := max N (max N1 N2)
  have key : ∀ n, M ≤ n → r * n + c + Fintype.card κ * n =
      n * finrank ℤ_[2] ((κ → ℤ_[2]) ⧸ LinearMap.range (lin d)) + a +
        (n * finrank ℤ_[2] ((ι → ℤ_[2]) ⧸ LinearMap.range (lin d')) + b) := by
    intro n hn
    have e := length_HKZ_add h n
    rw [hN n (le_trans (le_max_left _ _) hn),
      hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn),
      hN2 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn), ha, hb] at e
    exact_mod_cast e
  have k1 := key M le_rfl
  have k2 := key (M + 1) (Nat.le_succ M)
  have hr : r = finrank ℤ_[2] (HK (lin d') (lin d)) := by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.succ_mul, Nat.succ_mul] at k2
    omega
  refine ⟨hr.symm, ?_⟩
  rw [htor, ha, hb]
  have : c = b + a := by
    subst hr
    nlinarith [k1, hfr]
  rw [this]
  norm_cast

end Matrices

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
