import ZInQBridge.RootNumber.TwistAtlas
import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
import OAI.NumberTheory.RankCircuits.XL.Classic.Score

/-!
# The functional equation of a twist by the Jacobi character

Let `f` be a weight-two cusp form on `Γ₀(N)` with `f | W_N = −w f`, and let `ℓ` be odd, squarefree and prime to
`N`, so that `χ = J(· | ℓ)` is a primitive real character modulo `ℓ`. The twist

  `g(z) = ∑_{u mod ℓ} χ(u) f(z + u/ℓ)`

has the `q`-expansion `G(χ) ∑ χ(n) a_n qⁿ` (`score_twistSum`), where `G(χ) ≠ 0` is the Gauss sum; it is a cusp
form on `Γ₀(Nℓ²)` (`invAt_twistSum`); and `g | W_{Nℓ²} = −w χ(−N) g` (`fricke_twistSum`). The last two are matrix
identities in `GL₂(ℚ)`:

* for `γ = (a b; c d) ∈ Γ₀(Nℓ²)`: `U(u/ℓ) γ = δ U(u d²/ℓ)` with `δ ∈ Γ₀(N)`;
* for a unit `u` modulo `ℓ` and `v = −(uN)⁻¹`: `U(u/ℓ) W_{Nℓ²} = γ₁ · (ℓ I) W_N U(v/ℓ)` with `γ₁ ∈ Γ₀(N)`.

After division by the Gauss sum, the Mellin transform in openai/math (`Cadence`) gives an entire
`L`-function with the Euler factors
of `twistAtlas A ℓ` and a functional equation of sign `w · J(−N | ℓ)` (`exists_twist_completion`).
-/

namespace ZInQ.Bridge.RootNumber

open OAI.NumberTheory.RankCircuits.XL.Classic
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups NumberTheorySymbols

noncomputable section

variable {ℓ : ℕ} [NeZero ℓ]

/-- The twist of `f` by the Jacobi character modulo `ℓ`, before normalization by the Gauss sum:
`∑_{u mod ℓ} J(u | ℓ) f(z + u/ℓ)`. -/
def twistSum (ℓ : ℕ) [NeZero ℓ] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ u : ZMod ℓ, jacobiChar ℓ u • (f ∣[(2:ℤ)] Umat ((u.val : ℚ) / ℓ))

/-- The `q`-expansion of the twist: `G(χ) χ(n) a_n`. -/
theorem score_twistSum (hsf : Squarefree ℓ) (hodd : Odd ℓ) {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hf : Score f a) :
    Score (twistSum ℓ f) (fun n => gaussSum (jacobiChar ℓ) (ZMod.stdAddChar (N := ℓ)) *
      (((J((n : ℤ) | ℓ) : ℤ) : ℂ) * a n)) := by
  unfold twistSum
  convert Score.sum (fun u : ZMod ℓ => (hf.shift ((u.val : ℚ) / ℓ)).smul (jacobiChar ℓ u))
    Finset.univ using 1
  funext n
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show gaussSum (jacobiChar ℓ) (ZMod.stdAddChar (N := ℓ)) * (((J((n : ℤ) | ℓ) : ℤ) : ℂ) * a n) =
      a n * (((J((n : ℤ) | ℓ) : ℤ) : ℂ) * gaussSum (jacobiChar ℓ) (ZMod.stdAddChar (N := ℓ))) by ring,
    ← sum_jacobiChar_mul_exp hsf hodd n, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- `J(u⁻¹ | ℓ) = J(u | ℓ)` for a unit `u` modulo `ℓ`. -/
theorem jacobiChar_inv_unit (ℓ : ℕ) [NeZero ℓ] (u : (ZMod ℓ)ˣ) :
    jacobiChar ℓ ((u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) = jacobiChar ℓ (u : ZMod ℓ) := by
  have h1 : jacobiChar ℓ ((u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * jacobiChar ℓ (u : ZMod ℓ) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h2 := jacobiChar_mul_self ℓ u
  linear_combination jacobiChar ℓ (u : ZMod ℓ) * h1 -
    jacobiChar ℓ ((u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * h2

/-- The twist is a sum over the units modulo `ℓ` only. -/
theorem twistSum_eq_sum_units (f : ℍ → ℂ) :
    twistSum ℓ f = ∑ u : (ZMod ℓ)ˣ,
      jacobiChar ℓ (u : ZMod ℓ) • (f ∣[(2:ℤ)] Umat ((((u : ZMod ℓ)).val : ℚ) / ℓ)) := by
  rw [twistSum]
  symm
  refine Fintype.sum_of_injective (fun u : (ZMod ℓ)ˣ => (u : ZMod ℓ)) Units.val_injective _ _ ?_
    fun _ => rfl
  intro x hx
  have hx' : ¬IsUnit x := fun ⟨u, hu⟩ => hx ⟨u, hu⟩
  rw [MulChar.map_nonunit _ hx', zero_smul]

/-- **The twist is invariant under `Γ₀(Nℓ²)`.** -/
theorem invAt_twistSum {N : ℕ} {f : ℍ → ℂ} (hf : InvAt 2 (Gamma0 N) f) :
    InvAt 2 (Gamma0 (N * ℓ ^ 2)) (twistSum ℓ f) := by
  intro γ hγ
  obtain ⟨t, ht⟩ := gamma0_dvd hγ
  have hγℓ : γ ∈ Gamma0 ℓ := gamma0_le (Dvd.dvd.mul_left (dvd_pow_self ℓ two_ne_zero) N) hγ
  have had : (γ 0 0 : ZMod ℓ) * γ 1 1 = 1 := gamma0_ad hγℓ
  let dU : (ZMod ℓ)ˣ := ⟨(γ 1 1 : ZMod ℓ), (γ 0 0 : ZMod ℓ), by rw [mul_comm]; exact had, had⟩
  have hℓq : (ℓ : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  have hc : ((γ 1 0 : ℤ) : ℚ) = (N : ℚ) * (ℓ : ℚ) ^ 2 * (t : ℚ) := by
    rw [ht]; push_cast; ring
  have key : ∀ u : ZMod ℓ, (f ∣[(2:ℤ)] Umat ((u.val : ℚ) / ℓ)) ∣[(2:ℤ)] qsl γ =
      f ∣[(2:ℤ)] Umat (((u * ((dU : ZMod ℓ) * dU)).val : ℚ) / ℓ) := by
    intro u
    have hcong : (((u.val : ℤ) * γ 1 1 - γ 0 0 * ((u * ((dU : ZMod ℓ) * dU)).val : ℤ) : ℤ) :
        ZMod ℓ) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      show u * (γ 1 1 : ZMod ℓ) - (γ 0 0 : ZMod ℓ) * (u * ((γ 1 1 : ZMod ℓ) * (γ 1 1 : ZMod ℓ))) = 0
      linear_combination (-(u * (γ 1 1 : ZMod ℓ))) * had
    obtain ⟨e, he⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcong
    have he' : (u.val : ℚ) * (γ 1 1 : ℚ) -
        (γ 0 0 : ℚ) * ((u * ((dU : ZMod ℓ) * dU)).val : ℚ) = (ℓ : ℚ) * (e : ℚ) := by
      exact_mod_cast he
    obtain ⟨δ, hδ, hδv⟩ := factor_qsl (γ 0 0 + (u.val : ℤ) * N * ℓ * t)
      (γ 0 1 + e - (u.val : ℤ) * ((u * ((dU : ZMod ℓ) * dU)).val : ℤ) * N * t)
      ((N : ℤ) * ((ℓ : ℤ) ^ 2 * t)) (γ 1 1 - (N : ℤ) * ℓ * t * ((u * ((dU : ZMod ℓ) * dU)).val : ℤ))
      (A := Umat ((u.val : ℚ) / ℓ) * qsl γ) (B := Umat (((u * ((dU : ZMod ℓ) * dU)).val : ℚ) / ℓ))
      (by rw [det_mul_qsl, det_U, det_U])
      (by
        rw [Units.val_mul, val_U, val_U, val_qsl, Matrix.mul_fin_two, Matrix.mul_fin_two]
        push_cast
        apply congr_two
        · rw [hc]; field_simp; ring
        · linear_combination (norm := skip) (1 / (ℓ : ℚ)) * he'
          field_simp
          ring
        · rw [hc]; ring
        · field_simp; ring)
    have hδ0 : δ ∈ Gamma0 N := Gamma0_mem.mpr (by rw [hδv]; simp)
    rw [← SlashAction.slash_mul, hδ, SlashAction.slash_mul, hf.qsl_slash δ hδ0]
  have hχD : ∀ u : ZMod ℓ, jacobiChar ℓ (u * ((dU : ZMod ℓ) * dU)) = jacobiChar ℓ u := by
    intro u
    rw [map_mul, map_mul, jacobiChar_mul_self, mul_one]
  rw [← slash_qsl, twistSum, SlashAction.sum_slash]
  refine Fintype.sum_equiv (Units.mulRight (dU * dU)) _ _ fun u => ?_
  rw [rat_smul_slash (by rw [qsl_det]; exact one_pos), key u]
  simp only [Units.mulRight_apply, Units.val_mul, hχD u]

/-- **The Fricke involution of `Γ₀(Nℓ²)` on the twist**: if `f | W_N = −w f`, then
`g | W_{Nℓ²} = −w χ(−N) g`. -/
theorem fricke_twistSum {N : ℕ} (hN : 0 < N) (hcop : Nat.Coprime N ℓ) {f : ℍ → ℂ}
    (hf : InvAt 2 (Gamma0 N) f) {w : ℂ} (he : fricke N f = -w • f) :
    fricke (N * ℓ ^ 2) (twistSum ℓ f) =
      -(w * jacobiChar ℓ (-(N : ZMod ℓ))) • twistSum ℓ f := by
  have hM : 0 < N * ℓ ^ 2 := Nat.mul_pos hN (pow_pos (NeZero.pos ℓ) 2)
  have hℓq : (ℓ : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  have he' : f ∣[(2:ℤ)] W N = -w • f := he
  let nN : (ZMod ℓ)ˣ := ZMod.unitOfCoprime N hcop
  have hnN : ((nN : (ZMod ℓ)ˣ) : ZMod ℓ) = N := ZMod.coe_unitOfCoprime N hcop
  let σ : (ZMod ℓ)ˣ → (ZMod ℓ)ˣ := fun u => u⁻¹ * (-nN)⁻¹
  have hσσ : Function.Involutive σ := by
    intro u
    show (u⁻¹ * (-nN)⁻¹)⁻¹ * (-nN)⁻¹ = u
    rw [mul_inv_rev]
    simp only [inv_inv]
    rw [mul_comm (-nN) u, mul_inv_cancel_right]
  have hrel : ∀ u : (ZMod ℓ)ˣ, (u : ZMod ℓ) * (σ u : ZMod ℓ) * (N : ZMod ℓ) + 1 = 0 := by
    intro u
    have h0 : (-nN)⁻¹ * nN = -1 := by
      have h := inv_mul_cancel (-nN)
      rw [mul_neg] at h
      exact neg_eq_iff_eq_neg.mp h
    have h1 : u * σ u * nN = -1 := by
      show u * (u⁻¹ * (-nN)⁻¹) * nN = -1
      rw [mul_inv_cancel_left, h0]
    have h2 : ((u * σ u * nN : (ZMod ℓ)ˣ) : ZMod ℓ) = ((-1 : (ZMod ℓ)ˣ) : ZMod ℓ) := by rw [h1]
    rw [Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one, hnN] at h2
    linear_combination h2
  have hχN : jacobiChar ℓ ((-nN : (ZMod ℓ)ˣ) : ZMod ℓ) = jacobiChar ℓ (-(N : ZMod ℓ)) := by
    rw [Units.val_neg, hnN]
  have hχσ : ∀ u : (ZMod ℓ)ˣ, jacobiChar ℓ (σ u : ZMod ℓ) =
      jacobiChar ℓ (-(N : ZMod ℓ)) * jacobiChar ℓ (u : ZMod ℓ) := by
    intro u
    show jacobiChar ℓ ((u⁻¹ * (-nN)⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) = _
    rw [Units.val_mul, map_mul, jacobiChar_inv_unit, jacobiChar_inv_unit, hχN, mul_comm]
  have key : ∀ u : (ZMod ℓ)ˣ,
      (f ∣[(2:ℤ)] Umat ((((u : ZMod ℓ)).val : ℚ) / ℓ)) ∣[(2:ℤ)] W (N * ℓ ^ 2) =
        -w • (f ∣[(2:ℤ)] Umat ((((σ u : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℚ) / ℓ)) := by
    intro u
    have hdiv : ((((u : ZMod ℓ).val : ℤ) * ((σ u : ZMod ℓ).val : ℤ) * N + 1 : ℤ) : ZMod ℓ) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hrel u
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiv
    have hk' : (k : ℚ) = (((u : ZMod ℓ).val : ℚ) * ((σ u : ZMod ℓ).val : ℚ) * N + 1) / ℓ := by
      rw [eq_div_iff hℓq]
      have := congrArg (Int.cast : ℤ → ℚ) hk
      push_cast at this
      linarith
    obtain ⟨γ₁, hγ₁, hγ₁v⟩ := factor_qsl k ((u : ZMod ℓ).val) ((N : ℤ) * (σ u : ZMod ℓ).val) ℓ
      (A := Umat ((((u : ZMod ℓ)).val : ℚ) / ℓ) * W (N * ℓ ^ 2))
      (B := Zmat (ℓ : ℚ) * W N * Umat ((((σ u : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℚ) / ℓ))
      (by
        simp only [map_mul, Units.val_mul, det_U, det_W hM, det_W hN, Zmat,
          det_B (mul_self_pos.mpr hℓq)]
        push_cast
        ring)
      (by
        simp only [Units.val_mul]
        rw [val_U, val_W hM, val_Z hℓq, val_W hN, val_U]
        simp only [Matrix.mul_fin_two]
        push_cast
        rw [hk']
        apply congr_two <;> field_simp <;> ring)
    have hγ₁0 : γ₁ ∈ Gamma0 N := Gamma0_mem.mpr (by rw [hγ₁v]; simp)
    have hZ : f ∣[(2:ℤ)] Zmat (ℓ : ℚ) = f := by
      rw [slash_Z hℓq]
      simp
    rw [← SlashAction.slash_mul, hγ₁, SlashAction.slash_mul, hf.qsl_slash γ₁ hγ₁0,
      SlashAction.slash_mul, SlashAction.slash_mul, hZ, he', rat_smul_slash (pos_U _)]
  have hN2 : jacobiChar ℓ (-(N : ZMod ℓ)) * jacobiChar ℓ (-(N : ZMod ℓ)) = 1 := by
    rw [← hχN]
    exact jacobiChar_mul_self ℓ (-nN)
  rw [fricke, ← slash_rat, twistSum_eq_sum_units, SlashAction.sum_slash, Finset.smul_sum]
  refine Fintype.sum_equiv (hσσ.toPerm σ) _ _ fun u => ?_
  rw [Function.Involutive.coe_toPerm, rat_smul_slash (pos_W hM), key u, hχσ u]
  simp only [smul_smul]
  congr 1
  linear_combination (w * jacobiChar ℓ (u : ZMod ℓ)) * hN2

/-- **An `L`-function for the twist, with its functional equation and Euler product.** Let `f` be a cusp
form on `Γ₀(N)` with the coefficients of an atlas `A` and `f | W_N = −w f`, and let `ℓ` be positive, odd, squarefree
and prime to `N`. There are entire `L` and `Λ` with `Λ(s) = (Nℓ²)^{s/2} (2π)^{−s} Γ(s) L(s)` on `Re s > 0`,
`Λ(2 − s) = w J(−N | ℓ) Λ(s)`, and `L` the Euler product of `twistAtlas A ℓ` on `Re s > 3/2`. -/
theorem exists_twist_completion {A : Atlas} {N : ℕ} (hN : 0 < N) {f : CuspForm (Gamma0 N) 2}
    (hf : Score f A.tune) {w : ℂ} (hw : w ≠ 0) (he : fricke N f = -w • (f : ℍ → ℂ))
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hsf : Squarefree ℓ) (hodd : Odd ℓ) (hcop : Nat.Coprime N ℓ) :
    ∃ L Λ : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ Λ ∧
      (∀ s : ℂ, 0 < s.re → Λ s = ((N * ℓ ^ 2 : ℕ) : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) *
        Complex.Gamma s * L s) ∧
      (∀ s : ℂ, Λ (2 - s) = (w * ((J(-(N : ℤ) | ℓ) : ℤ) : ℂ)) * Λ s) ∧
      (∀ s : ℂ, 3 / 2 < s.re → HasProd (fun q : Nat.Primes =>
        (((twistAtlas A ℓ hℓ).poly q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s)))⁻¹) (L s)) := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have : NeZero N := ⟨hN.ne'⟩
  have hM : 0 < N * ℓ ^ 2 := Nat.mul_pos hN (pow_pos hℓ 2)
  have : NeZero (N * ℓ ^ 2) := ⟨hM.ne'⟩
  set Gs := gaussSum (jacobiChar ℓ) (ZMod.stdAddChar (N := ℓ)) with hGs
  have hG : Gs ≠ 0 := gaussSum_jacobiChar_ne_zero hsf hodd
  have hinv : InvAt 2 (Gamma0 (N * ℓ ^ 2)) (twistSum ℓ f) := invAt_twistSum (invAt f)
  have hglob : Global 2 (twistSum ℓ f) := by
    unfold twistSum
    exact Global.sum fun u _ => ((of_cusp (Gamma0_is_congruence N) f).slash _).smul _
  let F : CuspForm (Gamma0 (N * ℓ ^ 2)) 2 := Gs⁻¹ • hglob.bundle hinv
  have hF : (F : ℍ → ℂ) = Gs⁻¹ • twistSum ℓ f := rfl
  have hscore : Score F (twistAtlas A ℓ hℓ).tune := by
    rw [hF]
    convert (score_twistSum hsf hodd hf).smul Gs⁻¹ using 1
    funext n
    simp only [Atlas.tune, Pi.smul_apply, smul_eq_mul, twistAtlas_coeff, Int.cast_mul]
    rw [inv_mul_cancel_left₀ hG]
  have hχ : jacobiChar ℓ (-(N : ZMod ℓ)) = ((J(-(N : ℤ) | ℓ) : ℤ) : ℂ) := by
    rw [← jacobiChar_intCast, Int.cast_neg, Int.cast_natCast]
  have hfr : fricke (N * ℓ ^ 2) F = -(w * ((J(-(N : ℤ) | ℓ) : ℤ) : ℂ)) • (F : ℍ → ℂ) := by
    rw [hF, fricke, ← slash_rat, rat_smul_slash (pos_W hM), slash_rat, ← fricke,
      fricke_twistSum hN hcop (invAt f) he, hχ, smul_comm Gs⁻¹]
  have hc : w * ((J(-(N : ℤ) | ℓ) : ℤ) : ℂ) ≠ 0 := by
    refine mul_ne_zero hw ?_
    rw [← hχ]
    intro h0
    have h1 := jacobiChar_mul_self ℓ (-(ZMod.unitOfCoprime N hcop))
    rw [Units.val_neg, ZMod.coe_unitOfCoprime, h0, zero_mul] at h1
    exact zero_ne_one h1
  obtain ⟨hd, hfe⟩ := Cadence.fe hc hfr
  refine ⟨Cadence.plain F, Cadence.completed F, Cadence.plain_diff hd, hd, fun s hs => ?_, hfe,
    fun s hs => ?_⟩
  · rw [← Cadence.scale_eq]
    exact Cadence.plain_complete hs
  · rw [Cadence.plain_eq hscore hs]
    exact (twistAtlas A ℓ hℓ).euler hs

end

end ZInQ.Bridge.RootNumber
