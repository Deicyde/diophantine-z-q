import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.Numeric

/-!
# Central fibre lane, D1′ (part 1): lengths of reductions modulo `2^n`

Pure `ℤ_[2]`-module algebra.

* `Zn n = ℤ_[2] ⧸ 2^n` has length `n` (`length_zn`).
* `pw n Q = 2^n Q`; reduction `κ → ℤ_[2]` modulo `2^n` is `κ → Zn n` (`redPiEquiv`).
* For a finitely generated `ℤ_[2]`-module `Q`, eventually in `n`,
  `length (Q ⧸ 2^n Q) = n * finrank Q + length (torsion Q)` (`length_quot_pw_eventually`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Module Submodule

/-- The ring `ℤ_[2] ⧸ 2^n`. -/
abbrev Zn (n : ℕ) : Type := ℤ_[2] ⧸ Ideal.span {(2 : ℤ_[2]) ^ n}

theorem two_pow_ne_zero (n : ℕ) : (2 : ℤ_[2]) ^ n ≠ 0 := pow_ne_zero n two_ne_zero

theorem length_zn_one : length ℤ_[2] (Zn 1) = 1 := by
  have h : (Ideal.span {(2 : ℤ_[2]) ^ 1} : Submodule ℤ_[2] ℤ_[2]) =
      IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [PadicInt.maximalIdeal_eq_span_p, pow_one]
    norm_num
  rw [(Submodule.quotEquivOfEq _ _ h).length_eq]
  exact length_kres

/-- `ℤ_[2] ⧸ 2^n` has length `n`. -/
theorem length_zn (n : ℕ) : length ℤ_[2] (Zn n) = n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, length_eq_zero_iff]
    have : Ideal.span {(2 : ℤ_[2]) ^ 0} = ⊤ := by simp
    exact Submodule.Quotient.subsingleton_iff.mpr this
  | succ n ih =>
    let I1 : Submodule ℤ_[2] ℤ_[2] := Ideal.span {(2 : ℤ_[2]) ^ 1}
    let In : Submodule ℤ_[2] ℤ_[2] := Ideal.span {(2 : ℤ_[2]) ^ n}
    let In1 : Submodule ℤ_[2] ℤ_[2] := Ideal.span {(2 : ℤ_[2]) ^ (n + 1)}
    have hle : In1 ≤ LinearMap.ker In.mkQ := by
      intro x hx
      rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_singleton.mpr
        (dvd_trans (pow_dvd_pow 2 (Nat.le_succ n)) (Ideal.mem_span_singleton.mp hx))
    let g : Zn (n + 1) →ₗ[ℤ_[2]] Zn n := In1.liftQ In.mkQ hle
    let m : ℤ_[2] →ₗ[ℤ_[2]] Zn (n + 1) := In1.mkQ ∘ₗ (((2 : ℤ_[2]) ^ n) • LinearMap.id)
    have hle' : I1 ≤ LinearMap.ker m := by
      intro x hx
      rw [LinearMap.mem_ker]
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
      simp only [m, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_singleton.mpr ⟨a, by rw [smul_eq_mul]; ring⟩
    let f : Zn 1 →ₗ[ℤ_[2]] Zn (n + 1) := I1.liftQ m hle'
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      obtain ⟨x, rfl⟩ := I1.mkQ_surjective y
      have hx : (2 : ℤ_[2]) ^ (n + 1) ∣ (2 : ℤ_[2]) ^ n * x := by
        have := (Submodule.Quotient.mk_eq_zero In1).mp hy
        simpa [m, smul_eq_mul] using Ideal.mem_span_singleton.mp this
      rw [pow_succ, mul_dvd_mul_iff_left (two_pow_ne_zero n)] at hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_singleton.mpr (by simpa using hx)
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨x, rfl⟩ := In.mkQ_surjective y
      exact ⟨In1.mkQ x, rfl⟩
    have hfg : Function.Exact f g := by
      intro y
      obtain ⟨x, rfl⟩ := In1.mkQ_surjective y
      constructor
      · intro hy
        have hx : (2 : ℤ_[2]) ^ n ∣ x := by
          have : In.mkQ x = 0 := hy
          exact Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero In).mp this)
        obtain ⟨w, rfl⟩ := hx
        exact ⟨I1.mkQ w, rfl⟩
      · rintro ⟨z, hz⟩
        rw [← hz]
        obtain ⟨w, rfl⟩ := I1.mkQ_surjective z
        show In.mkQ ((2 : ℤ_[2]) ^ n • w) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_span_singleton.mpr ⟨w, by rw [smul_eq_mul]⟩
    rw [length_eq_add_of_exact f g hf hg hfg, length_zn_one, ih]
    norm_cast
    omega

/-- The submodule `2^n Q`. -/
abbrev pw (n : ℕ) (Q : Type*) [AddCommGroup Q] [Module ℤ_[2] Q] : Submodule ℤ_[2] Q :=
  LinearMap.range (((2 : ℤ_[2]) ^ n) • LinearMap.id)

theorem mem_pw {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℤ_[2] Q] {x : Q} :
    x ∈ pw n Q ↔ ∃ y, (2 : ℤ_[2]) ^ n • y = x := by
  simp [pw]

theorem map_pw {n : ℕ} {Q Q' : Type*} [AddCommGroup Q] [Module ℤ_[2] Q] [AddCommGroup Q']
    [Module ℤ_[2] Q'] (e : Q ≃ₗ[ℤ_[2]] Q') : (pw n Q).map (e : Q →ₗ[ℤ_[2]] Q') = pw n Q' := by
  ext x
  rw [Submodule.mem_map, mem_pw]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := mem_pw.mp hy
    exact ⟨e z, by simp⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(2 : ℤ_[2]) ^ n • e.symm y, mem_pw.mpr ⟨_, rfl⟩, by simp⟩

/-- `Q ⧸ 2^n Q` is carried along linear equivalences. -/
def pwQuotEquiv (n : ℕ) {Q Q' : Type*} [AddCommGroup Q] [Module ℤ_[2] Q] [AddCommGroup Q']
    [Module ℤ_[2] Q'] (e : Q ≃ₗ[ℤ_[2]] Q') : (Q ⧸ pw n Q) ≃ₗ[ℤ_[2]] (Q' ⧸ pw n Q') :=
  Submodule.Quotient.equiv _ _ e (map_pw e)

/-- Reduction of `κ → ℤ_[2]` modulo `2^n`. -/
def redPi (n : ℕ) (κ : Type*) : (κ → ℤ_[2]) →ₗ[ℤ_[2]] (κ → Zn n) :=
  LinearMap.pi fun j => (Ideal.span {(2 : ℤ_[2]) ^ n}).mkQ ∘ₗ LinearMap.proj j

theorem redPi_apply (n : ℕ) {κ : Type*} (x : κ → ℤ_[2]) (j : κ) :
    redPi n κ x j = Ideal.Quotient.mk _ (x j) := rfl

theorem redPi_surjective (n : ℕ) (κ : Type*) : Function.Surjective (redPi n κ) := by
  intro y
  choose x hx using fun j => Ideal.Quotient.mk_surjective (y j)
  exact ⟨x, funext fun j => hx j⟩

theorem ker_redPi (n : ℕ) (κ : Type*) : LinearMap.ker (redPi n κ) = pw n (κ → ℤ_[2]) := by
  ext x
  rw [LinearMap.mem_ker, mem_pw]
  constructor
  · intro hx
    have : ∀ j, (2 : ℤ_[2]) ^ n ∣ x j := fun j => by
      have := congrFun hx j
      rw [redPi_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem] at this
      exact Ideal.mem_span_singleton.mp this
    choose y hy using this
    exact ⟨y, funext fun j => by simp [hy j, smul_eq_mul]⟩
  · rintro ⟨y, rfl⟩
    funext j
    rw [redPi_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨y j, by simp [smul_eq_mul]⟩

/-- `(κ → ℤ_[2]) ⧸ 2^n ≃ (κ → Zn n)`. -/
def redPiEquiv (n : ℕ) (κ : Type*) : ((κ → ℤ_[2]) ⧸ pw n (κ → ℤ_[2])) ≃ₗ[ℤ_[2]] (κ → Zn n) :=
  (Submodule.quotEquivOfEq _ _ (ker_redPi n κ).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (redPi_surjective n κ))

theorem length_zn_pi (n : ℕ) (κ : Type*) [Fintype κ] :
    length ℤ_[2] (κ → Zn n) = (Fintype.card κ * n : ℕ) := by
  rw [length_pi, length_zn, ENat.card_eq_coe_fintype_card]
  norm_cast

section Torsion

variable {Q : Type*} [AddCommGroup Q] [Module ℤ_[2] Q]

theorem mem_torsion_of_two_pow_smul {n : ℕ} {y : Q} (h : (2 : ℤ_[2]) ^ n • y ∈ torsion ℤ_[2] Q) :
    y ∈ torsion ℤ_[2] Q := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp h
  have h2 : (2 : ℤ_[2]) ^ n ∈ nonZeroDivisors ℤ_[2] :=
    mem_nonZeroDivisors_of_ne_zero (two_pow_ne_zero n)
  refine (Submodule.mem_torsion_iff _).mpr ⟨a * ⟨_, h2⟩, ?_⟩
  rw [mul_smul]
  exact ha

/-- A finitely generated torsion module is killed by a power of `2`. -/
theorem exists_two_pow_smul_torsion [Module.Finite ℤ_[2] Q] :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ t ∈ torsion ℤ_[2] Q, (2 : ℤ_[2]) ^ n • t = 0 := by
  have hT : IsTorsion ℤ_[2] (torsion ℤ_[2] Q) := torsion_isTorsion
  obtain ⟨a, ha, hnz⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hT
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero hnz
  refine ⟨a.valuation, fun n hn t ht => ?_⟩
  have hspec := PadicInt.unitCoeff_spec ha0
  have hat : a • (⟨t, ht⟩ : torsion ℤ_[2] Q) = 0 :=
    (Submodule.mem_annihilator.mp ha) _ Submodule.mem_top
  have hat' : a • t = 0 := congrArg Subtype.val hat
  rw [hspec] at hat'
  have hv : (2 : ℤ_[2]) ^ a.valuation • t = 0 := by
    have := congrArg (fun z => ((PadicInt.unitCoeff ha0)⁻¹ : ℤ_[2]ˣ) • z) hat'
    simp only [smul_zero] at this
    rw [← this, Units.smul_def, ← mul_smul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
    norm_num
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, mul_comm, mul_smul, hv, smul_zero]

/-- `length (Q ⧸ 2^n Q) = n * finrank Q + length (torsion Q)` once `2^n` kills the torsion. -/
theorem length_quot_pw [Module.Finite ℤ_[2] Q] {n : ℕ}
    (hn : ∀ t ∈ torsion ℤ_[2] Q, (2 : ℤ_[2]) ^ n • t = 0) :
    length ℤ_[2] (Q ⧸ pw n Q) = (n * finrank ℤ_[2] Q : ℕ) + length ℤ_[2] (torsion ℤ_[2] Q) := by
  set T := torsion ℤ_[2] Q
  have hle : pw n Q ≤ (pw n (Q ⧸ T)).comap T.mkQ := by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_pw.mp hx
    exact mem_pw.mpr ⟨T.mkQ y, by simp⟩
  let π : (Q ⧸ pw n Q) →ₗ[ℤ_[2]] ((Q ⧸ T) ⧸ pw n (Q ⧸ T)) := (pw n Q).mapQ _ T.mkQ hle
  let ι : T →ₗ[ℤ_[2]] (Q ⧸ pw n Q) := (pw n Q).mkQ ∘ₗ T.subtype
  have hι : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    have : (t : Q) ∈ pw n Q := (Submodule.Quotient.mk_eq_zero _).mp ht
    obtain ⟨y, hy⟩ := mem_pw.mp this
    have hyT : y ∈ T := mem_torsion_of_two_pow_smul (hy ▸ t.2)
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ← hy]
    exact hn y hyT
  have hπ : Function.Surjective π := by
    intro z
    obtain ⟨w, rfl⟩ := (pw n (Q ⧸ T)).mkQ_surjective z
    obtain ⟨x, rfl⟩ := T.mkQ_surjective w
    exact ⟨(pw n Q).mkQ x, rfl⟩
  have hex : Function.Exact ι π := by
    intro z
    obtain ⟨x, rfl⟩ := (pw n Q).mkQ_surjective z
    constructor
    · intro hz
      have : T.mkQ x ∈ pw n (Q ⧸ T) := (Submodule.Quotient.mk_eq_zero _).mp hz
      obtain ⟨w, hw⟩ := mem_pw.mp this
      obtain ⟨y, rfl⟩ := T.mkQ_surjective w
      have hxy : x - (2 : ℤ_[2]) ^ n • y ∈ T := by
        rw [← Submodule.Quotient.mk_eq_zero]
        show T.mkQ (x - (2 : ℤ_[2]) ^ n • y) = 0
        rw [map_sub, map_smul, hw, sub_self]
      refine ⟨⟨_, hxy⟩, ?_⟩
      show (pw n Q).mkQ (x - (2 : ℤ_[2]) ^ n • y) = (pw n Q).mkQ x
      rw [map_sub, sub_eq_self, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact mem_pw.mpr ⟨y, rfl⟩
    · rintro ⟨t, ht⟩
      rw [← ht]
      show (pw n (Q ⧸ T)).mkQ (T.mkQ (t : Q)) = 0
      rw [show T.mkQ (t : Q) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr t.2, map_zero]
  have hfree : Module.Free ℤ_[2] (Q ⧸ T) := free_of_finite_type_torsion_free'
  have hrk : finrank ℤ_[2] (Q ⧸ T) = finrank ℤ_[2] Q := by
    have := Submodule.finrank_quotient_add_finrank T
    rw [IsTorsion.finrank_eq_zero (torsion_isTorsion (R := ℤ_[2]) (M := Q))] at this
    omega
  let b := Module.finBasisOfFinrankEq ℤ_[2] (Q ⧸ T) hrk
  have hF : length ℤ_[2] ((Q ⧸ T) ⧸ pw n (Q ⧸ T)) = (finrank ℤ_[2] Q * n : ℕ) := by
    rw [(pwQuotEquiv n b.equivFun).length_eq, (redPiEquiv n _).length_eq, length_zn_pi,
      Fintype.card_fin]
  rw [length_eq_add_of_exact ι π hι hπ hex, hF, add_comm, mul_comm]

/-- Eventually in `n`, `length (Q ⧸ 2^n Q) = n * finrank Q + length (torsion Q)`. -/
theorem length_quot_pw_eventually [Module.Finite ℤ_[2] Q] :
    ∃ N : ℕ, ∀ n, N ≤ n → length ℤ_[2] (Q ⧸ pw n Q) =
      (n * finrank ℤ_[2] Q : ℕ) + length ℤ_[2] (torsion ℤ_[2] Q) := by
  obtain ⟨N, hN⟩ := exists_two_pow_smul_torsion (Q := Q)
  exact ⟨N, fun n hn => length_quot_pw (hN n hn)⟩

end Torsion

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
