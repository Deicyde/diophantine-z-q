import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeLimit

/-!
# Central fibre lane, D: stages over `ℤ_[2] ⧸ 2^s`

The stage rings of the project (`Rz s = ℤ_[2] ⧸ 2^s`) are `ℤ_[2]`-algebras, so stage modules carry
`ℤ_[2]`-lengths directly. This file runs the `U`-limit on them.

* `znEquiv n : Zn n ≃+* ZMod (2 ^ n)`, `znEquiv_mk`.
* `ulimZn U hU : (∀ s, Zn s) →+* ℤ_[2]`, `ulimZn_spec` (`ulimZn x ≡ x s mod 2^n` for `U`-many `s`).
* `mlimZn`, `ConeRetract.ulimZn` (the limit package over `ℤ_[2]`).
* **`disk_bound_of_stage`**: a stage bound `length_{ℤ_[2]} (coker qd_s) ≤ c` for `U`-many `s` gives
  the hypothesis of `disk_of_stage_bound` for the limit disk matrix.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Matrix Module Submodule Filter

theorem toZModPow_surj (n : ℕ) : Function.Surjective (PadicInt.toZModPow (p := 2) n) :=
  fun z => ⟨(z.val : ℤ_[2]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

theorem ker_toZModPow_two (n : ℕ) :
    RingHom.ker (PadicInt.toZModPow (p := 2) n) = Ideal.span {(2 : ℤ_[2]) ^ n} := by
  rw [PadicInt.ker_toZModPow]
  norm_num

/-- `ℤ_[2] ⧸ 2^n ≃ ZMod (2^n)`. -/
def znEquiv (n : ℕ) : Zn n ≃+* ZMod (2 ^ n) :=
  (Ideal.quotEquivOfEq (ker_toZModPow_two n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (toZModPow_surj n))

theorem znEquiv_mk (n : ℕ) (a : ℤ_[2]) :
    znEquiv n (Ideal.Quotient.mk _ a) = PadicInt.toZModPow n a := by
  simp only [znEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem span_two_pow_le {n s : ℕ} (h : n ≤ s) :
    Ideal.span {(2 : ℤ_[2]) ^ s} ≤ Ideal.span {(2 : ℤ_[2]) ^ n} :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow 2 h)

theorem znEquiv_factor {n s : ℕ} (h : n ≤ s) (y : Zn s) :
    znEquiv n (Ideal.Quotient.factor (span_two_pow_le h) y) =
      ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n)) (znEquiv s y) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.factor_mk, znEquiv_mk, znEquiv_mk]
  exact (congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 2) n s h)) a).symm

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)

/-- The `U`-limit of stage elements of `ℤ_[2] ⧸ 2^s`. -/
def ulimZn : (∀ s, Zn s) →+* ℤ_[2] :=
  (ulimZ U hU).comp (RingHom.pi fun s => (znEquiv s).toRingHom.comp (Pi.evalRingHom (fun s => Zn s) s))

/-- `ulimZn x ≡ x s (mod 2^n)` for `U`-many `s`. -/
theorem ulimZn_spec (n : ℕ) (x : ∀ s, Zn s) :
    ∀ᶠ s in U, ∃ h : n ≤ s,
      Ideal.Quotient.factor (span_two_pow_le h) (x s) = Ideal.Quotient.mk _ (ulimZn U hU x) := by
  filter_upwards [ulimZ_spec U hU n (fun s => znEquiv s (x s))] with s ⟨h, hs⟩
  refine ⟨h, (znEquiv n).injective ?_⟩
  rw [znEquiv_factor h, znEquiv_mk]
  exact hs

/-- The entrywise `U`-limit of stage matrices over `ℤ_[2] ⧸ 2^s`. -/
def mlimZn {m n : Type*} (A : ∀ s, Matrix m n (Zn s)) : Matrix m n ℤ_[2] :=
  (stk A).map (ulimZn U hU)

/-- The limit matrix reduces to the stage matrices: entrywise, for `U`-many `s`. -/
theorem mlimZn_spec {m n : Type*} [Finite m] [Finite n] (A : ∀ s, Matrix m n (Zn s)) (k : ℕ) :
    ∀ᶠ s in U, ∃ h : k ≤ s, (A s).map (Ideal.Quotient.factor (span_two_pow_le h)) =
      (mlimZn U hU A).map (Ideal.Quotient.mk _) := by
  have hall : ∀ᶠ s in U, ∀ i j, ∃ h : k ≤ s,
      Ideal.Quotient.factor (span_two_pow_le h) (A s i j) =
        Ideal.Quotient.mk _ (ulimZn U hU (fun s => A s i j)) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact ulimZn_spec U hU k (fun s => A s i j)
  filter_upwards [hall, eventually_le_of_cofinite U hU k] with s hs hk
  refine ⟨hk, ?_⟩
  funext i j
  obtain ⟨_, e⟩ := hs i j
  exact e

/-- **The limit package over `ℤ_[2]` from stages over `ℤ_[2] ⧸ 2^s`.** -/
def ConeRetract.ulimZn {X0 X1 X2 X3 Y0 Y1 Y2 Y3 Q : Type*}
    [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
    [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
    {xd0 : ∀ s, Matrix X1 X0 (Zn s)} {xd1 : ∀ s, Matrix X2 X1 (Zn s)}
    {xd2 : ∀ s, Matrix X3 X2 (Zn s)} {yd0 : ∀ s, Matrix Y1 Y0 (Zn s)}
    {yd1 : ∀ s, Matrix Y2 Y1 (Zn s)} {yd2 : ∀ s, Matrix Y3 Y2 (Zn s)}
    (D : ∀ s, ConeRetract (Zn s) Q (xd0 s) (xd1 s) (xd2 s) (yd0 s) (yd1 s) (yd2 s)) :
    ConeRetract ℤ_[2] Q (mlimZn U hU xd0) (mlimZn U hU xd1) (mlimZn U hU xd2) (mlimZn U hU yd0)
      (mlimZn U hU yd1) (mlimZn U hU yd2) :=
  (ConeRetract.stack D).map (ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ulimZn U hU)

/-- A stage matrix as a `ℤ_[2]`-linear map. -/
def linS {m n : Type*} [Fintype n] [DecidableEq n] (s : ℕ) (A : Matrix m n (Zn s)) :
    (n → Zn s) →ₗ[ℤ_[2]] (m → Zn s) :=
  (Matrix.toLin' A).restrictScalars ℤ_[2]

/-- **The stage bound passes to the limit disk.** If the stage cokernels have `ℤ_[2]`-length at
most `c` for `U`-many `s`, the reductions of the limit matrix have cokernels of length at most `c`. -/
theorem disk_bound_of_stage {Q : Type} [Fintype Q] [DecidableEq Q] (qd : ∀ s, Matrix Q Q (Zn s))
    {c : ℕ} (hb : ∀ᶠ s in U,
      Module.length ℤ_[2] ((Q → Zn s) ⧸ LinearMap.range (linS s (qd s))) ≤ c) :
    ∀ N : ℕ, ∃ n, N ≤ n ∧
      Module.length ℤ_[2] ((Q → Zn n) ⧸ LinearMap.range (linZ n (mlimZn U hU qd))) ≤ c := by
  intro N
  refine ⟨N, le_rfl, ?_⟩
  obtain ⟨s, ⟨h, hA⟩, hs⟩ := ((mlimZn_spec U hU qd N).and hb).exists
  let fac : Zn s →ₐ[ℤ_[2]] Zn N := Ideal.Quotient.factorₐ ℤ_[2] (span_two_pow_le h)
  let π : (Q → Zn s) →ₗ[ℤ_[2]] (Q → Zn N) := LinearMap.pi fun i => fac.toLinearMap ∘ₗ LinearMap.proj i
  have hπ : Function.Surjective π := by
    intro y
    choose x hx using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {(2 : ℤ_[2]) ^ N}) (y i)
    refine ⟨fun i => Ideal.Quotient.mk _ (x i), funext fun i => ?_⟩
    show fac (Ideal.Quotient.mk _ (x i)) = y i
    rw [← hx i]
    exact Ideal.Quotient.factor_mk (span_two_pow_le h) _
  have hle : LinearMap.range (linS s (qd s)) ≤
      (LinearMap.range (linZ N (mlimZn U hU qd))).comap π := by
    rintro _ ⟨v, rfl⟩
    refine ⟨π v, ?_⟩
    funext i
    show ((mlimZn U hU qd).map (Ideal.Quotient.mk _) *ᵥ π v) i = fac ((qd s *ᵥ v) i)
    rw [← hA]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rfl
  let ψ := (LinearMap.range (linS s (qd s))).mapQ _ π hle
  have hψ : Function.Surjective ψ := by
    intro z
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨Submodule.mkQ _ x, rfl⟩
  exact (length_le_of_surjective ψ hψ).trans hs

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
