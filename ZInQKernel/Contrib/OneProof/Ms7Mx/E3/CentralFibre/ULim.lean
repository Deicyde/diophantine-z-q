import Mathlib

/-!
# Central fibre lane, D-a: the U-limit of stage data, and transfer of matrix identities

Pure Mathlib. For an ultrafilter `U` on `ℕ` finer than the cofinite filter, and the stage rings
`ZMod (2 ^ s)`:

* `digit U hU n x` is the `U`-limit of the reductions `x s mod 2^n` (`s ≥ n`), a ring hom;
* `ulimZ U hU : (∀ s, ZMod (2 ^ s)) →+* ℤ_[2]` is their `2`-adic limit (`PadicInt.lift`), with
  `toZModPow n (ulimZ x) ≡ x s mod 2^n` for `U`-many `s` (`ulimZ_spec`);
* `ulimZ` depends only on the `U`-germ (`ulimZ_congr`);
* `mlim`: the entrywise limit of stage matrices of a fixed size; products, sums, identities and
  every matrix identity that holds for `U`-many `s` pass to the limit (`mlim_mul`, `mlim_eq_of`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Filter

/-- The stage rings, all at once. -/
abbrev SR : Type := ∀ s : ℕ, ZMod (2 ^ s)

section Limit

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)

/-- A finite-valued sequence is eventually constant along an ultrafilter. -/
theorem exists_eventually_eq {α : Type*} [Finite α] (g : ℕ → α) : ∃ a, ∀ᶠ s in U, g s = a := by
  obtain ⟨a, ha⟩ := Ultrafilter.eq_pure_of_finite (U.map g)
  refine ⟨a, ?_⟩
  have : {a} ∈ (U.map g : Filter α) := by rw [ha]; exact Filter.mem_pure.mpr rfl
  exact this

theorem eq_of_eventually {α : Type*} {g : ℕ → α} {a b : α} (ha : ∀ᶠ s in U, g s = a)
    (hb : ∀ᶠ s in U, g s = b) : a = b := by
  obtain ⟨s, h1, h2⟩ := (ha.and hb).exists
  exact h1.symm.trans h2

theorem eventually_le_of_cofinite (hU : (U : Filter ℕ) ≤ cofinite) (n : ℕ) : ∀ᶠ s in U, n ≤ s :=
  hU (Filter.eventually_cofinite.mpr ((Set.finite_lt_nat n).subset fun _ hs => not_le.mp hs))

/-- Reduction from stage `s` to stage `n` (zero below `n`; only used for `n ≤ s`). -/
def redTo (n s : ℕ) (y : ZMod (2 ^ s)) : ZMod (2 ^ n) :=
  if h : n ≤ s then ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n)) y else 0

theorem redTo_of_le {n s : ℕ} (h : n ≤ s) (y : ZMod (2 ^ s)) :
    redTo n s y = ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n)) y := by simp [redTo, h]

example (n : ℕ) : Finite (ZMod (2 ^ n)) := inferInstance

/-- The `n`-th digit of the `U`-limit. -/
def digitFun (n : ℕ) (x : SR) : ZMod (2 ^ n) :=
  Classical.choose (exists_eventually_eq U fun s => redTo n s (x s))

theorem digitFun_spec (n : ℕ) (x : SR) : ∀ᶠ s in U, redTo n s (x s) = digitFun U n x :=
  Classical.choose_spec (exists_eventually_eq U fun s => redTo n s (x s))

theorem digitFun_eq {n : ℕ} {x : SR} {a : ZMod (2 ^ n)} (h : ∀ᶠ s in U, redTo n s (x s) = a) :
    digitFun U n x = a :=
  eq_of_eventually U (digitFun_spec U n x) h

/-- The `n`-th digit is a ring hom. -/
def digit (n : ℕ) : SR →+* ZMod (2 ^ n) where
  toFun := digitFun U n
  map_one' := digitFun_eq U <| (eventually_le_of_cofinite U hU n).mono fun s hs => by
    rw [redTo_of_le hs]; exact map_one _
  map_mul' x y := digitFun_eq U <|
    ((eventually_le_of_cofinite U hU n).and ((digitFun_spec U n x).and (digitFun_spec U n y))).mono
      fun s ⟨hs, hx, hy⟩ => by
        rw [← hx, ← hy, redTo_of_le hs, redTo_of_le hs, redTo_of_le hs]
        exact map_mul _ _ _
  map_zero' := digitFun_eq U <| (eventually_le_of_cofinite U hU n).mono fun s hs => by
    rw [redTo_of_le hs]; exact map_zero _
  map_add' x y := digitFun_eq U <|
    ((eventually_le_of_cofinite U hU n).and ((digitFun_spec U n x).and (digitFun_spec U n y))).mono
      fun s ⟨hs, hx, hy⟩ => by
        rw [← hx, ← hy, redTo_of_le hs, redTo_of_le hs, redTo_of_le hs]
        exact map_add _ _ _

theorem digit_compat (k1 k2 : ℕ) (hk : k1 ≤ k2) :
    (ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2 ^ k1))).comp (digit U hU k2) = digit U hU k1 := by
  ext x
  show ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2 ^ k1)) (digitFun U k2 x) = digitFun U k1 x
  symm
  refine digitFun_eq U ?_
  filter_upwards [eventually_le_of_cofinite U hU k2, digitFun_spec U k2 x] with s hs hx
  rw [← hx, redTo_of_le hs, redTo_of_le (hk.trans hs)]
  exact (congrFun (congrArg DFunLike.coe (ZMod.castHom_comp (pow_dvd_pow 2 hk)
    (pow_dvd_pow 2 hs))) (x s)).symm

/-- **The `U`-limit** of stage elements, in `ℤ_[2]`. -/
def ulimZ : SR →+* ℤ_[2] := PadicInt.lift (digit_compat U hU)

theorem toZModPow_ulimZ (n : ℕ) (x : SR) :
    PadicInt.toZModPow n (ulimZ U hU x) = digit U hU n x :=
  congrFun (congrArg DFunLike.coe (PadicInt.lift_spec (digit_compat U hU) n)) x

/-- `ulimZ x ≡ x s (mod 2^n)` for `U`-many `s`. -/
theorem ulimZ_spec (n : ℕ) (x : SR) :
    ∀ᶠ s in U, ∃ h : n ≤ s, ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n)) (x s) =
      PadicInt.toZModPow n (ulimZ U hU x) := by
  filter_upwards [eventually_le_of_cofinite U hU n, digitFun_spec U n x] with s hs hx
  exact ⟨hs, by rw [toZModPow_ulimZ, ← redTo_of_le hs]; exact hx⟩

/-- `ulimZ` depends only on the `U`-germ. -/
theorem ulimZ_congr {x y : SR} (h : ∀ᶠ s in U, x s = y s) : ulimZ U hU x = ulimZ U hU y := by
  apply (PadicInt.ext_of_toZModPow (p := 2)).mp
  intro n
  rw [toZModPow_ulimZ, toZModPow_ulimZ]
  show digitFun U n x = digitFun U n y
  refine digitFun_eq U ?_
  filter_upwards [h, digitFun_spec U n y] with s hs hy
  rw [hs, hy]

/-- The limit of the reductions of a fixed `2`-adic integer is itself. -/
theorem ulimZ_toZModPow (a : ℤ_[2]) : ulimZ U hU (fun s => PadicInt.toZModPow s a) = a := by
  apply (PadicInt.ext_of_toZModPow (p := 2)).mp
  intro n
  rw [toZModPow_ulimZ]
  show digitFun U n _ = _
  refine digitFun_eq U ?_
  filter_upwards [eventually_le_of_cofinite U hU n] with s hs
  rw [redTo_of_le hs]
  exact congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 2) n s hs)) a

section Matrices

variable {m n o : Type*}

/-- The entrywise `U`-limit of stage matrices of a fixed size. -/
def mlim (A : ∀ s, Matrix m n (ZMod (2 ^ s))) : Matrix m n ℤ_[2] :=
  fun i j => ulimZ U hU (fun s => A s i j)

theorem mlim_congr {A B : ∀ s, Matrix m n (ZMod (2 ^ s))} (h : ∀ᶠ s in U, A s = B s) :
    mlim U hU A = mlim U hU B := by
  funext i j
  exact ulimZ_congr U hU (h.mono fun s hs => by rw [hs])

theorem mlim_mul [Fintype n] (A : ∀ s, Matrix m n (ZMod (2 ^ s)))
    (B : ∀ s, Matrix n o (ZMod (2 ^ s))) :
    mlim U hU (fun s => A s * B s) = mlim U hU A * mlim U hU B := by
  funext i k
  have hs : (fun s => (A s * B s) i k) =
      ∑ j, ((fun s => A s i j) * (fun s => B s j k) : SR) := by
    funext s
    simp [Matrix.mul_apply, Finset.sum_apply]
  simp only [mlim, Matrix.mul_apply]
  rw [show (fun s => ∑ j, A s i j * B s j k) = fun s => (A s * B s) i k from rfl, hs, map_sum]
  simp only [map_mul]

theorem mlim_add (A B : ∀ s, Matrix m n (ZMod (2 ^ s))) :
    mlim U hU (fun s => A s + B s) = mlim U hU A + mlim U hU B := by
  funext i j
  simp only [mlim, Matrix.add_apply]
  rw [← map_add]
  rfl

theorem mlim_sub (A B : ∀ s, Matrix m n (ZMod (2 ^ s))) :
    mlim U hU (fun s => A s - B s) = mlim U hU A - mlim U hU B := by
  funext i j
  simp only [mlim, Matrix.sub_apply]
  rw [← map_sub]
  rfl

theorem mlim_zero : mlim U hU (fun _ => (0 : Matrix m n (ZMod (2 ^ _)))) = 0 := by
  funext i j
  simp only [mlim, Matrix.zero_apply]
  exact map_zero _

theorem mlim_one [DecidableEq n] : mlim U hU (fun _ => (1 : Matrix n n (ZMod (2 ^ _)))) = 1 := by
  funext i j
  simp only [mlim, Matrix.one_apply]
  by_cases h : i = j
  · simp only [h, ↓reduceIte]; exact map_one _
  · simp only [h, ↓reduceIte]; exact map_zero _

/-- **Transfer**: a product identity that holds for `U`-many `s` holds in the limit. -/
theorem mlim_mul_eq_of [Fintype n] {A : ∀ s, Matrix m n (ZMod (2 ^ s))}
    {B : ∀ s, Matrix n o (ZMod (2 ^ s))} {C : ∀ s, Matrix m o (ZMod (2 ^ s))}
    (h : ∀ᶠ s in U, A s * B s = C s) : mlim U hU A * mlim U hU B = mlim U hU C := by
  rw [← mlim_mul]
  exact mlim_congr U hU h

/-- The limit of the reductions of a fixed `2`-adic matrix is itself. -/
theorem mlim_map_toZModPow (A : Matrix m n ℤ_[2]) :
    mlim U hU (fun s => A.map (PadicInt.toZModPow s)) = A := by
  funext i j
  exact ulimZ_toZModPow U hU (A i j)

end Matrices

end Limit

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
