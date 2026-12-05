import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.ConeAssembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ConeStage

/-!
# Rank 10, Phase 2: the moving disk is injective at the limit

The stage disk differential of the moving-prime switch is `twoPlaceBlock F r 1 1 =
diag(F − r, F − r)` with `tr F = a_r`, `det F = r`, so its determinant is `(r (r + 1 − a_r))²`.
The moving prime changes with the stage; the limit disk differential is injective exactly when the
`2`-adic valuation of these determinants stays bounded along `U`, which the moving character's trace
bound (`¬ 2^(c+1) ∣ 1 − a_r + r`) gives:
* `det_twoPlaceBlock_one`, `det_sub_smul_one_fin_two`: `det = ((F − r)·det)²`, `det(F − r) = r(r+1−a)`;
* `not_two_pow_dvd_sq`: `r` odd and `¬ 2^(c+1) ∣ 1 − a + r` ⇒ `¬ 2^(2c+1) ∣ (r (r+1−a))²`;
* `ulimZ_ne_zero_of`, `ulimZ_intCast_ne_zero`: a `U`-limit whose stage values are eventually nonzero
  mod a fixed `2^B` is nonzero;
* **`hq_of_stage_dets`**: stage determinants `(d s : ZMod (2^s))` with `¬ 2^B ∣ d s` along `U` ⇒
  `ker (lin (mlim qd)) = ⊥`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix Filter
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

section Det

variable {K : Type} [CommRing K]

theorem det_twoPlaceBlock_one (F : Matrix (Fin 2) (Fin 2) K) (q : K) :
    (ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock F q 1 1).det = ((F - q • 1).det) ^ 2 := by
  unfold ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock
  rw [one_smul, Matrix.det_fromBlocks_zero₂₁, sq]

theorem det_sub_smul_one_fin_two (F : Matrix (Fin 2) (Fin 2) K) (q a : K) (ha : F.trace = a)
    (hd : F.det = q) : (F - q • 1).det = q * (q + 1 - a) := by
  rw [Matrix.trace_fin_two] at ha
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [Fin.isValue, ↓reduceIte, mul_one, one_ne_zero, zero_ne_one, mul_zero, sub_zero]
  linear_combination hd - q * ha

end Det

section Arith

theorem not_two_pow_dvd_sq (r a : ℤ) (c : ℕ) (hr : Odd r) (h : ¬ (2 : ℤ) ^ (c + 1) ∣ 1 - a + r) :
    ¬ (2 : ℤ) ^ (2 * c + 1) ∣ (r * (r + 1 - a)) ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hx0 : r + 1 - a ≠ 0 := by
    intro h0
    apply h
    rw [show 1 - a + r = r + 1 - a by ring, h0]
    exact dvd_zero _
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact (Int.not_even_iff_odd.mpr hr) ⟨0, rfl⟩
  have hvx : padicValInt 2 (r + 1 - a) ≤ c := by
    have h' : ¬ ((2 : ℕ) : ℤ) ^ (c + 1) ∣ r + 1 - a := by
      rw [show r + 1 - a = 1 - a + r by ring]
      exact_mod_cast h
    rw [padicValInt_dvd_iff] at h'
    omega
  have hvr : padicValInt 2 r = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro h2
    exact (Int.not_even_iff_odd.mpr hr) (even_iff_two_dvd.mpr (by exact_mod_cast h2))
  have hy0 : r * (r + 1 - a) ≠ 0 := mul_ne_zero hr0 hx0
  have hv : padicValInt 2 ((r * (r + 1 - a)) ^ 2) = 2 * padicValInt 2 (r + 1 - a) := by
    rw [sq, padicValInt.mul hy0 hy0, padicValInt.mul hr0 hx0, hvr]
    ring
  intro hdvd
  have hdvd' : ((2 : ℕ) : ℤ) ^ (2 * c + 1) ∣ (r * (r + 1 - a)) ^ 2 := by exact_mod_cast hdvd
  rw [padicValInt_dvd_iff] at hdvd'
  rcases hdvd' with h0 | hle
  · exact pow_ne_zero 2 hy0 h0
  · omega

end Arith

section Limit

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)

/-- A `U`-limit whose stage values are eventually nonzero mod `2^B` is nonzero. -/
theorem ulimZ_ne_zero_of (B : ℕ) (x : SR)
    (h : ∀ᶠ s in U, ∃ hB : B ≤ s, ZMod.castHom (pow_dvd_pow 2 hB) (ZMod (2 ^ B)) (x s) ≠ 0) :
    ulimZ U hU x ≠ 0 := by
  intro h0
  obtain ⟨s, ⟨hB, hs⟩, ⟨hB', hs'⟩⟩ := ((ulimZ_spec U hU B x).and h).exists
  rw [h0, map_zero] at hs
  exact hs' hs

/-- Integer stage values not divisible by a fixed `2^B` along `U` have a nonzero limit. -/
theorem ulimZ_intCast_ne_zero (d : ℕ → ℤ) (B : ℕ) (hd : ∀ᶠ s in U, ¬ (2 : ℤ) ^ B ∣ d s) :
    ulimZ U hU (fun s => (d s : ZMod (2 ^ s))) ≠ 0 := by
  apply ulimZ_ne_zero_of U hU B
  filter_upwards [eventually_le_of_cofinite U hU B, hd] with s hs hds
  refine ⟨hs, ?_⟩
  rw [map_intCast]
  intro h0
  apply hds
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (d s) (2 ^ B)).mp h0
  exact_mod_cast this

/-- **The limit disk differential is injective** when the stage determinants are integers not
divisible by a fixed `2^B` along `U`. -/
theorem hq_of_stage_dets {Q : Type} [Fintype Q] [DecidableEq Q]
    (qd : ∀ s, Matrix Q Q (ZMod (2 ^ s))) (d : ℕ → ℤ) (B : ℕ)
    (hdet : ∀ᶠ s in U, (qd s).det = (d s : ZMod (2 ^ s)))
    (hd : ∀ᶠ s in U, ¬ (2 : ℤ) ^ B ∣ d s) :
    LinearMap.ker (lin (mlim U hU qd)) = ⊥ := by
  apply hq_of_det
  rw [det_mlim, ulimZ_congr U hU hdet]
  exact ulimZ_intCast_ne_zero U hU d B hd

end Limit

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
