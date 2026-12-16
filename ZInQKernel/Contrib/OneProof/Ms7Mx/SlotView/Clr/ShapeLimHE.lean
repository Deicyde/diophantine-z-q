import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeConv

/-!
# clrIn-univ, chain-built transfer (γ): stagewise data at the limit

* **`heqI_slim`** (definition): stagewise homotopy equivalences, on a set of stages in the
  ultrafilter, give one between the matrix ultralimits;
* `slim_padD0/1/2` (PROVED): the ultralimit of padded reindexed stage complexes is the padded
  reindexed ultralimit;
* **`slim_mem_maximalIdeal`** (PROVED): if the stage entries eventually lie in the image of the
  maximal ideal of `Λ`, the limit entry lies in the maximal ideal of `Λ`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG

open Matrix Filter IsLocalRing
open ZInQ.Manuscript.RC.Limits (StageA stageMap stageMap_surjective ker_stageMap stageIdeal
  mem_stageIdeal_iff Lambda)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA scalarMatLim scalarMatLim_mul ulimA_spec)

variable {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)

section HE

variable {X0 X1 X2 X3 : Type} [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3]
  [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  {d0 e0 : ∀ i, Matrix X1 X0 (StageA i)} {d1 e1 : ∀ i, Matrix X2 X1 (StageA i)}
  {d2 e2 : ∀ i, Matrix X3 X2 (StageA i)} {G : Set ℕ}
  (H : ∀ i, i ∈ G → HEqI (d0 i) (d1 i) (d2 i) (e0 i) (e1 i) (e2 i))

/-- **Stagewise homotopy equivalences at the limit.** Definition. -/
def heqI_slim (hG : ∀ᶠ i in (U : Filter ℕ), i ∈ G) :
    HEqI (scalarMatLim (ulimA U hU) d0) (scalarMatLim (ulimA U hU) d1)
      (scalarMatLim (ulimA U hU) d2) (scalarMatLim (ulimA U hU) e0)
      (scalarMatLim (ulimA U hU) e1) (scalarMatLim (ulimA U hU) e2) where
  f0 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).f0)
  f1 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).f1)
  f2 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).f2)
  f3 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).f3)
  g0 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).g0)
  g1 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).g1)
  g2 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).g2)
  g3 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).g3)
  h1 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).h1)
  h2 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).h2)
  h3 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).h3)
  k1 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).k1)
  k2 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).k2)
  k3 := scalarMatLim (ulimA U hU) (stg G fun i h => (H i h).k3)
  cf0 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi]; exact (H i hi).cf0)
  cf1 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi]; exact (H i hi).cf1)
  cf2 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi]; exact (H i hi).cf2)
  cg0 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi]; exact (H i hi).cg0)
  cg1 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi]; exact (H i hi).cg1)
  cg2 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi]; exact (H i hi).cg2)
  hgf0 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul, ← slim_one hU, ← slim_add]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi, stg_of_mem _ hi]; exact (H i hi).hgf0)
  hgf1 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul, ← scalarMatLim_mul, ← slim_add, ← slim_one hU,
      ← slim_add]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi, stg_of_mem _ hi, stg_of_mem _ hi]
      exact (H i hi).hgf1)
  hgf2 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul, ← scalarMatLim_mul, ← slim_add, ← slim_one hU,
      ← slim_add]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi, stg_of_mem _ hi, stg_of_mem _ hi]
      exact (H i hi).hgf2)
  hgf3 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul, ← slim_one hU, ← slim_add]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi, stg_of_mem _ hi]; exact (H i hi).hgf3)
  hfg0 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul, ← slim_one hU, ← slim_add]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi, stg_of_mem _ hi]; exact (H i hi).hfg0)
  hfg1 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul, ← scalarMatLim_mul, ← slim_add, ← slim_one hU,
      ← slim_add]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi, stg_of_mem _ hi, stg_of_mem _ hi]
      exact (H i hi).hfg1)
  hfg2 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul, ← scalarMatLim_mul, ← slim_add, ← slim_one hU,
      ← slim_add]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi, stg_of_mem _ hi, stg_of_mem _ hi]
      exact (H i hi).hfg2)
  hfg3 := by
    rw [← scalarMatLim_mul, ← scalarMatLim_mul, ← slim_one hU, ← slim_add]
    exact slim_congr hU (hG.mono fun i hi => by
      rw [stg_of_mem _ hi, stg_of_mem _ hi, stg_of_mem _ hi]; exact (H i hi).hfg3)

end HE

section PadLim

variable {Y0 Y1 Y2 Y3 K X0 X1 X2 X3 : Type} [DecidableEq K]

omit [DecidableEq K] in
/-- The ultralimit of padded reindexed `d⁰`s. PROVED. -/
theorem slim_padD0 (a : ∀ i, Matrix Y1 Y0 (StageA i)) (e1 : X1 ≃ Y1 ⊕ K) (e0 : X0 ≃ Y0) :
    scalarMatLim (ulimA U hU) (fun i => (padD0 (K := K) (a i)).submatrix e1 e0) =
      (padD0 (K := K) (scalarMatLim (ulimA U hU) a)).submatrix e1 e0 := by
  refine Matrix.ext fun r c => ?_
  show ulimA U hU (fun i => padD0 (K := K) (a i) (e1 r) (e0 c)) =
    padD0 (K := K) (scalarMatLim (ulimA U hU) a) (e1 r) (e0 c)
  rcases e1 r with y | k
  · rfl
  · exact map_zero (ulimA U hU)

/-- The ultralimit of padded reindexed `d¹`s. PROVED. -/
theorem slim_padD1 (a : ∀ i, Matrix Y2 Y1 (StageA i)) (e2 : X2 ≃ Y2 ⊕ K) (e1 : X1 ≃ Y1 ⊕ K) :
    scalarMatLim (ulimA U hU) (fun i => (padD1 (K := K) (a i)).submatrix e2 e1) =
      (padD1 (K := K) (scalarMatLim (ulimA U hU) a)).submatrix e2 e1 := by
  refine Matrix.ext fun r c => ?_
  show ulimA U hU (fun i => padD1 (K := K) (a i) (e2 r) (e1 c)) =
    padD1 (K := K) (scalarMatLim (ulimA U hU) a) (e2 r) (e1 c)
  rcases e2 r with y | k <;> rcases e1 c with y' | k'
  · rfl
  · exact map_zero (ulimA U hU)
  · exact map_zero (ulimA U hU)
  · by_cases h : k = k'
    · subst h
      simp only [padD1, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq]
      exact map_one (ulimA U hU)
    · simp only [padD1, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_ne h]
      exact map_zero (ulimA U hU)

omit [DecidableEq K] in
/-- The ultralimit of padded reindexed `d²`s. PROVED. -/
theorem slim_padD2 (a : ∀ i, Matrix Y3 Y2 (StageA i)) (e3 : X3 ≃ Y3) (e2 : X2 ≃ Y2 ⊕ K) :
    scalarMatLim (ulimA U hU) (fun i => (padD2 (K := K) (a i)).submatrix e3 e2) =
      (padD2 (K := K) (scalarMatLim (ulimA U hU) a)).submatrix e3 e2 := by
  refine Matrix.ext fun r c => ?_
  show ulimA U hU (fun i => padD2 (K := K) (a i) (e3 r) (e2 c)) =
    padD2 (K := K) (scalarMatLim (ulimA U hU) a) (e3 r) (e2 c)
  rcases e2 c with y | k
  · rfl
  · exact map_zero (ulimA U hU)

end PadLim

section Min

/-- The maximal ideal of `Λ` is the first stage ideal. PROVED. -/
theorem maximalIdeal_le_stageIdeal_one : maximalIdeal Lambda ≤ stageIdeal 1 := by
  intro x hx
  rw [mem_stageIdeal_iff]
  intro k hk
  obtain rfl : k = 0 := by omega
  rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff] at hx
  rw [pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  by_contra h
  exact hx ((PadicInt.isUnit_iff (p := 2)).2 (by
    rcases lt_or_eq_of_le (PadicInt.norm_le_one (PowerSeries.constantCoeff x)) with h1 | h1
    · exact absurd ((PadicInt.norm_lt_one_iff_dvd _).1 h1) (by exact_mod_cast h)
    · exact h1))

/-- **Minimality at the limit** from eventual stagewise minimality. PROVED. -/
theorem ulimA_mem_maximalIdeal {a : ∀ i, StageA i}
    (ha : ∀ᶠ i in (U : Filter ℕ), a i ∈ Ideal.map (stageMap i) (maximalIdeal Lambda)) :
    ulimA U hU a ∈ maximalIdeal Lambda := by
  have hlift : ∀ i, a i ∈ Ideal.map (stageMap i) (maximalIdeal Lambda) →
      ∃ y ∈ maximalIdeal Lambda, stageMap i y = a i := fun i h =>
    (Ideal.mem_map_iff_of_surjective _ (stageMap_surjective i)).1 h
  choose! y hy hya using hlift
  have hspec := ulimA_spec hU (x := y) (a := a) (ha.mono fun i hi => hya i hi) 1
  obtain ⟨i, hi1, hi2⟩ := (hspec.and ha).exists
  have h0 : stageMap 1 (y i) = 0 := by
    rw [← RingHom.mem_ker, ker_stageMap]
    exact maximalIdeal_le_stageIdeal_one (hy i hi2)
  have hk : ulimA U hU a ∈ RingHom.ker (stageMap 1) := by
    rw [RingHom.mem_ker, ← hi1, h0]
  rw [ker_stageMap] at hk
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  rw [mem_stageIdeal_iff] at hk
  have h2 := hk 0 (by norm_num)
  rw [pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h2
  have hu' := (PowerSeries.isUnit_iff_constantCoeff.1 hu)
  exact (PadicInt.not_isUnit_iff (p := 2)).2 ((PadicInt.norm_lt_one_iff_dvd _).2
    (by exact_mod_cast h2)) hu'

/-- Matrix form. PROVED. -/
theorem slim_mem_maximalIdeal {m n : Type} {A : ∀ i, Matrix m n (StageA i)}
    (hA : ∀ᶠ i in (U : Filter ℕ), ∀ r c, A i r c ∈ Ideal.map (stageMap i) (maximalIdeal Lambda))
    (r : m) (c : n) : scalarMatLim (ulimA U hU) A r c ∈ maximalIdeal Lambda :=
  ulimA_mem_maximalIdeal hU (hA.mono fun _ hi => hi r c)

end Min

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr.ShapeG
