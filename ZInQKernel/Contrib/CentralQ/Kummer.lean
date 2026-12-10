import ZInQKernel.Contrib.CentralQ.Bridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.KummerE

/-!
# Rank 10 `central`, part (c): the Kummer side from `KummerPerfect`

For `X = kummerModel hP` (si's finite free model of `C_K`), the four integral ranks `0, 1, 1, 0`
used by `centralKummerDims_of_cone` follow from `hP.shape` (`outside` at `n = 0`, `rank_one`,
`rank_two`, `rank_three`) through the model quasi-isomorphism (`kummerH`, `kummerH1`–`kummerH3`
of the central-fibre lane's `KummerE`): **`kummerModel_ranks`**. Hence **`centralKummerDims_baseCx_kummer`**:
the field `central` from `hP`, the cone package and the rational dimensions of `K₀`.

Kinds: PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.CentralQ

open Module Filter
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect kummerModel)
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Manuscript.RC.Rings (rhoT)
open ZInQ.Contrib.OneProof.GenuineSelmerB (fourMap baseCx CentralKummerDims)

variable {K : Type} [Field K] [NumberField K]
  {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))}
  {W : WeierstrassCurve K} [W.IsElliptic]
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}

/-- **`H⁰` of the Kummer model vanishes**: `ker d⁰ = 0`, from `hP.shape.outside 0`. PROVED. -/
theorem kummerModel_ker_d0 (hP : KummerPerfect S W hFull) :
    LinearMap.ker (lin (kummerModel hP).d0) = ⊥ := by
  have hC : Subsingleton ((kummerModel hP).toGCx.toCC.homology 0) :=
    haveI := hP.shape.outside 0 (Or.inl (by norm_num))
    (kummerH hP 0).toEquiv.subsingleton
  have e := ccHomologyEquiv (kummerModel hP).toGCx (-1) 0 1 (by norm_num) rfl
  have hH : Subsingleton (HK ((kummerModel hP).toGCx.d (-1) 0 (by norm_num))
      ((kummerModel hP).toGCx.d 0 1 rfl)) := e.symm.toEquiv.subsingleton
  have hX : Subsingleton ((kummerModel hP).toGCx.X (-1)) :=
    inferInstanceAs (Subsingleton (Empty → ℤ_[2]))
  have hk : LinearMap.ker ((kummerModel hP).toGCx.d 0 1 rfl) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h0 := Subsingleton.elim (h := hH) (Submodule.Quotient.mk ⟨x, hx⟩) 0
    obtain ⟨y, hy⟩ := (hk_mk_eq_zero _ hx).1 h0
    rw [Subsingleton.elim y 0, map_zero] at hy
    rw [← hy]
    exact Submodule.zero_mem _
  rw [← kummerModel_d01 hP]
  exact hk

/-- **The integral ranks `0, 1, 1, 0` of the Kummer model** from `hP.shape`. PROVED. -/
theorem kummerModel_ranks (hP : KummerPerfect S W hFull) :
    finrank ℤ_[2] (LinearMap.ker (lin (kummerModel hP).d0)) = 0 ∧
      finrank ℤ_[2] (HK (lin (kummerModel hP).d0) (lin (kummerModel hP).d1)) = 1 ∧
      finrank ℤ_[2] (HK (lin (kummerModel hP).d1) (lin (kummerModel hP).d2)) = 1 ∧
      finrank ℤ_[2] (HK (lin (kummerModel hP).d2)
        (0 : _ →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [kummerModel_ker_d0 hP, finrank_bot]
  · rw [(kummerH1 hP).finrank_eq]; exact hP.shape.rank_one
  · rw [(kummerH2 hP).finrank_eq]; exact hP.shape.rank_two
  · rw [(kummerH3 hP).finrank_eq]; exact hP.shape.rank_three

variable {m0 m1 m2 : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The rational Kummer homology is finite dimensional** (from `hP.finite` and
`rationalKummerHomologyIso`; the route of `Ms7Mx.RepA.Fields`). PROVED. -/
theorem finiteDimensional_rationalKummer (hP : KummerPerfect S W hFull) (n : ℤ) :
    FiniteDimensional ℚ_[2]
      ((ZInQ.Manuscript.RC53Assist.CentralKummer.rationalKummerComplex S W hFull).homology n) := by
  have hfin : Module.Finite ℤ_[2]
      ((ZInQ.Manuscript.RC53Assist.CentralKummer.compactKummerComplex S W hFull).homology n) :=
    hP.finite n
  have hbc : Module.Finite ℚ_[2] (TensorProduct ℤ_[2] ℚ_[2]
      ((ZInQ.Manuscript.RC53Assist.CentralKummer.compactKummerComplex S W hFull).homology n)) :=
    Module.Finite.base_change ℤ_[2] ℚ_[2] _
  exact @Module.Finite.equiv ℚ_[2] _ _ _ _ _ _ _ hbc
    (ZInQ.Manuscript.RC53Assist.CentralKummer.rationalKummerHomologyIso S W hFull n).toLinearEquiv.symm

/-- **The field `central` from `KummerPerfect`, the cone package and the rational dimensions of
`K₀`.** The Kummer side of the cone is `kummerModel hP`; the central side is the central-fibre
lane's `mlim`
of the `t = 0` stage reductions. PROVED. -/
theorem centralKummerDims_baseCx_kummer (hP : KummerPerfect S W hFull)
    (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n)
    (D : ConeHEquiv ℤ_[2] Q (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2
      (mlim U hU (fun s => ((c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((c s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((c s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))))
    (hq : LinearMap.ker (lin D.qd) = ⊥)
    (K₀ : CochainComplex (ModuleCat ℚ_[2]) ℤ)
    (hfin : ∀ n, FiniteDimensional ℚ_[2] (K₀.homology n))
    (h0 : finrank ℚ_[2] (K₀.homology 0) = 0) (h1 : finrank ℚ_[2] (K₀.homology 1) = 1)
    (h2 : finrank ℚ_[2] (K₀.homology 2) = 1) (h3 : finrank ℚ_[2] (K₀.homology 3) = 0) :
    CentralKummerDims (fourMap rhoT (baseCx c hU f n hs)) K₀ := by
  obtain ⟨hx0, hx1, hx2, hx3⟩ := kummerModel_ranks hP
  exact centralKummerDims_baseCx_mlim c hU f n hs D hq K₀ hfin h0 h1 h2 h3 hx0 hx1 hx2 hx3

/-- **The field `central` at the rational Kummer complex** (= `kummerK0` by `rfl`): from `hP`,
the cone package and the four rational dimensions (rep builder A's `dim0_of_kp`–`dim3_of_kp`).
PROVED. -/
theorem central_of_kummerPerfect (hP : KummerPerfect S W hFull)
    (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n)
    (D : ConeHEquiv ℤ_[2] Q (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2
      (mlim U hU (fun s => ((c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((c s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((c s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))))
    (hq : LinearMap.ker (lin D.qd) = ⊥)
    (h0 : finrank ℚ_[2]
      ((ZInQ.Manuscript.RC53Assist.CentralKummer.rationalKummerComplex S W hFull).homology 0) = 0)
    (h1 : finrank ℚ_[2]
      ((ZInQ.Manuscript.RC53Assist.CentralKummer.rationalKummerComplex S W hFull).homology 1) = 1)
    (h2 : finrank ℚ_[2]
      ((ZInQ.Manuscript.RC53Assist.CentralKummer.rationalKummerComplex S W hFull).homology 2) = 1)
    (h3 : finrank ℚ_[2]
      ((ZInQ.Manuscript.RC53Assist.CentralKummer.rationalKummerComplex S W hFull).homology 3) = 0) :
    CentralKummerDims (fourMap rhoT (baseCx c hU f n hs))
      (ZInQ.Manuscript.RC53Assist.CentralKummer.rationalKummerComplex S W hFull) :=
  centralKummerDims_baseCx_kummer hP c hU f n hs D hq _ (finiteDimensional_rationalKummer hP)
    h0 h1 h2 h3

end ZInQ.Contrib.CentralQ
