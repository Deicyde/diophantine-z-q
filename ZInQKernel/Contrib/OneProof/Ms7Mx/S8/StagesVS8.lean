import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseZeroStaged

/-!
# The retained boundaries (4.5) along a class scaling

Manuscript `diophantine_zq.tex`, the retained boundary (4.5) (tex 3895–3968). If two stage-matrix families
have the same `d₀` blocks and the start classes of the second are `L_f` times those of the first up to
the `2`-adic stage ideals, the boundaries of the first give boundaries of the second with the multiplier
`L_f · L`, the same `jay`, and `vv` scaled by `L_f`.

* `exists_stagesV` (PROVED).
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open Filter
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.BaseZeroLimit
open ZInQ.Contrib.OneProof.MsHeegnerStages

/-- **The boundaries (4.5) along a class scaling**: with `stageD0 c′ = stageD0 c` and
`stageZeta c′ − L_f · stageZeta c` in the `2`-adic stage ideals (eventually), a `PackageStages45 c U P`
gives a `PackageStages45 c′ U P` with multiplier `L_f · L`, the same `jay` and `vv` scaled by `L_f`.
PROVED. -/
theorem exists_stagesV {m0 m1 m2 : ℕ} {G : Type} [AddCommGroup G] {P : G} {U : Ultrafilter ℕ}
    (c c' : ℕ → ChainMat LamI m0 m1 m2) (Lf : ℤ) (hLf : Lf ≠ 0)
    (hd0 : ∀ᶠ i in (U : Filter ℕ), stageD0 c' i = stageD0 c i)
    (hz : ∀ᶠ i in (U : Filter ℕ), ∀ a, stageZeta c' i a - (Lf : ℤ_[2]) * stageZeta c i a ∈
      twoAdicStage i)
    (st : PackageStages45 c U P) :
    ∃ st' : PackageStages45 c' U P, st'.L = Lf * st.L ∧ st'.stage = st.stage ∧ st'.jay = st.jay ∧
      st'.vv = fun i => (Lf : ℤ_[2]) • st.vv i := by
  refine ⟨⟨Lf * st.L, mul_ne_zero hLf st.hL, st.stage, st.jay, fun i => (Lf : ℤ_[2]) • st.vv i, ?_⟩,
    rfl, rfl, rfl, rfl⟩
  filter_upwards [st.hstage, hd0, hz] with i hi hdi hzi a
  have h := Ideal.add_mem _ (Ideal.mul_mem_left _ (Lf : ℤ_[2]) (hi a)) (hzi a)
  convert h using 1
  rw [hdi, Matrix.mulVec_smul]
  push_cast
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end ZInQ.Contrib.OneProof.Ms7Mx.S8
