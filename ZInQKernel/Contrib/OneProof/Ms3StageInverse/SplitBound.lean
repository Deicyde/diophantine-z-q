import ZInQKernel.Contrib.OneProof.Ms3StageInverse.ConeBound
import ZInQKernel.Contrib.OneProof.RC.Limits.FieldModel

/-!
# A split inclusion whose quotient has killed cohomology

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5334): replacing the unramified condition by
the full one at the moving prime is a split inclusion of Selmer complexes whose quotient is the
singular complex `Q`. If the cohomology of the quotient is killed by `μ`, so are the kernel and
the cokernel of the inclusion on cohomology.

* `SplitInclusion.coordQ_d` (PROVED): the quotient coordinate commutes with the differentials.
* **`gLamQI_splitInclusion`** (PROVED).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (SplitInclusion)

variable {S : Type} [CommRing S] {CP CR : GCx S}

/-- **The quotient coordinate commutes with the differentials.** PROVED. -/
theorem coordQ_d (E : SplitInclusion CP CR) (a b : ℤ) (h : a + 1 = b) (z : CR.X a) :
    E.coordQ b (CR.d a b h z) = E.dQ a b h (E.coordQ a z) := by
  conv_lhs => rw [← E.decompose a z]
  rw [map_add, map_add, ← E.i_d, E.coordQ_i, zero_add]
  rfl

/-- **A split inclusion whose quotient has cohomology killed by `μ`** has kernel and cokernel
on cohomology killed by `μ`, in every degree. PROVED. -/
theorem gLamQI_splitInclusion (E : SplitInclusion CP CR) {μ : S}
    (hQ : GKilled E.quotientCx μ) : GLamQI E.i μ Set.univ where
  ker j _ i hij x hx y hy := by
    have hq : E.dQ i j hij (E.coordQ i y) = 0 := by
      rw [← coordQ_d, ← hy, E.coordQ_i]
    obtain ⟨q', hq'⟩ : ∃ q' : ↥(E.Qc (i - 1)), E.dQ (i - 1) i (by omega) q' = μ • E.coordQ i y :=
      hQ (i - 1) i j (by omega) hij (E.coordQ i y) hq
    set y' := μ • y - CR.d (i - 1) i (by omega) (q' : CR.X (i - 1)) with hy'
    have hcy : E.coordQ i y' = 0 := by
      rw [hy', map_sub, map_smul, coordQ_d, E.coordQ_Q, hq', sub_self]
    have hdec := E.decompose i y'
    rw [hcy, Submodule.coe_zero, add_zero] at hdec
    refine ⟨E.coordP i y', E.inj j ?_⟩
    rw [E.i_d, hdec, hy', map_sub, map_smul, CR.d_d, sub_zero, ← hy, map_smul]
  coker j _ i hij y hy := by
    have hq : E.dQ j (j + 1) rfl (E.coordQ j y) = 0 := by
      rw [← coordQ_d, hy, map_zero]
    obtain ⟨q', hq'⟩ : ∃ q' : ↥(E.Qc i), E.dQ i j hij q' = μ • E.coordQ j y :=
      hQ i j (j + 1) hij rfl (E.coordQ j y) hq
    set y'' := μ • y - CR.d i j hij (q' : CR.X i) with hy''
    have hcy : E.coordQ j y'' = 0 := by
      rw [hy'', map_sub, map_smul, coordQ_d, E.coordQ_Q, hq', sub_self]
    have hdec := E.decompose j y''
    rw [hcy, Submodule.coe_zero, add_zero] at hdec
    refine ⟨E.coordP j y'', E.inj (j + 1) ?_, (q' : CR.X i), ?_⟩
    · rw [E.i_d, hdec, hy'', map_sub, map_smul, hy, smul_zero, CR.d_d, sub_zero, map_zero]
    · rw [hdec, hy'', sub_add_cancel]

end ZInQ.Contrib.OneProof.Ms3StageInverse
