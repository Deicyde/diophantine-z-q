import ZInQKernel.Contrib.OneProof.PoleS12.SparseDescent
import ZInQKernel.Contrib.OneProof.PoleRCPointHyp

/-!
# A restricted converse outside exceptional layers

The original restricted converse implies the sparsity premise here by
emptiness. The argument only uses its rank-one conclusion on the order-eight
two-Selmer stratum and can tolerate exceptions there. No converse or
summability estimate is assumed implicitly.
-/

namespace ZInQ.Manuscript.PoleS12.PrimeExtension

open SelmerTwoPower PoleRC

/-- Failures of the genuine restricted converse on the minimal Selmer
stratum used in the simultaneous construction. -/
def ConverseFailure (m : ℕ) : Prop :=
  0 < m ∧ Squarefree m ∧ m % 12 = 11 ∧ Nat.card (selmerAt (curve m) 1) = 8 ∧
    SelmerCorankOne (curve m) ∧ ¬ AnalyticRankOne (curve m)

theorem sparse_of_restrictedConverse (hrc : RestrictedConverseGenuine) :
    SparseLayers {m | ConverseFailure m} := by
  have h : {m | ConverseFailure m} = ∅ := by
    ext m
    constructor
    · rintro ⟨hp, hsf, h12, _, hs, hf⟩
      exact (hf (hrc m hp hsf h12 hs)).elim
    · simp
  rw [h]
  exact sparseLayers_of_tail 0 fun _ _ => by simp [Thin, layer]

theorem Defect.converseFailure {m : ℕ} (h : Defect m) (hc : CasselsIVThm11Elliptic)
    (hr : PoleRCPointHyp) : ConverseFailure m := by
  have hs := (h.exceptional hc).2.1
  obtain ⟨hp, hsf, h12, hsel, hfin, _⟩ := h
  refine ⟨hp, hsf, h12, hsel, hs, fun ha => ?_⟩
  obtain ⟨P, hP⟩ := hr m hp hsf h12 ((kummerSelmerM_proof m hp hsf).symm.trans hsel) ha
  exact hP (isOfFinAddOrder_of_finite P)

/-- Replacing the pointwise restricted converse by the sparse-layers
condition is sufficient for the very same pole polynomial. -/
theorem pole_of_sparse_converse (hc : CasselsIVThm11Elliptic) (hr : PoleRCPointHyp)
    (hs : SparseLayers {m | ConverseFailure m}) : ZInQ.PoleCompleteness := by
  by_contra hf
  obtain ⟨i, j, hij⟩ := divergence_of_not_pole hf (S := {m | ConverseFailure m})
    (fun _ h => h.converseFailure hc hr)
  obtain ⟨t, h1, h2⟩ := hs i j
  exact (hij t).elim (fun h => h h1) (fun h => h h2)

end ZInQ.Manuscript.PoleS12.PrimeExtension

#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.sparse_of_restrictedConverse
#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.pole_of_sparse_converse
