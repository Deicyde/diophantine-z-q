import ZInQKernel.Contrib.CentralQ.Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaCore

/-!
# Rank 10: a model cycle that is not a rational boundary

A block model whose integral `H¹` has rank one carries an integral cycle that is not a rational
boundary (`exists_nonboundary`); for the Kummer model this comes from `kummerModel_ranks`
(`exists_nonboundary_kummer`). It feeds `exists_phi` / `exists_iota_hkappa` when the given point
has rational Kummer class zero.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix Module
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

/-- **A cycle that is not a rational boundary** in a model with integral `H¹` of rank one.
Kind: PROVED. -/
theorem exists_nonboundary {X0 X1 X2 : Type} [Fintype X0] [Fintype X1] [Fintype X2]
    [DecidableEq X0] [DecidableEq X1] [DecidableEq X2]
    (xd0 : Matrix X1 X0 ℤ_[2]) (xd1 : Matrix X2 X1 ℤ_[2])
    (h : finrank ℤ_[2] (HK (lin xd0) (lin xd1)) = 1) :
    ∃ κ : X1 → ℤ_[2], xd1 *ᵥ κ = 0 ∧ ¬ ∃ u, vq κ = mq xd0 *ᵥ u := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℤ_[2])
    (M := HK (lin xd0) (lin xd1)) (n := 1) h.ge
  obtain ⟨⟨κ, hκ⟩, hmk⟩ := Submodule.Quotient.mk_surjective _ (f 0)
  refine ⟨κ, LinearMap.mem_ker.1 hκ, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨N, hN⟩ := exists_scale_vec u
  have hint : xd0 *ᵥ intVec u N hN = (2 : ℤ_[2]) ^ N • κ := by
    apply vq_injective
    rw [← mq_mulVec, vq_intVec, Matrix.mulVec_smul, ← hu]
    funext i
    simp only [vq, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring_nf
    norm_cast
  have hmem : (2 : ℤ_[2]) ^ N • κ ∈ LinearMap.ker (lin xd1) := Submodule.smul_mem _ _ hκ
  have h0 : (2 : ℤ_[2]) ^ N • f 0 = 0 := by
    rw [← hmk, ← Submodule.Quotient.mk_smul]
    exact (hk_mk_eq_zero ((2 : ℤ_[2]) ^ N • κ) hmem).2 ⟨intVec u N hN, hint⟩
  have h2 := Fintype.linearIndependent_iff.1 hf (fun _ => (2 : ℤ_[2]) ^ N)
    (by simpa using h0) 0
  exact pow_ne_zero N two_ne_zero h2

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
