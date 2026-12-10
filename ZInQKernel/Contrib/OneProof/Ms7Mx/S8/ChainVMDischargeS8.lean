import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.AsmChain
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseZeroStaged

/-!
# The S8 chain core's stage matrices against the tree's

Manuscript `diophantine_zq.tex`, tex 3895–3968, 4976–4993. Stage matrices built from chain data equal
(up to the ranks) to `scaleCD L_f cd`, with boundaries `L_f • bw`, have the stage blocks `d₀, d₁, d₂`
of those of `cd` and start classes `L_f` times theirs up to the `2`-adic stage ideals. At the tied core
chosen at a chain address, `SPW.exists_chainCoreC3` gives exactly these inputs (`ChainWitnessS8`).

* `stageLift_eq`, `lift_scale` (PROVED): one stage;
* `stageMats_scale_facts` (PROVED): all stages.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.BaseZeroLimit
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView

/-- The blocks of a lifted stage matrix. PROVED (`rfl`). -/
theorem stageLift_eq {s m0 m1 m2 : ℕ} (c : ChainMat (StageRing s) m0 m1 m2) :
    let π' := Function.surjInv (Ideal.Quotient.mk_surjective (I := stageIdeal s))
    (stageLift s c).d0 = c.d0.map π' ∧ (stageLift s c).d1 = c.d1.map π' ∧
      (stageLift s c).d2 = c.d2.map π' ∧ (stageLift s c).zP0 = π' ∘ c.zP0 := ⟨rfl, rfl, rfl, rfl⟩

/-- **One stage**: scaled chain data keeps the lifted blocks `d₀, d₁, d₂` and scales the lifted start
class by `L_f` up to the `2`-adic stage ideal (after the constant coefficient). PROVED. -/
theorem lift_scale {ι : Type} [DecidableEq ι] {s : ℕ} {Cx : Finset ι → GCx (StageRing s)}
    {Ex : ∀ (T : Finset ι) (p : ι), SplitInclusion (Cx T) (Cx (insert p T))} {pidx : ℕ → ι}
    {n m0 m1 m2 : ℕ} (Lf : ℤ) (cd : CMChainData Cx Ex m0 m1 m2 pidx n) (bw μ) :
    let c' := stageLift s ((scaleCD ((Lf : ℤ) : StageRing s) cd).toChainMat
      (fun i => ((Lf : ℤ) : StageRing s) • bw i) (fun _ => 0))
    let c := stageLift s (cd.toChainMat bw μ)
    c'.d0 = c.d0 ∧ c'.d1 = c.d1 ∧ c'.d2 = c.d2 ∧ ∀ a, PowerSeries.constantCoeff (c'.zP0 a) -
      (Lf : ℤ_[2]) * PowerSeries.constantCoeff (c.zP0 a) ∈ twoAdicStage s := by
  have hd := toChainMat_scale_d ((Lf : ℤ) : StageRing s) cd bw (fun _ => 0)
  refine ⟨?_, ?_, ?_, fun a => ?_⟩
  · rw [(stageLift_eq _).1, (stageLift_eq _).1, hd.1]; rfl
  · rw [(stageLift_eq _).2.1, (stageLift_eq _).2.1, hd.2.1]; rfl
  · rw [(stageLift_eq _).2.2.1, (stageLift_eq _).2.2.1, hd.2.2]; rfl
  rw [(stageLift_eq _).2.2.2, (stageLift_eq _).2.2.2, toChainMat_scale_zP0,
    show (cd.toChainMat bw (fun _ => 0)).zP0 = (cd.toChainMat bw μ).zP0 from rfl]
  set π' := Function.surjInv (Ideal.Quotient.mk_surjective (I := stageIdeal s))
  set z := (cd.toChainMat bw μ).zP0 a
  have e : π' ((Lf : ℤ) : StageRing s) - (Lf : LamI) ∈ stageIdeal s :=
    Ideal.Quotient.eq.mp ((Function.surjInv_eq _ _).trans (map_intCast _ _).symm)
  have key : π' (((Lf : ℤ) : StageRing s) * z) - (Lf : LamI) * π' z ∈ stageIdeal s := by
    convert Ideal.add_mem _ (surjInv_mul_mem s Ideal.Quotient.mk_surjective
      ((Lf : ℤ) : StageRing s) z) (Ideal.mul_mem_right (π' z) _ e) using 1
    ring
  simpa [map_sub, map_mul, Function.comp_apply, Pi.smul_apply, smul_eq_mul] using
    constantCoeff_mem_twoAdicStage key

/-- **All stages** (generic in the ranks): chain data `cd'` equal up to the ranks to `scaleCD L_f cd`
and boundaries `L_f • bw` give stage matrices with the blocks `d₀, d₁, d₂` of a rank-cast of
`stageMatsOn G cd bw μ` and start classes `L_f` times its, up to `twoAdicStage`. PROVED. -/
theorem stageMats_scale_facts {ι : Type} [DecidableEq ι] {Cx : ∀ s, Finset ι → GCx (StageRing s)}
    {Ex : ∀ s (T : Finset ι) (p : ι), SplitInclusion (Cx s T) (Cx s (insert p T))}
    {pidx : ℕ → ι} {n m0 m1 m2 m0' m1' m2' : ℕ} (hm : (m0', m1', m2') = (m0, m1, m2))
    {G G' : Set ℕ} (hG : G' = G) (cd : ∀ s, s ∈ G → CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n)
    (cd' : ∀ s, s ∈ G' → CMChainData (Cx s) (Ex s) m0' m1' m2' pidx n) (bw bw' μ) (Lf : ℤ)
    (hcd : ∀ s (h : s ∈ G), HEq (cd' s (hG ▸ h)) (scaleCD ((Lf : ℤ) : StageRing s) (cd s h)))
    (hbw : bw' = fun s i => ((Lf : ℤ) : StageRing s) • bw s i) :
    ∃ c : ℕ → ChainMat LamI m0' m1' m2', HEq c (stageMatsOn G cd bw μ) ∧ ∀ s,
      (stageMatsOn G' cd' bw' (fun _ _ => 0) s).d0 = (c s).d0 ∧
      (stageMatsOn G' cd' bw' (fun _ _ => 0) s).d1 = (c s).d1 ∧
      (stageMatsOn G' cd' bw' (fun _ _ => 0) s).d2 = (c s).d2 ∧
      ∀ a, PowerSeries.constantCoeff ((stageMatsOn G' cd' bw' (fun _ _ => 0) s).zP0 a) -
        (Lf : ℤ_[2]) * PowerSeries.constantCoeff ((c s).zP0 a) ∈ twoAdicStage s := by
  obtain ⟨rfl, rfl, rfl⟩ : m0' = m0 ∧ m1' = m1 ∧ m2' = m2 := by
    simp only [Prod.mk.injEq] at hm; exact hm
  subst hG hbw
  refine ⟨stageMatsOn G' cd bw μ, HEq.rfl, fun s => ?_⟩
  unfold stageMatsOn
  split_ifs with h
  · rw [eq_of_heq (hcd s h)]; exact lift_scale Lf (cd s h) (bw s) (μ s)
  · exact ⟨rfl, rfl, rfl, fun a => by simp [ChainMat.zeroMat]⟩

end ZInQ.Contrib.OneProof.Ms7Mx.S8
