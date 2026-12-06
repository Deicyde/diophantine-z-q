import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.StagesOn
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.StageZMod
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.NoChainFibre
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.DiskLimit
import ZInQKernel.Contrib.OneProof.Ms3StageMaps.KummerModel

/-!
# Rank 10, Phase 2: the no-chain `ℤ₂` cone package `D` and its disk condition

From a stage cone package at each retained stage `s` (over `ℤ₂/2^s`, `X` side the reduced Kummer
model, `Y` side the `t = 0` block model of the retained model `st s`, disk the two-place block of the
moving pair), the `ℤ₂` package whose `Y` side is the `U`-limit of the reductions of the constant
coefficients of the stage matrices `c s` (the shape `central_of_kummerPerfect` consumes), and its
disk condition from integer stage determinants with bounded `2`-adic valuation:
* `rzEquivZMod_eq_znEquiv`, `fibBlock_d0_zmod` (and `d1`, `d2`);
* **`noChainD`**, **`noChainD_hq`**.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix Filter
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcBlock Rz CMState.fibre0)
open ZInQ.Contrib.OneProof.Ms3StageInverse (rzEquivZMod)
open ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53.PairedFunctional

theorem rzEquivZMod_eq_znEquiv (s : ℕ) (x : Rz s) : rzEquivZMod s x = znEquiv s x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change rzEquivZMod s (Ideal.Quotient.mk _ a) =
    znEquiv s (Ideal.Quotient.mk (Ideal.span {(2 : ℤ_[2]) ^ s}) a)
  rw [znEquiv_mk]
  rfl

section Fib

variable {s m0 m1 m2 : ℕ} {X : GCx (StageRing s)} (st : CMState m0 m1 m2 X 0)
  (c : ChainMat LamI m0 m1 m2)
  (hc : c = stageLift s (ZInQ.Contrib.OneProof.Ms7E9.st0Mat st))

include hc in
theorem fibBlock_d0_zmod : (fibBlock st).d0.map (rzEquivZMod s).toRingHom =
    (c.d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s) := by
  rw [← fibre0_d0_zmod st c hc]
  funext a b
  exact rzEquivZMod_eq_znEquiv s _

include hc in
theorem fibBlock_d1_zmod : (fibBlock st).d1.map (rzEquivZMod s).toRingHom =
    (c.d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s) := by
  rw [← fibre0_d1_zmod st c hc]
  funext a b
  exact rzEquivZMod_eq_znEquiv s _

include hc in
theorem fibBlock_d2_zmod : (fibBlock st).d2.map (rzEquivZMod s).toRingHom =
    (c.d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s) := by
  rw [← fibre0_d2_zmod st c hc]
  funext a b
  exact rzEquivZMod_eq_znEquiv s _

end Fib

section D

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) {m0 m1 m2 : ℕ}
  (B : BlockComplex ℤ_[2]) (c : ℕ → ChainMat LamI m0 m1 m2) {Gs : Set ℕ} (hG : Gs ∈ U)
  {Xs : ∀ s, GCx (StageRing s)} (st : ∀ s, s ∈ Gs → CMState m0 m1 m2 (Xs s) 0)
  (hc : ∀ s (h : s ∈ Gs), c s = stageLift s (ZInQ.Contrib.OneProof.Ms7E9.st0Mat (st s h)))

/-- The stage packages over `ZMod (2^s)` on the stage matrices of `c`. -/
def stageZ {Q : Type} [Fintype Q] [DecidableEq Q]
    (P : ∀ s (h : s ∈ Gs), ConeHEquiv (Rz s) Q (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d1 (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d2
      (fibBlock (st s h)).d0 (fibBlock (st s h)).d1 (fibBlock (st s h)).d2)
    (s : ℕ) (h : s ∈ Gs) :
    ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (((c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))
      (((c s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))
      (((c s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)) :=
  ConeHEquiv.congrY (fibBlock_d0_zmod (st s h) (c s) (hc s h))
    (fibBlock_d1_zmod (st s h) (c s) (hc s h)) (fibBlock_d2_zmod (st s h) (c s) (hc s h))
    (toZModStage s B (P s h))

theorem stageZ_qd {Q : Type} [Fintype Q] [DecidableEq Q]
    (P : ∀ s (h : s ∈ Gs), ConeHEquiv (Rz s) Q (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d1 (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d2
      (fibBlock (st s h)).d0 (fibBlock (st s h)).d1 (fibBlock (st s h)).d2)
    (s : ℕ) (h : s ∈ Gs) :
    (stageZ B c st hc P s h).qd = (P s h).qd.map (rzEquivZMod s).toRingHom :=
  (ConeHEquiv.congrY_qd _ _ _ _).trans (toZModStage_qd s B (P s h))

/-- **The no-chain `ℤ₂` cone package** (the `D` of `central_of_kummerPerfect`). -/
def noChainD {Q : Type} [Fintype Q] [DecidableEq Q]
    (P : ∀ s (h : s ∈ Gs), ConeHEquiv (Rz s) Q (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d1 (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d2
      (fibBlock (st s h)).d0 (fibBlock (st s h)).d1 (fibBlock (st s h)).d2) :
    ConeHEquiv ℤ_[2] Q B.d0 B.d1 B.d2
      (mlim U hU (fun s => ((c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((c s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((c s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))) :=
  coneOfStagesOn U hU B hG (stageZ B c st hc P)

/-- **Its disk condition**: stage disks whose determinants are integers not divisible by a fixed
`2^b` along `U`. -/
theorem noChainD_hq {Q : Type} [Fintype Q] [DecidableEq Q]
    (P : ∀ s (h : s ∈ Gs), ConeHEquiv (Rz s) Q (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d1 (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d2
      (fibBlock (st s h)).d0 (fibBlock (st s h)).d1 (fibBlock (st s h)).d2)
    (d : ℕ → ℤ) (b : ℕ) (hdet : ∀ s (h : s ∈ Gs), (P s h).qd.det = (d s : Rz s))
    (hd : ∀ᶠ s in U, ¬ (2 : ℤ) ^ b ∣ d s) :
    LinearMap.ker (lin (noChainD U hU B c hG st hc P).qd) = ⊥ := by
  rw [noChainD, coneOfStagesOn_qd]
  apply hq_of_stage_dets U hU _ d b _ hd
  filter_upwards [hG] with s hs
  rw [stageAt_qd_of_mem U hU B hG _ hs, stageZ_qd, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    hdet s hs, map_intCast]

end D

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
