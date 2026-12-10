import ZInQKernel.Contrib.OneProof.R10Stages.Tie
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.NoChainFibre

/-!
# Rank 10: the central side of the pin's models and of the lifted pin states agree in the limit

The post-S8 no-chain core's stage matrices are the pin's models `pinModelOf I P.pin z`; the
no-chain cone package `noChainD` is built on the lifted pin states `pinLift P z hzc`. Their
differentials have the same stage reductions at the retained stages (`pinLift_d0` on the stage
record side; `pinLift_d1`, `pinLift_d2` here), hence the same `U`-limits of the reductions of the
constant coefficients (`mlim_pin_d0/d1/d2`), which are the `Y` side of `central_of_kummerPerfect`.

* `toZModPow_cc_of_stageMk` (PROVED); `pinLift_d1`, `pinLift_d2` (PROVED);
* `mlim_pin_d0`, `mlim_pin_d1`, `mlim_pin_d2` (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 fib0_stageMk)
open ZInQ.Contrib.OneProof.Ms7E9 (cx0 st0Mat)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (StartPin0F pinModelOf)
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (liftS liftMat)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs noChainPresOf)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (mlim mlim_congr znEquiv znEquiv_mk)
open ZInQ.Contrib.OneProof.R10Stages (pinState pinLift)

/-- Equal stage reductions have equal reductions mod `2^s` of their constant coefficients.
Kind: PROVED. -/
theorem toZModPow_cc_of_stageMk {s : ℕ} {a b : LamI} (h : stageMk s a = stageMk s b) :
    PadicInt.toZModPow s (PowerSeries.constantCoeff a) =
      PadicInt.toZModPow s (PowerSeries.constantCoeff b) := by
  have h' := congrArg (fib0 s) h
  rw [fib0_stageMk, fib0_stageMk] at h'
  have h'' := congrArg (znEquiv s) h'
  exact (znEquiv_mk s _).symm.trans (h''.trans (znEquiv_mk s _))

open scoped Classical
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {I : NoChainInputs (D := D) (x := x) G} (P : StartPin0F I)
  (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1))
  (hzc : ∀ s, ((cx0 (noChainPresOf I) s).d 1 2 rfl) (z s) = 0)

/-- (differential `d¹`). Kind: PROVED. -/
theorem pinLift_d1 : ∀ᶠ s in (famU : Filter ℕ), ∀ a b,
    stageMk s ((pinModelOf I P.pin z s).d1 a b) = stageMk s ((pinLift P z hzc s).d1 a b) :=
  P.pin.hG.mono fun s hs a b => by
    have hT : (pinModelOf I P.pin z s).d1 a b = liftS s ((P.pin.RX s hs).d1 a b) := by
      simp [pinModelOf, hs, liftMat]
    have hS : pinLift P z hzc s = stageLift s (st0Mat (pinState P z hzc s hs)) := dite_eq_left hs
    rw [hT, hS, show stageMk s (liftS s ((P.pin.RX s hs).d1 a b)) =
      (P.pin.RX s hs).d1 a b from Ideal.Quotient.mk_out _]
    exact (congrFun (congrFun (congrArg ChainMat.d1
      (ChainMat.liftAlong_map (stageMk s) (Ideal.Quotient.mk_surjective (I := stageIdeal s))
        (st0Mat (pinState P z hzc s hs)))) a) b).symm

/-- (differential `d²`). Kind: PROVED. -/
theorem pinLift_d2 : ∀ᶠ s in (famU : Filter ℕ), ∀ a b,
    stageMk s ((pinModelOf I P.pin z s).d2 a b) = stageMk s ((pinLift P z hzc s).d2 a b) :=
  P.pin.hG.mono fun s hs a b => by
    have hT : (pinModelOf I P.pin z s).d2 a b = liftS s ((P.pin.RX s hs).d2 a b) := by
      simp [pinModelOf, hs, liftMat]
    have hS : pinLift P z hzc s = stageLift s (st0Mat (pinState P z hzc s hs)) := dite_eq_left hs
    rw [hT, hS, show stageMk s (liftS s ((P.pin.RX s hs).d2 a b)) =
      (P.pin.RX s hs).d2 a b from Ideal.Quotient.mk_out _]
    exact (congrFun (congrFun (congrArg ChainMat.d2
      (ChainMat.liftAlong_map (stageMk s) (Ideal.Quotient.mk_surjective (I := stageIdeal s))
        (st0Mat (pinState P z hzc s hs)))) a) b).symm

/-- The `U`-limits of the reductions of `d⁰` agree. Kind: PROVED. -/
theorem mlim_pin_d0 :
    mlim famU famU_le (fun s => ((pinModelOf I P.pin z s).d0.map PowerSeries.constantCoeff).map
      (PadicInt.toZModPow s)) =
    mlim famU famU_le (fun s => ((pinLift P z hzc s).d0.map PowerSeries.constantCoeff).map
      (PadicInt.toZModPow s)) :=
  mlim_congr famU famU_le ((ZInQ.Contrib.OneProof.R10Stages.pinLift_d0 P z hzc).mono
    fun s hs => by
      funext a b
      exact toZModPow_cc_of_stageMk (hs a b))

/-- The `U`-limits of the reductions of `d¹` agree. Kind: PROVED. -/
theorem mlim_pin_d1 :
    mlim famU famU_le (fun s => ((pinModelOf I P.pin z s).d1.map PowerSeries.constantCoeff).map
      (PadicInt.toZModPow s)) =
    mlim famU famU_le (fun s => ((pinLift P z hzc s).d1.map PowerSeries.constantCoeff).map
      (PadicInt.toZModPow s)) :=
  mlim_congr famU famU_le ((pinLift_d1 P z hzc).mono fun s hs => by
    funext a b
    exact toZModPow_cc_of_stageMk (hs a b))

/-- The `U`-limits of the reductions of `d²` agree. Kind: PROVED. -/
theorem mlim_pin_d2 :
    mlim famU famU_le (fun s => ((pinModelOf I P.pin z s).d2.map PowerSeries.constantCoeff).map
      (PadicInt.toZModPow s)) =
    mlim famU famU_le (fun s => ((pinLift P z hzc s).d2.map PowerSeries.constantCoeff).map
      (PadicInt.toZModPow s)) :=
  mlim_congr famU famU_le ((pinLift_d2 P z hzc).mono fun s hs => by
    funext a b
    exact toZModPow_cc_of_stageMk (hs a b))

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
