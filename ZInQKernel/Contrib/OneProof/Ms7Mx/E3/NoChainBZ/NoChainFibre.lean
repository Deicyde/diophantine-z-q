import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.ConeAssembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ULimZn
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Stagewise
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Model

/-!
# Rank 10, Phase 2: the `t = 0` fibre of a retained no-chain model (the `Y` side)

For any Selmer data `D` over the stage ring `StageRing s` and any retained model
`st : CMState m0 m1 m2 (selCx D) 0` (the no-chain slot: `D` = the data of `cx0 pres s`,
`st = M.st s h` of `NoChainGenuine`), main's generic `CMState.fibre0` gives the `t = 0` fibre.
* `fibData D` (over `Rz s = ℤ₂/2^s`), `fibBlock st` (the `t = 0` block model, a `BlockComplex`);
* **`fibSelRetract st : GRetract (selCx (fibData D)) (fibBlock st).toGCx`** — the no-chain analogue of
  main's chain-typed `Ms2CentralFibre.stageFibreSelRetract` (same proof: `GRetract.ofEquiv` along
  `selBcEquiv`); its `p` is a quasi-isomorphism (`GRetract.quasiIso_p`) — the last factor `b` of the
  per-stage factorisation fed to `coneHEquiv_of_switch_twoSing`;
* **`fibre0_dk_eq`** (`k = 0, 1, 2`): with `hc : c = stageLift s (st0Mat st)` (the field `hc` of
  `NoChainGenuine`), the `t = 0` model matrices are the reductions mod `2^s` of the constant
  coefficients of the core's stage matrices; **`fibre0_dk_zmod`**: through `znEquiv` they are
  exactly the `Y`-side stage matrices `((c.dk).map constantCoeff).map (toZModPow s)` of
  `central_of_kummerPerfect`.

Uses the central-fibre `ULimZn.znEquiv` (via `ConeAssembly`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages (CMState.fibre0 fib0 Rz selBcEquiv selBcEquiv_comm
  SelData.bc CMState.fibre0_d0 CMState.fibre0_d1 CMState.fibre0_d2 fib0_stageMk)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (znEquiv znEquiv_mk)

variable {s m0 m1 m2 : ℕ}

/-- The `t = 0` fibre of stage Selmer data, over `Rz s`. -/
abbrev fibData (D : SelData (StageRing s)) : SelData (Rz s) :=
  letI := (fib0 s).toAlgebra
  SelData.bc (Rz s) D

/-- **The `t = 0` block model of a retained model.** -/
abbrev fibBlock {X : GCx (StageRing s)} (st : CMState m0 m1 m2 X 0) : BlockComplex (Rz s) :=
  shapeBlock m0 m1 m2 0 (CMState.fibre0 st).d0 (CMState.fibre0 st).d1 (CMState.fibre0 st).d2
    (CMState.fibre0 st).h10 (CMState.fibre0 st).h21

/-- **The `t = 0` fibre of the stage Selmer complex retracts onto the `t = 0` block model.** -/
def fibSelRetract {D : SelData (StageRing s)} (st : CMState m0 m1 m2 (selCx D) 0) :
    GRetract (selCx (fibData D)) (fibBlock st).toGCx :=
  letI := (fib0 s).toAlgebra
  GRetract.ofEquiv (CMState.fibre0 st).R
    (fun n => selBcEquiv (Rz s) D n)
    (fun a b h y => (selBcEquiv_comm (Rz s) D a b h y).symm)

section Matrices

variable {X : GCx (StageRing s)} (st : CMState m0 m1 m2 X 0) (c : ChainMat LamI m0 m1 m2)
  (hc : c = stageLift s (ZInQ.Contrib.OneProof.Ms7E9.st0Mat st))

include hc in
theorem stageMk_c_d0 (a b) : stageMk s (c.d0 a b) = st.d0 a b := by
  have h := congrArg ChainMat.d0
    (ChainMat.liftAlong_map (Ideal.Quotient.mk (stageIdeal s)) Ideal.Quotient.mk_surjective
      (ZInQ.Contrib.OneProof.Ms7E9.st0Mat st))
  rw [hc]
  exact congrFun (congrFun h a) b

include hc in
theorem stageMk_c_d1 (a b) : stageMk s (c.d1 a b) = st.d1 a b := by
  have h := congrArg ChainMat.d1
    (ChainMat.liftAlong_map (Ideal.Quotient.mk (stageIdeal s)) Ideal.Quotient.mk_surjective
      (ZInQ.Contrib.OneProof.Ms7E9.st0Mat st))
  rw [hc]
  exact congrFun (congrFun h a) b

include hc in
theorem stageMk_c_d2 (a b) : stageMk s (c.d2 a b) = st.d2 a b := by
  have h := congrArg ChainMat.d2
    (ChainMat.liftAlong_map (Ideal.Quotient.mk (stageIdeal s)) Ideal.Quotient.mk_surjective
      (ZInQ.Contrib.OneProof.Ms7E9.st0Mat st))
  rw [hc]
  exact congrFun (congrFun h a) b

include hc in
/-- `t = 0` model `d⁰` = reduction of the constant coefficients of the core's `d⁰`. -/
theorem fibre0_d0_eq (a b) : (CMState.fibre0 st).d0 a b =
    Ideal.Quotient.mk (ZInQ.Manuscript.RC.BaseZeroLimit.twoAdicStage s)
      (PowerSeries.constantCoeff (c.d0 a b)) := by
  rw [CMState.fibre0_d0, Matrix.map_apply, ← stageMk_c_d0 st c hc, fib0_stageMk]

include hc in
theorem fibre0_d1_eq (a b) : (CMState.fibre0 st).d1 a b =
    Ideal.Quotient.mk (ZInQ.Manuscript.RC.BaseZeroLimit.twoAdicStage s)
      (PowerSeries.constantCoeff (c.d1 a b)) := by
  rw [CMState.fibre0_d1, Matrix.map_apply, ← stageMk_c_d1 st c hc, fib0_stageMk]

include hc in
theorem fibre0_d2_eq (a b) : (CMState.fibre0 st).d2 a b =
    Ideal.Quotient.mk (ZInQ.Manuscript.RC.BaseZeroLimit.twoAdicStage s)
      (PowerSeries.constantCoeff (c.d2 a b)) := by
  rw [CMState.fibre0_d2, Matrix.map_apply, ← stageMk_c_d2 st c hc, fib0_stageMk]

include hc in
/-- **Through `znEquiv`, the `t = 0` model `d⁰` is the `Y`-side stage matrix of `central`.** -/
theorem fibre0_d0_zmod : (CMState.fibre0 st).d0.map (znEquiv s) =
    (c.d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s) := by
  funext a b
  exact (congrArg (znEquiv s) (fibre0_d0_eq st c hc a b)).trans (znEquiv_mk s _)

include hc in
theorem fibre0_d1_zmod : (CMState.fibre0 st).d1.map (znEquiv s) =
    (c.d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s) := by
  funext a b
  exact (congrArg (znEquiv s) (fibre0_d1_eq st c hc a b)).trans (znEquiv_mk s _)

include hc in
theorem fibre0_d2_zmod : (CMState.fibre0 st).d2.map (znEquiv s) =
    (c.d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s) := by
  funext a b
  exact (congrArg (znEquiv s) (fibre0_d2_eq st c hc a b)).trans (znEquiv_mk s _)

end Matrices

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
