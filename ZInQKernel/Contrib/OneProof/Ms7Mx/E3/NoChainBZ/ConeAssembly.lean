import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeFromHE

/-!
# Rank 10, Phase 2: assembling the no-chain `ℤ₂` cone package from stage packages

* `blockMap f B`: entrywise base change of a `ClearingComplex.BlockComplex` along a ring hom (the
  stage Kummer models `blockMap (toZModPow s) (kummerModel hP)`).
* `ConeHEquiv.congrX`: transport of a package along equalities of the `X` differentials
  (`congrX_qd`, `congrX_f1`: the disk and `f₁` are unchanged).
* **`coneOfStages B Ds`**: from stage packages over `ZMod (2^s)` whose `X` side is the reduction of a
  fixed `ℤ₂` block complex `B`, the `ℤ₂` package with `X` side `B` itself and `Y` side the `U`-limit
  (`ConeHEquiv.ulim` + `mlim_map_toZModPow`). This is the exact shape `central_of_kummerPerfect`
  consumes with `B = kummerModel hP`.
* `det_mlim`, **`hq_of_det`**: the disk condition `ker (lin qd) = ⊥` from `det qd ≠ 0` (ℤ₂ is a
  domain), and the determinant of a limit matrix is the limit of the stage determinants.

Uses the central-fibre `ConeFromHE`, `ConeHEquiv`, `ConeData`, `ULim`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)

/-- **Entrywise base change of a block complex** along a ring hom. -/
def blockMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (B : BlockComplex R) :
    BlockComplex S where
  m0 := B.m0
  m1 := B.m1
  m2 := B.m2
  d0 := B.d0.map f
  d1 := B.d1.map f
  d2 := B.d2.map f
  d1_d0 := by rw [← Matrix.map_mul, B.d1_d0, Matrix.map_zero _ (map_zero f)]
  d2_d1 := by rw [← Matrix.map_mul, B.d2_d1, Matrix.map_zero _ (map_zero f)]

section Congr

variable {R : Type} [CommRing R] {Q X0 X1 X2 X3 Y0 Y1 Y2 Y3 : Type}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {xd0 xd0' : Matrix X1 X0 R} {xd1 xd1' : Matrix X2 X1 R} {xd2 xd2' : Matrix X3 X2 R}
  {yd0 : Matrix Y1 Y0 R} {yd1 : Matrix Y2 Y1 R} {yd2 : Matrix Y3 Y2 R}

/-- Transport of a package along equalities of the `X` differentials. -/
def ConeHEquiv.congrX (h0 : xd0 = xd0') (h1 : xd1 = xd1') (h2 : xd2 = xd2')
    (D : ConeHEquiv R Q xd0 xd1 xd2 yd0 yd1 yd2) : ConeHEquiv R Q xd0' xd1' xd2' yd0 yd1 yd2 := by
  subst h0 h1 h2
  exact D

theorem ConeHEquiv.congrX_qd (h0 : xd0 = xd0') (h1 : xd1 = xd1') (h2 : xd2 = xd2')
    (D : ConeHEquiv R Q xd0 xd1 xd2 yd0 yd1 yd2) : (ConeHEquiv.congrX h0 h1 h2 D).qd = D.qd := by
  subst h0 h1 h2
  rfl

theorem ConeHEquiv.congrX_f1 (h0 : xd0 = xd0') (h1 : xd1 = xd1') (h2 : xd2 = xd2')
    (D : ConeHEquiv R Q xd0 xd1 xd2 yd0 yd1 yd2) : (ConeHEquiv.congrX h0 h1 h2 D).f1 = D.f1 := by
  subst h0 h1 h2
  rfl

end Congr

section Limit

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
  {Q Y0 Y1 Y2 Y3 : Type} [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3] [Fintype Q]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {yd0 : ∀ s, Matrix Y1 Y0 (ZMod (2 ^ s))} {yd1 : ∀ s, Matrix Y2 Y1 (ZMod (2 ^ s))}
  {yd2 : ∀ s, Matrix Y3 Y2 (ZMod (2 ^ s))}

/-- **The no-chain `ℤ₂` package from stage packages over the reductions of a fixed block complex.** -/
def coneOfStages (B : BlockComplex ℤ_[2])
    (Ds : ∀ s, ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (yd0 s) (yd1 s) (yd2 s)) :
    ConeHEquiv ℤ_[2] Q B.d0 B.d1 B.d2 (mlim U hU yd0) (mlim U hU yd1) (mlim U hU yd2) :=
  ConeHEquiv.congrX (mlim_map_toZModPow U hU B.d0) (mlim_map_toZModPow U hU B.d1)
    (mlim_map_toZModPow U hU B.d2) (ConeHEquiv.ulim U hU Ds)

theorem coneOfStages_qd (B : BlockComplex ℤ_[2])
    (Ds : ∀ s, ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (yd0 s) (yd1 s) (yd2 s)) :
    (coneOfStages U hU B Ds).qd = mlim U hU (fun s => (Ds s).qd) := by
  rw [coneOfStages, ConeHEquiv.congrX_qd]
  rfl

/-- The determinant of a limit matrix is the limit of the stage determinants. -/
theorem det_mlim (A : ∀ s, Matrix Q Q (ZMod (2 ^ s))) :
    (mlim U hU A).det = ulimZ U hU (fun s => (A s).det) := by
  rw [mlim_eq_stk_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  congr 1
  funext s
  have h := RingHom.map_det (Pi.evalRingHom (fun s => ZMod (2 ^ s)) s) (stk A)
  rw [Pi.evalRingHom_apply] at h
  rw [h]
  rfl

omit [DecidableEq Q] in
/-- **The disk condition from a nonzero determinant** (ℤ₂ is a domain). -/
theorem hq_of_det [DecidableEq Q] (M : Matrix Q Q ℤ_[2]) (h : M.det ≠ 0) :
    LinearMap.ker (lin M) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro v hv
  by_contra hne
  apply h
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨v, hne, by rw [lin, Matrix.toLin'_apply] at hv; exact hv⟩

end Limit

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
