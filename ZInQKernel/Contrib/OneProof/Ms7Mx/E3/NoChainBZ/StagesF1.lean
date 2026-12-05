import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.NoChainD

/-!
# Rank 10: the cone map `f₁` of the limit package

The `ℤ₂` package built from stage packages has as `f₁` the `U`-limit of the stage `f₁`s, and on the
retained stages these are the given ones (reduced to `ZMod (2^s)`): `coneOfStagesOn_f1`,
`stageAt_f1_of_mem`, `noChainD_f1`. This is the `F` of `ulimVec_eq_of_stages`, so the integral
relation `J = D.f₁ κ + yd₀ b` of `hkappa_of_cone` reads off the stage cone maps.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix Filter
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcBlock Rz)
open ZInQ.Contrib.OneProof.Ms3StageInverse (rzEquivZMod)

theorem ConeHEquiv.congrY_f1 {R : Type} [CommRing R] {Q Y0 Y1 Y2 Y3 X0 X1 X2 X3 : Type}
    [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
    [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
    {xd0 : Matrix X1 X0 R} {xd1 : Matrix X2 X1 R} {xd2 : Matrix X3 X2 R}
    {a0 b0 : Matrix Y1 Y0 R} {a1 b1 : Matrix Y2 Y1 R} {a2 b2 : Matrix Y3 Y2 R}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (D : ConeHEquiv R Q xd0 xd1 xd2 a0 a1 a2) :
    (ConeHEquiv.congrY h0 h1 h2 D).f1 = D.f1 := by
  subst h0 h1 h2
  rfl

section Lim

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
  {Q Y0 Y1 Y2 Y3 : Type} [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3] [Fintype Q]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {yd0 : ∀ s, Matrix Y1 Y0 (ZMod (2 ^ s))} {yd1 : ∀ s, Matrix Y2 Y1 (ZMod (2 ^ s))}
  {yd2 : ∀ s, Matrix Y3 Y2 (ZMod (2 ^ s))}

theorem coneOfStages_f1 (B : BlockComplex ℤ_[2])
    (Ds : ∀ s, ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (yd0 s) (yd1 s) (yd2 s)) :
    (coneOfStages U hU B Ds).f1 = mlim U hU (fun s => (Ds s).f1) := by
  rw [coneOfStages, ConeHEquiv.congrX_f1]
  rfl

theorem stageAt_f1 (B : BlockComplex ℤ_[2]) {G : Set ℕ} (hG : G ∈ U)
    (Ds : ∀ s ∈ G, ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (yd0 s) (yd1 s) (yd2 s)) (s : ℕ) :
    (stageAt U hU B hG Ds s).f1 =
      (Ds _ (nextStage_mem U hU hG s)).f1.map (castStage (le_nextStage U hU hG s)) :=
  ConeHEquiv.congrX_f1 _ _ _ _

theorem stageAt_f1_of_mem (B : BlockComplex ℤ_[2]) {G : Set ℕ} (hG : G ∈ U)
    (Ds : ∀ s ∈ G, ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (yd0 s) (yd1 s) (yd2 s)) {s : ℕ} (hs : s ∈ G) :
    (stageAt U hU B hG Ds s).f1 = (Ds s hs).f1 := by
  rw [stageAt_f1]
  have key : ∀ (t : ℕ) (ht : t = s) (htG : t ∈ G) (hle : s ≤ t),
      (Ds t htG).f1.map (castStage hle) = (Ds s hs).f1 := by
    intro t ht htG hle
    subst ht
    rw [castStage, ZMod.castHom_self]
    exact Matrix.map_id _
  exact key _ (nextStage_of_mem U hU hG hs) _ _

theorem coneOfStagesOn_f1 (B : BlockComplex ℤ_[2]) {G : Set ℕ} (hG : G ∈ U)
    (Ds : ∀ s ∈ G, ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (yd0 s) (yd1 s) (yd2 s)) :
    (coneOfStagesOn U hU B hG Ds).f1 = mlim U hU (fun s => (stageAt U hU B hG Ds s).f1) := by
  rw [coneOfStagesOn, ConeHEquiv.congrY_f1, coneOfStages_f1]

end Lim

theorem toZModStage_f1 {Q Y0 Y1 Y2 Y3 : Type} [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3]
    [Fintype Q] [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3]
    [DecidableEq Q] (s : ℕ) (B : BlockComplex ℤ_[2])
    {yd0 : Matrix Y1 Y0 (Rz s)} {yd1 : Matrix Y2 Y1 (Rz s)} {yd2 : Matrix Y3 Y2 (Rz s)}
    (P : ConeHEquiv (Rz s) Q (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d1 (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d2
      yd0 yd1 yd2) :
    (toZModStage s B P).f1 = P.f1.map (rzEquivZMod s).toRingHom :=
  ConeHEquiv.congrX_f1 _ _ _ _

section D

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) {m0 m1 m2 : ℕ}
  (B : BlockComplex ℤ_[2]) (c : ℕ → ZInQ.Manuscript.RC.Wiring.ChainMat
    ZInQ.Manuscript.RC.Wiring.LamI m0 m1 m2) {Gs : Set ℕ} (hG : Gs ∈ U)
  {Xs : ∀ s, ZInQ.Contrib.CloudB3RC53.PairedFunctional.GCx (ZInQ.Manuscript.RC.Wiring.StageRing s)}
  (st : ∀ s, s ∈ Gs → ZInQ.Manuscript.RC.Wiring.CMState m0 m1 m2 (Xs s) 0)
  (hc : ∀ s (h : s ∈ Gs), c s = ZInQ.Manuscript.RC.Wiring.stageLift s
    (ZInQ.Contrib.OneProof.Ms7E9.st0Mat (st s h)))

theorem stageZ_f1 {Q : Type} [Fintype Q] [DecidableEq Q]
    (P : ∀ s (h : s ∈ Gs), ConeHEquiv (Rz s) Q (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d1 (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d2
      (fibBlock (st s h)).d0 (fibBlock (st s h)).d1 (fibBlock (st s h)).d2)
    (s : ℕ) (h : s ∈ Gs) :
    (stageZ B c st hc P s h).f1 = (P s h).f1.map (rzEquivZMod s).toRingHom :=
  (ConeHEquiv.congrY_f1 _ _ _ _).trans (toZModStage_f1 s B (P s h))

/-- **The cone map of the no-chain package**: on the retained stages, the stage cone maps. -/
theorem noChainD_f1 {Q : Type} [Fintype Q] [DecidableEq Q]
    (P : ∀ s (h : s ∈ Gs), ConeHEquiv (Rz s) Q (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d1 (bcBlock (algebraMap ℤ_[2] (Rz s)) B).d2
      (fibBlock (st s h)).d0 (fibBlock (st s h)).d1 (fibBlock (st s h)).d2) :
    (noChainD U hU B c hG st hc P).f1 =
        mlim U hU (fun s => (stageAt U hU B hG (stageZ B c st hc P) s).f1) ∧
      ∀ s (h : s ∈ Gs), (stageAt U hU B hG (stageZ B c st hc P) s).f1 =
        (P s h).f1.map (rzEquivZMod s).toRingHom :=
  ⟨coneOfStagesOn_f1 U hU B hG _, fun s h =>
    (stageAt_f1_of_mem U hU B hG _ h).trans (stageZ_f1 B c st hc P s h)⟩

end D

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
