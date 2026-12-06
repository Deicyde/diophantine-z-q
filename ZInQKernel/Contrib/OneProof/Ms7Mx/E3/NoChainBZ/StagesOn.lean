import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.ConeAssembly

/-!
# Rank 10, Phase 2: the `ℤ₂` package from stage packages on a `U`-large set of stages

`coneOfStages` needs a stage package at every `s`; the stage maps exist only at the retained stages
`G ∈ U`. At any other `s` take the package at the next retained stage `g s ≥ s` and reduce it to
`ZMod (2^s)`; on `G` nothing changes, so the `U`-limit is the same.
* `nextStage G s` (`= s` on `G`), `castStage`: reduction of a package from stage `t ≥ s` to `s`;
* **`coneOfStagesOn B G hG Ds`**: the `ℤ₂` package with `X` side `B` and `Y` side the `U`-limit of the
  retained `Y` matrices; `coneOfStagesOn_qd_eq`: on `G` its stage disks are the given ones.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix Filter
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)

section Next

variable (U : Ultrafilter ℕ)

theorem exists_ge_of_mem (hU : (U : Filter ℕ) ≤ Filter.cofinite) {G : Set ℕ} (hG : G ∈ U)
    (s : ℕ) : ∃ t ∈ G, s ≤ t := by
  have hinf : G.Infinite := by
    intro hfin
    have hc : Gᶜ ∈ (U : Filter ℕ) := hU (Filter.mem_cofinite.mpr (by rw [compl_compl]; exact hfin))
    exact (Filter.empty_mem_iff_bot.not.mpr U.neBot.ne) (by simpa using Filter.inter_mem hG hc)
  obtain ⟨t, ht, hst⟩ := hinf.exists_gt s
  exact ⟨t, ht, hst.le⟩

variable (hU : (U : Filter ℕ) ≤ Filter.cofinite)

open Classical in
/-- The next retained stage. -/
def nextStage {G : Set ℕ} (hG : G ∈ U) (s : ℕ) : ℕ :=
  if s ∈ G then s else Classical.choose (exists_ge_of_mem U hU hG s)

theorem nextStage_mem {G : Set ℕ} (hG : G ∈ U) (s : ℕ) : nextStage U hU hG s ∈ G := by
  unfold nextStage
  split_ifs with h
  · exact h
  · exact (Classical.choose_spec (exists_ge_of_mem U hU hG s)).1

theorem le_nextStage {G : Set ℕ} (hG : G ∈ U) (s : ℕ) : s ≤ nextStage U hU hG s := by
  unfold nextStage
  split_ifs with h
  · exact le_rfl
  · exact (Classical.choose_spec (exists_ge_of_mem U hU hG s)).2

theorem nextStage_of_mem {G : Set ℕ} (hG : G ∈ U) {s : ℕ} (h : s ∈ G) :
    nextStage U hU hG s = s := by
  unfold nextStage
  split_ifs
  rfl

end Next

section Cast

/-- Reduction `ZMod (2^t) → ZMod (2^s)` for `s ≤ t`. -/
abbrev castStage {s t : ℕ} (h : s ≤ t) : ZMod (2 ^ t) →+* ZMod (2 ^ s) :=
  ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ s))

theorem castStage_toZModPow {s t : ℕ} (h : s ≤ t) :
    (castStage h).comp (PadicInt.toZModPow t) = PadicInt.toZModPow s :=
  PadicInt.zmod_cast_comp_toZModPow s t h

theorem blockMap_castStage {s t : ℕ} (h : s ≤ t) {m n : Type} (A : Matrix m n ℤ_[2]) :
    (A.map (PadicInt.toZModPow t)).map (castStage h) = A.map (PadicInt.toZModPow s) := by
  rw [Matrix.map_map]
  exact congrArg (fun g : ℤ_[2] →+* ZMod (2 ^ s) => A.map g) (castStage_toZModPow h)

theorem map_castStage_self {m n : Type} {s t : ℕ} (ht : t = s) (h : s ≤ t)
    (A : ∀ s, Matrix m n (ZMod (2 ^ s))) : (A t).map (castStage h) = A s := by
  subst ht
  rw [castStage, ZMod.castHom_self]
  exact Matrix.map_id _

end Cast

section On

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
  {Q Y0 Y1 Y2 Y3 : Type} [Fintype Y0] [Fintype Y1] [Fintype Y2] [Fintype Y3] [Fintype Q]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {yd0 : ∀ s, Matrix Y1 Y0 (ZMod (2 ^ s))} {yd1 : ∀ s, Matrix Y2 Y1 (ZMod (2 ^ s))}
  {yd2 : ∀ s, Matrix Y3 Y2 (ZMod (2 ^ s))}

/-- Transport of a package along equalities of the `Y` differentials. -/
def ConeHEquiv.congrY {R : Type} [CommRing R] {X0 X1 X2 X3 : Type} [Fintype X0] [Fintype X1]
    [Fintype X2] [Fintype X3] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    {xd0 : Matrix X1 X0 R} {xd1 : Matrix X2 X1 R} {xd2 : Matrix X3 X2 R}
    {a0 b0 : Matrix Y1 Y0 R} {a1 b1 : Matrix Y2 Y1 R} {a2 b2 : Matrix Y3 Y2 R}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (D : ConeHEquiv R Q xd0 xd1 xd2 a0 a1 a2) :
    ConeHEquiv R Q xd0 xd1 xd2 b0 b1 b2 := by
  subst h0 h1 h2
  exact D

theorem ConeHEquiv.congrY_qd {R : Type} [CommRing R] {X0 X1 X2 X3 : Type} [Fintype X0]
    [Fintype X1] [Fintype X2] [Fintype X3] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2]
    [DecidableEq X3] {xd0 : Matrix X1 X0 R} {xd1 : Matrix X2 X1 R} {xd2 : Matrix X3 X2 R}
    {a0 b0 : Matrix Y1 Y0 R} {a1 b1 : Matrix Y2 Y1 R} {a2 b2 : Matrix Y3 Y2 R}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (D : ConeHEquiv R Q xd0 xd1 xd2 a0 a1 a2) :
    (ConeHEquiv.congrY h0 h1 h2 D).qd = D.qd := by
  subst h0 h1 h2
  rfl

/-- The stage package at `s`, reduced from the next retained stage. -/
def stageAt (B : BlockComplex ℤ_[2]) {G : Set ℕ} (hG : G ∈ U)
    (Ds : ∀ s ∈ G, ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (yd0 s) (yd1 s) (yd2 s)) (s : ℕ) :
    ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      ((yd0 (nextStage U hU hG s)).map (castStage (le_nextStage U hU hG s)))
      ((yd1 (nextStage U hU hG s)).map (castStage (le_nextStage U hU hG s)))
      ((yd2 (nextStage U hU hG s)).map (castStage (le_nextStage U hU hG s))) :=
  ConeHEquiv.congrX (blockMap_castStage _ B.d0) (blockMap_castStage _ B.d1)
    (blockMap_castStage _ B.d2)
    ((Ds _ (nextStage_mem U hU hG s)).map (castStage (le_nextStage U hU hG s)))

theorem stageAt_qd (B : BlockComplex ℤ_[2]) {G : Set ℕ} (hG : G ∈ U)
    (Ds : ∀ s ∈ G, ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (yd0 s) (yd1 s) (yd2 s)) (s : ℕ) :
    (stageAt U hU B hG Ds s).qd =
      (Ds _ (nextStage_mem U hU hG s)).qd.map (castStage (le_nextStage U hU hG s)) :=
  ConeHEquiv.congrX_qd _ _ _ _

/-- The `U`-limit only sees the retained stages. -/
theorem mlim_nextStage {m n : Type} [Fintype m] [Fintype n] {G : Set ℕ} (hG : G ∈ U)
    (A : ∀ s, Matrix m n (ZMod (2 ^ s))) :
    mlim U hU (fun s => (A (nextStage U hU hG s)).map (castStage (le_nextStage U hU hG s))) =
      mlim U hU A := by
  funext i j
  apply ulimZ_congr U hU
  filter_upwards [hG] with s hs
  exact congrFun (congrFun (map_castStage_self (nextStage_of_mem U hU hG hs) _ A) i) j

/-- **The `ℤ₂` package from stage packages at the retained stages.** -/
def coneOfStagesOn (B : BlockComplex ℤ_[2]) {G : Set ℕ} (hG : G ∈ U)
    (Ds : ∀ s ∈ G, ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (yd0 s) (yd1 s) (yd2 s)) :
    ConeHEquiv ℤ_[2] Q B.d0 B.d1 B.d2 (mlim U hU yd0) (mlim U hU yd1) (mlim U hU yd2) :=
  ConeHEquiv.congrY (mlim_nextStage U hU hG yd0) (mlim_nextStage U hU hG yd1)
    (mlim_nextStage U hU hG yd2) (coneOfStages U hU B (stageAt U hU B hG Ds))

/-- On the retained stages the stage disks are the given ones. -/
theorem coneOfStagesOn_qd (B : BlockComplex ℤ_[2]) {G : Set ℕ} (hG : G ∈ U)
    (Ds : ∀ s ∈ G, ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (yd0 s) (yd1 s) (yd2 s)) :
    (coneOfStagesOn U hU B hG Ds).qd = mlim U hU (fun s => (stageAt U hU B hG Ds s).qd) := by
  rw [coneOfStagesOn, ConeHEquiv.congrY_qd, coneOfStages_qd]

theorem stageAt_qd_of_mem (B : BlockComplex ℤ_[2]) {G : Set ℕ} (hG : G ∈ U)
    (Ds : ∀ s ∈ G, ConeHEquiv (ZMod (2 ^ s)) Q (blockMap (PadicInt.toZModPow s) B).d0
      (blockMap (PadicInt.toZModPow s) B).d1 (blockMap (PadicInt.toZModPow s) B).d2
      (yd0 s) (yd1 s) (yd2 s)) {s : ℕ} (hs : s ∈ G) :
    (stageAt U hU B hG Ds s).qd = (Ds s hs).qd := by
  rw [stageAt_qd]
  have key : ∀ (t : ℕ) (ht : t = s) (htG : t ∈ G) (hle : s ≤ t),
      (Ds t htG).qd.map (castStage hle) = (Ds s hs).qd := by
    intro t ht htG hle
    subst ht
    rw [castStage, ZMod.castHom_self]
    exact Matrix.map_id _
  exact key _ (nextStage_of_mem U hU hG hs) _ _

end On

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
