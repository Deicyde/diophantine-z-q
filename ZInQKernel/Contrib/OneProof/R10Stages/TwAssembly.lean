import ZInQKernel.Contrib.OneProof.R10Stages.TwStages

/-!
# The no-chain stages at a general address: assembly

Manuscript `diophantine_zq.tex`, tex 3895–3921 (`z_i(0) − L m_i j_i(b_h) = d v_i`,
`m_i = a_{r_i} − 2 χ_h(r_i)`), 4150, 4391–4451, at an address with no unused prime and any
`h = c`.

* **`NoChainStageDataχ`** (data): `U`-many positive retained stages with retained models of `C_∅`
  lifted by `cm`; at each retained stage `t + 1` the Heegner inputs, the anchor of ONE datum `H` with
  its norm relations, a moving prime `r` with `d = c r`, `(c, r)` admissible and split, a fixed
  square root `w` of `h` in `H_c`, `P^χ = basePointχ` of every anchor, the class
  `L • zActOf`, and a twisted Kummer cycle of `P^χ` with lifted coordinates;
* **`noChainStagesχ`** (definition): `PackageStages45 cm U P^χ`; `noChainStagesχ_L`,
  `noChainStagesχ_jay`, `noChainStagesχ_stage_a` (the twisted stage's coefficient),
  **`noChainStagesχ_limit`** (PROVED): the limit identity.

No orientation input. Kinds: definitions, data and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages

open TensorProduct Matrix Filter
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage RetainedStage45)
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0 NoChainE2Inputs st0Mat)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zActOf)
open ZInQ.Contrib.OneProof.Ms7Mx.GE (basePointχ twistedStageAt)
open ZInQ.Manuscript.RC.PrintsArith (HeegnerPointData)
open scoped Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  [((Ecurve ℓ).baseChange C.K).IsElliptic] {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {N : NoChainPres C D F x G.toFamily} {m0 m1 m2 : ℕ}

/-- **The data of the no-chain stages at a general address** (tex 3895–3921, 4150, 4391–4451).
Kind: definition (data). -/
structure NoChainStageDataχ (N : NoChainPres C D F x G.toFamily) (U : Ultrafilter ℕ)
    (cm : ℕ → ChainMat LamI m0 m1 m2) (H : HeegnerPointData (Ecurve ℓ)) (c : ℕ) [NeZero c]
    (w : ringField C.K c) (Pt : ((Ecurve ℓ).baseChange (ringField C.K c)).toAffine.Point)
    (L : ℤ) : Type 1 where
  /-- the retained stages -/
  Gs : Set ℕ
  /-- they are `U`-many -/
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ Gs
  /-- they are positive -/
  hpos : ∀ s ∈ Gs, 0 < s
  /-- the retained models of `C_∅` -/
  st : ∀ s, s ∈ Gs → CMState m0 m1 m2 (cx0 N s) 0
  /-- the stage matrices lift them -/
  hc : ∀ s (h : s ∈ Gs), cm s = stageLift s (st0Mat (st s h))
  /-- the Heegner inputs of the stages -/
  I : ∀ t, t + 1 ∈ Gs → NoChainE2Inputs N t
  /-- the anchor of the datum `H` -/
  hAnc : ∀ t (h : t + 1 ∈ Gs), FullAnchor (Ecurve ℓ) C.K (I t h).cp (I t h).emb (I t h).κ H
  /-- the norm relations (4.1) of `H` -/
  hN : H.NormRelations
  /-- `w` is a square root of `h` in `H_c` -/
  hw : w ^ 2 = algebraMap C.K _ ((F.h x : ℤ) : C.K)
  /-- it is nonzero -/
  hw0 : w ≠ 0
  /-- `c` is prime to `N D_K` -/
  hcop : c.Coprime (H.N * H.DK.natAbs)
  /-- the moving prime of the stage -/
  r : ∀ t, t + 1 ∈ Gs → ℕ
  /-- it is nonzero -/
  hr : ∀ t h, NeZero (r t h)
  /-- the conductor of the stage is `c r` -/
  hd : ∀ t h, (I t h).d = c * r t h
  /-- `(c, r)` is admissible for `H` -/
  hadm : ∀ t h, H.Admissible c (r t h)
  /-- `r` splits in `K` -/
  hspl : ∀ t h, jacobiSym H.DK (r t h) = 1
  /-- the twisted base point of every anchor is `Pt` -/
  hPt : ∀ t h, basePointχ (hAnc t h) hcop hw hw0 = Pt
  /-- the class of the retained model is `L • zActOf` of the anchored datum -/
  hz : ∀ t (h : t + 1 ∈ Gs), (st (t + 1) h).z = L • zActOf (I t h) (hAnc t h)
  /-- the twisted Kummer cycle of `Pt` -/
  J : ∀ t (h : t + 1 ∈ Gs), haveI := hr t h
    NcJCycleχ (I t h) (ncKumδ (I t h) (hAnc t h) (hadm t h) (hspl t h) hw hw0 (hd t h)) Pt
  /-- its lifted model coordinates -/
  jay : ∀ t, t + 1 ∈ Gs → Fin (Fintype.card (cD1 m0 m1 0)) → ℤ_[2]
  /-- they are the model coordinates of the Kummer cycle -/
  hjay : ∀ t (h : t + 1 ∈ Gs) k, (MsHeegnerStages.CMState.fibre0 (st (t + 1) h)).R.p.f 1 1 rfl
    ((letI := (fib0 (t + 1)).toAlgebra
      (selBcEquiv (Rz (t + 1)) (ncSelData N (t + 1)) 1).symm)
      (((J t h).jG, (J t h).jU, (J t h).jL) : selT (ncFibreData N (t + 1)) 1))
      ((Fintype.equivFin (cD1 m0 m1 0)).symm k) =
    Ideal.Quotient.mk (twoAdicStage (t + 1)) (jay t h k)

variable {U : Ultrafilter ℕ} {cm : ℕ → ChainMat LamI m0 m1 m2} {H : HeegnerPointData (Ecurve ℓ)}
  {c : ℕ} [NeZero c] {w : ringField C.K c}
  {Pt : ((Ecurve ℓ).baseChange (ringField C.K c)).toAffine.Point} {L : ℤ}
  (B : NoChainStageDataχ N U cm H c w Pt L)

/-- **The retained stages of the twisted no-chain stage data** (definition). -/
def NoChainStageDataχ.retained :
    ∀ s, s ∈ B.Gs → RetainedStage45 Pt L s (Fintype.card (cD1 m0 m1 0)) m0
  | 0, h => (lt_irrefl 0 (B.hpos 0 h)).elim
  | t + 1, h =>
    haveI := B.hr t h
    ncRetainedχ (B.I t h) (B.hAnc t h) B.hN (B.hadm t h) (B.hspl t h) B.hw B.hw0 (B.hd t h)
      B.hcop (B.hPt t h) L cm (B.st (t + 1) h) (B.hc (t + 1) h) (B.hz t h) (B.J t h) (B.jay t h)
      (B.hjay t h)

/-- Their model coordinates of `z_s(0)` are the stage matrices'. PROVED. -/
theorem NoChainStageDataχ.retained_zeta :
    ∀ s (h : s ∈ B.Gs) a,
      (B.retained s h).zeta (Fintype.equivFin (cD1 m0 m1 0) a) = stageZeta cm s a
  | 0, h, _ => (lt_irrefl 0 (B.hpos 0 h)).elim
  | _ + 1, _, a => by
    change stageZeta cm _ ((Fintype.equivFin (cD1 m0 m1 0)).symm
      (Fintype.equivFin (cD1 m0 m1 0) a)) = _
    rw [Equiv.symm_apply_apply]

/-- Their model differentials are the stage matrices'. PROVED. -/
theorem NoChainStageDataχ.retained_dC :
    ∀ s (h : s ∈ B.Gs) a b,
      (B.retained s h).dC (Fintype.equivFin (cD1 m0 m1 0) a) b = stageD0 cm s a b
  | 0, h, _, _ => (lt_irrefl 0 (B.hpos 0 h)).elim
  | _ + 1, _, a, b => by
    change stageD0 cm _ ((Fintype.equivFin (cD1 m0 m1 0)).symm
      (Fintype.equivFin (cD1 m0 m1 0) a)) b = _
    rw [Equiv.symm_apply_apply]

/-- **The stage data of (4.5) at a general address with no unused prime** (tex 3895–3921, 4150,
4391–4451), at the twisted point `P^χ`. Definition. -/
def noChainStagesχ (hL : L ≠ 0) : PackageStages45 cm U Pt :=
  stagesOfRetainedOn cm U B.hG L hL B.retained B.retained_zeta B.retained_dC

/-- Its multiplier is `L`. PROVED (definitional). -/
theorem noChainStagesχ_L (hL : L ≠ 0) : (noChainStagesχ B hL).L = L :=
  rfl

/-- **Its Kummer coordinates at a retained stage `t + 1` are the given lifts.** PROVED. -/
theorem noChainStagesχ_jay (hL : L ≠ 0) {t : ℕ} (h : t + 1 ∈ B.Gs) (a : cD1 m0 m1 0) :
    (noChainStagesχ B hL).jay (t + 1) a = B.jay t h (Fintype.equivFin (cD1 m0 m1 0) a) :=
  stagesOfRetainedOn_jay cm U B.hG L hL B.retained B.retained_zeta B.retained_dC h a

/-- **Its trace coefficient at a retained stage `t + 1` is that of G-E's twisted stage at
`(c, r)`** (`ε a_r`, so that `a − 2 = ε (a_r − 2 ε) = ε m`). PROVED. -/
theorem noChainStagesχ_stage_a (hL : L ≠ 0) {t : ℕ} (h : t + 1 ∈ B.Gs) :
    haveI := B.hr t h
    ((noChainStagesχ B hL).stage (t + 1)).a =
      (twistedStageAt B.hN (B.hAnc t h) (B.hadm t h) (B.hspl t h) B.hw B.hw0).a := by
  have := B.hr t h
  rw [noChainStagesχ, stagesOfRetainedOn_stage cm U B.hG L hL B.retained B.retained_zeta
    B.retained_dC h]
  exact ncStageχ_a (B.I t h) (B.hAnc t h) B.hN (B.hadm t h) (B.hspl t h) B.hw B.hw0 B.hcop
    (B.hPt t h)

/-- **The retained boundary in the limit at a general address** (`limit_identity_rat` at the
twisted no-chain stages): the central cycle of the limit model is `L m` times the limit twisted
Kummer coordinates plus a central boundary. PROVED. -/
theorem noChainStagesχ_limit (hL : L ≠ 0) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    toQ (ZInQ.Manuscript.RC.Limits.ulimVec U (stageZeta cm)) =
      ((L : ℚ_[2]) * ((noChainStagesχ B hL).mu : ℚ_[2])) •
          toQ (ZInQ.Manuscript.RC.Limits.ulimVec U (noChainStagesχ B hL).jay) +
        (ZInQ.Manuscript.RC.Limits.ulimMat U (stageD0 cm)).map PadicInt.Coe.ringHom *ᵥ
          toQ (ZInQ.Manuscript.RC.Limits.ulimVec U (noChainStagesχ B hL).vv) :=
  (noChainStagesχ B hL).limit_identity_rat hU

end ZInQ.Contrib.OneProof.R10Stages
