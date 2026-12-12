import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ChainView
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate17Unit

/-!
# Fidelity of the derived chain: the old chain datum is a chain view with the same values

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; the relaxed
functional is determined by the start functional up to a coboundary, tex 4160–4168, and the
coordinate depends on the functional only modulo coboundaries, tex 3750–3752).

* `lstep_cob_of`, **`lamD_cob`** (PROVED): along any chain whose identities hold over a field, the
  derived functionals differ from the chain's own functionals by coboundaries, when the start
  functionals do;
* **`chainV_withFun_eq`** (PROVED): hence the derived chain has the same values at every step;
* `ClassStart.genRep_sub` (PROVED): two generic representatives differ by a `Frac Λ`-coboundary;
* **`ChainView.ofLimitSTE`** (definition) and **`ChainView.vals_ofLimitSTE`** (PROVED): every
  inner-limit datum of the tree at an address with an unused prime gives a chain view (its stage
  matrices with the functional entries forgotten, the class start of its limit functional), with
  the same values along the chain. In particular the chain view is inhabited wherever the tree's
  chain datum is.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Central
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx kmCoord)
open ZInQ.Contrib.OneProof.MsProp96 (fcMap fcMap_hz fcMap_hlam)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (σBlock σFull)
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun

/-- The algebra map `Λ → Frac Λ`. -/
local notation "φF" => algebraMap Lambda (FractionRing Lambda)

/-! ### The derived functionals along a chain with functionals -/

section Field

variable {F : Type} [Field F] {m0 m1 m2 : ℕ} (c : ChainMat F m0 m1 m2) (f : FrobSeq F)
  (v : cD2 m1 m2 0 → F) {n : ℕ}

/-- **One step**: if the derived primitive functional of `T_i` is the chain's up to the
coboundary `μ d²`, the derived relaxed functional is the chain's up to a coboundary of the cone
model. PROVED. -/
theorem lstep_cob_of (H : c.Holds ⊥ f n) (hB : ∀ i < n, IsUnit (c.B i).det)
    (hv : v ᵥ* c.d1 = 0) (i : ℕ) (hi : i < n) (μ : Fin m2 → F)
    (hμ : lamD c f v i = c.lP i + μ ᵥ* c.blk2 i) :
    lstep c f i (lamD c f v i) = c.l i +
      (pointFactor (f.a i) (f.z i) (f.zi i) • μ - c.ν i) ᵥ* fromCols (c.blk2 i) (c.V i) := by
  have hl := lstep_closed c f i (hB i hi) (lamD_closed c f v n hv hB i hi.le)
  have hl' : c.l i ᵥ* c.cone1 i = 0 := funext fun a => Ideal.mem_bot.mp (H.hl i hi a)
  have h21 := (c.cx_of_holds H i hi.le).2
  have hQVB : c.blk2 i * c.Q i + c.V i * c.B i = 0 :=
    Matrix.ext fun a b => Ideal.mem_bot.mp (H.hQVB i hi a b)
  refine fun_unique c i h21 hQVB (hB i hi) hl hl' _ ?_
  funext a
  have hf := sub_eq_zero.mp (Ideal.mem_bot.mp (H.hfun i hi a))
  have hμa := congrFun hμ a
  simp only [Pi.add_apply] at hμa
  simp only [lstep, Function.comp_apply, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    sub_vecMul, smul_vecMul, Pi.sub_apply, hμa, hf]
  ring

/-- **The derived primitive functionals differ from the chain's by coboundaries** (tex
4160–4168), when the start functionals do. PROVED. -/
theorem lamD_cob (H : c.Holds ⊥ f n) (hB : ∀ i < n, IsUnit (c.B i).det)
    (hv : v ᵥ* c.d1 = 0) (μ0 : Fin m2 → F) (h0 : v = c.lP0 + μ0 ᵥ* c.d2) :
    ∀ i ≤ n, ∃ μ : Fin m2 → F, lamD c f v i = c.lP i + μ ᵥ* c.blk2 i
  | 0, _ => ⟨μ0, h0⟩
  | i + 1, hi => by
    obtain ⟨μ, hμ⟩ := lamD_cob H hB hv μ0 h0 i (Nat.le_of_succ_le hi)
    refine ⟨pointFactor (f.a i) (f.z i) (f.zi i) • μ - c.ν i, ?_⟩
    change lstep c f i (lamD c f v i) ∘ (chE2 m1 m2 i).symm =
      c.l i ∘ (chE2 m1 m2 i).symm + _
    rw [lstep_cob_of c f v H hB hv i hi μ hμ]
    rfl

/-- **The derived chain has the same values at every step** (the coordinate depends on the
functional only modulo coboundaries, tex 3750–3752). PROVED. -/
theorem chainV_withFun_eq (H : c.Holds ⊥ f n) (H' : (withFun c f v).Holds ⊥ f n)
    (hB : ∀ i < n, IsUnit (c.B i).det) (hv : v ᵥ* c.d1 = 0) (μ0 : Fin m2 → F)
    (h0 : v = c.lP0 + μ0 ᵥ* c.d2) : ∀ i, (withFun c f v).chainV H' i = c.chainV H i
  | 0 => by
    rw [ChainMat.chainV_zero, ChainMat.chainV_zero]
    unfold ChainMat.vPrim
    have hv' : v ᵥ* (c.blockAt H 0 (Nat.zero_le n)).toFour.d1 = 0 := hv
    have hl' : (c.lP0 + μ0 ᵥ* c.d2) ᵥ* (c.blockAt H 0 (Nat.zero_le n)).toFour.d1 = 0 := by
      rw [← h0]
      exact hv
    have e := kmCoord_congr_lam (c.blockAt H 0 (Nat.zero_le n)).toFour (c.zP 0) h0
      (c.blockAt_cycle H 0 (Nat.zero_le n)) hv' hl' (σBlock m0 (m1 + 4 * 0) m2)
    exact e.trans (ZInQ.Manuscript.RC.Wiring.KmIdent.kmCoord_add_boundary_functional _ _ _ _
      (c.blockAt_closed H 0 (Nat.zero_le n)) _ _)
  | i + 1 => by
    by_cases hi : i < n
    · rw [ChainMat.chainV_succ _ H' i hi, ChainMat.chainV_succ _ H i hi]
      obtain ⟨μ, hμ⟩ := lamD_cob c f v H hB hv μ0 h0 i hi.le
      have hs : lstep c f i (lamD c f v i) = c.l i +
          (pointFactor (f.a i) (f.z i) (f.zi i) • μ - c.ν i) ᵥ* fromCols (c.blk2 i) (c.V i) :=
        lstep_cob_of c f v H hB hv i hi μ hμ
      have hc : lstep c f i (lamD c f v i) ᵥ* (c.coneAt H i hi).toFour.d1 = 0 :=
        lstep_closed c f i (hB i hi) (lamD_closed c f v n hv hB i hi.le)
      have hl' : (c.l i + (pointFactor (f.a i) (f.z i) (f.zi i) • μ - c.ν i) ᵥ*
          fromCols (c.blk2 i) (c.V i)) ᵥ* (c.coneAt H i hi).toFour.d1 = 0 := by
        rw [← hs]
        exact hc
      unfold ChainMat.vRel
      have e := kmCoord_congr_lam (c.coneAt H i hi).toFour (c.z i) hs (c.coneAt_cycle H i hi) hc
        hl' (σFull m0 (m1 + 4 * i) m2 NS)
      have hC : ((withFun c f v).coneAt H' i hi).toFour = (c.coneAt H i hi).toFour := by
        unfold ChainMat.coneAt
        congr 2
        all_goals first
          | exact withFun_blk0 c f v i
          | exact withFun_blk1 c f v i
          | exact withFun_blk2 c f v i
      exact (kmCoord_congr_all (lam' := lstep c f i (lamD c f v i)) hC rfl rfl _
        (c.coneAt_cycle H i hi) _ hc _).trans
        (e.trans (ZInQ.Manuscript.RC.Wiring.KmIdent.kmCoord_add_boundary_functional _ _ _ _
          (c.coneAt_closed H i hi) _ _))
    · simp [ChainMat.chainV, hi]

/-- `lamD` depends on the matrix data only through the blocks `Q` and `B`. PROVED. -/
theorem lamD_congr {c₁ c₂ : ChainMat F m0 m1 m2} (hQ : c₁.Q = c₂.Q) (hB : c₁.B = c₂.B) :
    ∀ i, lamD c₁ f v i = lamD c₂ f v i
  | 0 => rfl
  | i + 1 => by
    change lstep c₁ f i (lamD c₁ f v i) ∘ _ = lstep c₂ f i (lamD c₂ f v i) ∘ _
    rw [lamD_congr hQ hB i]
    unfold lstep
    rw [hQ, hB]

/-- **`withFun` depends only on the class data.** PROVED. -/
theorem withFun_congr {c₁ c₂ : ChainMat F m0 m1 m2} (h0 : c₁.d0 = c₂.d0) (h1 : c₁.d1 = c₂.d1)
    (h2 : c₁.d2 = c₂.d2) (hQ : c₁.Q = c₂.Q) (hV : c₁.V = c₂.V) (hB : c₁.B = c₂.B)
    (hzP : c₁.zP0 = c₂.zP0) (hz : c₁.z = c₂.z) (hw : c₁.w = c₂.w) :
    withFun c₁ f v = withFun c₂ f v := by
  have hl : (fun i => lstep c₁ f i (lamD c₁ f v i)) = fun i => lstep c₂ f i (lamD c₂ f v i) := by
    funext i
    rw [lamD_congr f v hQ hB i]
    unfold lstep
    rw [hQ, hB]
  unfold withFun
  rw [hl]
  cases c₁
  cases c₂
  simp only at h0 h1 h2 hQ hV hB hzP hz hw
  subst h0 h1 h2 hQ hV hB hzP hz hw
  rfl

/-- The values of equal chains agree. PROVED. -/
theorem chainV_congr {c₁ c₂ : ChainMat F m0 m1 m2} (h : c₁ = c₂) (H₁ : c₁.Holds ⊥ f n)
    (H₂ : c₂.Holds ⊥ f n) (i : ℕ) : c₁.chainV H₁ i = c₂.chainV H₂ i := by
  subst h
  rfl

end Field

/-! ### Two generic representatives -/

section GenRep

variable {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  {X : FourCx Lambda ι0 ι1 ι2 ι3}

omit [Fintype ι0] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- **Two generic representatives differ by a `Frac Λ`-coboundary** (`vecMul_descent`). PROVED. -/
theorem ClassStart.genRep_sub (S : ClassStart X) {v w : ι2 → FractionRing Lambda}
    (hv : IsGenericRep X S.lam.lam v) (hw : IsGenericRep X S.lam.lam w) :
    ∃ μ : ι3 → FractionRing Lambda, v = w + μ ᵥ* X.d2.map φF := by
  obtain ⟨νv, hνv⟩ := hv.2
  obtain ⟨νw, hνw⟩ := hw.2
  have hd2 : X.d2.map (algebraMap Lambda KHat) =
      (X.d2.map φF).map (algebraMap (FractionRing Lambda) KHat) := by
    ext i j
    rfl
  have hdiff : (algebraMap (FractionRing Lambda) KHat ∘ (v - w)) =
      (νv - νw) ᵥ* (X.d2.map φF).map (algebraMap (FractionRing Lambda) KHat) := by
    rw [← hd2, sub_vecMul]
    funext b
    have h1 := congrFun hνv b
    have h2 := congrFun hνw b
    simp only [Function.comp_apply, Pi.add_apply] at h1 h2
    rw [Function.comp_apply, Pi.sub_apply, map_sub, h1, h2, Pi.sub_apply]
    abel
  obtain ⟨μ, hμ⟩ := vecMul_descent _ _ _ hdiff
  exact ⟨μ, by rw [← hμ, add_sub_cancel]⟩

end GenRep

/-! ### The old chain datum as a chain view -/

section OfLimit

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
  (L : CommonCoordinateLimitSTE C D F x U hU)

/-- The stage matrices of an inner-limit datum with their functional entries forgotten. -/
abbrev limModel : ℕ → ChainMat LamI L.m0 L.m1 L.m2 := fun s => zeroFun (L.c s)

/-- Their identities hold at `U`-many stages. PROVED. -/
theorem limModel_hs : ∀ᶠ s in (U : Filter ℕ),
    (limModel L s).Holds (stageIdeal s) L.f L.ps.length :=
  L.hs.mono fun _ h => holds_zeroFun h

/-- The limit functional of the datum is closed on the limit model of `C_∅`. PROVED. -/
theorem limLP0_closed : (limitChain L.c U).lP0 ᵥ*
    (limCxOf (limModel L) hU L.f L.ps.length (limModel_hs L)).d1 = 0 :=
  funext fun a => Ideal.mem_bot.mp ((limit_holds L.c hU L.f L.ps.length L.hs).hlP0 a)

/-- The limit class of the datum is a cycle of the limit model of `C_∅`. PROVED. -/
theorem limZP0_cycle : (limCxOf (limModel L) hU L.f L.ps.length (limModel_hs L)).d1 *ᵥ
    (limitChain L.c U).zP0 = 0 :=
  funext fun a => Ideal.mem_bot.mp ((limit_holds L.c hU L.f L.ps.length L.hs).hzP0 a)

/-- **The class start of an inner-limit datum**: its limit functional (the old case,
`ClassStart.ofLambda`). Definition. -/
abbrev limStart : ClassStart (limCxOf (limModel L) hU L.f L.ps.length (limModel_hs L)) :=
  ofLambda _ (limitChain L.c U).zP0 (limZP0_cycle L) (limitChain L.c U).lP0
    (limLP0_closed L)

/-- The two-place blocks of the datum's steps are invertible. PROVED. -/
theorem limUnit (i : ℕ) (hi : i < L.ps.length) :
    IsUnit (twoPlaceBlock ((L.f.map lamToF).Fr i) ((L.f.map lamToF).q i)
      ((L.f.map lamToF).z i) ((L.f.map lamToF).zi i)).det := by
  obtain ⟨hFr, hq, _, _, hz, hzi⟩ := L.hf i hi
  have hmem : L.ps[i] ∈ unusedAt F x := by
    rw [← L.hps, List.mem_toFinset]
    exact List.getElem_mem hi
  have hpQ : L.ps[i] ∈ F.Q := (mem_unusedAt.mp hmem).1
  obtain ⟨hpr, hp2⟩ := L.hprime _ hpQ
  rw [hFr, hq, hz, hzi]
  exact isUnit_iff_ne_zero.2 (leaf_det_twoPlaceBlock_ne_zero C F x hpr hp2 (L.hgood _ hpQ))

/-- **The class-level chain of the datum has the values of the datum's chain.** PROVED. -/
theorem classVal_limStart (hU2 : ∀ i < L.ps.length, IsUnit (twoPlaceBlock
      ((L.f.map lamToF).Fr i) ((L.f.map lamToF).q i) ((L.f.map lamToF).z i)
      ((L.f.map lamToF).zi i)).det) (i : ℕ) :
    classVal (limModel L) hU L.f L.ps.length (limModel_hs L) (limStart L) i =
      (fracChain L.c U).chainV (fracChain_holds L.c hU L.f L.ps.length L.hs) i := by
  have H := fracChain_holds L.c hU L.f L.ps.length L.hs
  have H' := classChain_holds (limModel L) hU L.f L.ps.length (limModel_hs L) (limStart L) hU2
  rw [classVal_eq _ hU _ _ _ _ H']
  have hgen : IsGenericRep (limCxOf (limModel L) hU L.f L.ps.length (limModel_hs L))
      (limStart L).lam.lam (φF ∘ (limitChain L.c U).lP0) :=
    ⟨fcMap_hlam _ _ (limLP0_closed L), 0, by rw [zero_vecMul, add_zero]; rfl⟩
  obtain ⟨μ, hμ⟩ := (limStart L).genRep_sub ((limStart L).genRep_spec ⟨_, hgen⟩) hgen
  have hB : ∀ i < L.ps.length, IsUnit ((fracChain L.c U).B i).det := fun i hi => by
    rw [classHolds_B_eq _ _ (ClassHolds.of_holds H) i hi]
    exact hU2 i hi
  have heq : classChain (limModel L) hU L.f L.ps.length (limModel_hs L) (limStart L) =
      withFun (fracChain L.c U) (L.f.map lamToF) (limStart L).genRep :=
    withFun_congr _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have H'' : (withFun (fracChain L.c U) (L.f.map lamToF) (limStart L).genRep).Holds ⊥
      (L.f.map lamToF) L.ps.length := heq ▸ H'
  rw [chainV_congr _ heq H' H'' i]
  exact chainV_withFun_eq (fracChain L.c U) (L.f.map lamToF) (limStart L).genRep H H'' hB
    (limStart L).genRep_closed μ hμ i

/-- **The chain view of an inner-limit datum** at an address with an unused prime: the stage
matrices with their functional entries forgotten, the class start of the limit functional, and the
datum's pins (the values agree, `classVal_limStart`). Definition. -/
def ChainView.ofLimitSTE (hne : (unusedAt F x).Nonempty) : ChainView C D F x U hU where
  hne := hne
  hprime := L.hprime
  hgood := L.hgood
  ps := L.ps
  hnd := L.hnd
  hps := L.hps
  f := L.f
  hf := L.hf
  m0 := L.m0
  m1 := L.m1
  m2 := L.m2
  model := limModel L
  hs := limModel_hs L
  hlam := fun s => funZero_zeroFun (L.c s)
  start := limStart L
  hz := rfl
  hprim := by
    rw [classVal_limStart L (limUnit L)]
    exact L.hprim
  htildeE := by
    obtain ⟨ε, _, hε⟩ := L.htildeE
    refine ⟨ε, ?_⟩
    rw [classVal_limStart L (limUnit L)]
    exact hε

/-- **The chain view of an inner-limit datum has the datum's values.** PROVED. -/
theorem ChainView.vals_ofLimitSTE (hne : (unusedAt F x).Nonempty) (i : ℕ) :
    (ChainView.ofLimitSTE L hne).vals i =
      (fracChain L.c U).chainV (fracChain_holds L.c hU L.f L.ps.length L.hs) i :=
  classVal_limStart L (limUnit L) i

/-- **Its primitive coordinate is the datum's** (`uPrimL`). PROVED. -/
theorem ChainView.uPrim_ofLimitSTE (hne : (unusedAt F x).Nonempty) :
    (ChainView.ofLimitSTE L hne).uPrim =
      (fracChain L.c U).chainV (fracChain_holds L.c hU L.f L.ps.length L.hs) 0 :=
  ChainView.vals_ofLimitSTE L hne 0

end OfLimit

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
