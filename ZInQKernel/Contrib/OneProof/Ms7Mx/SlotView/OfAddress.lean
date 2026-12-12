import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Ms7SwitchV
import ZInQKernel.Contrib.OneProof.Ms7Final.Switch

/-!
# The view of an old no-chain address (`View.ofAddress`)

The tree's no-chain address `Ms5Final.EmptyChain.NoChainAddress` carries one `Λ`-valued limit
functional on its retained models. Its view at the same data: the same stage matrices with the
functional entries set to zero (the functional is not read from them), the class-level start of
the old functional (`ClassStart.ofLambda`, whose representatives are its localizations), and the
old datum's pins. The coordinate is the old one (`uPrim_ofAddress`), and at the old functional's
localization the view's start stage is the old start stage (`startStage_ofAddress`).

* `ChainMat.zeroLam` (definition), `holds_zeroLam` (PROVED);
* **`View.ofAddress`** (definition), `uPrim_ofAddress` (PROVED);
* `startStage_ofAddress` (PROVED);
* `slotToV`, `famToV`, `pkgToV` (definitions): the packages
  with views at the same data;
* **`noChainSwitchLeaves9V_ofAddress`**, **`switchInputsMS7V_toV`** (PROVED): the tree's switching
  source gives the source with views at the same data (old `sw` ⇒ new `sw`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage toFracAt)
open ZInQ.Contrib.OneProof.MsProp96 (fcMap fcMap_hz fcMap_hlam)
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (NoChainAddress AddrSlot FamilyPackageE GenuineSelmerPackageE)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open NumberField IsDedekindDomain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (uPrimL limCxL limZL limLL σ0L startStageL
  limZL_cycle limLL_closed startZL startLL)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

/-- The stage matrices with zero functional entry. Definition. -/
def zeroLam {m0 m1 m2 : ℕ} (c : ChainMat LamI m0 m1 m2) : ChainMat LamI m0 m1 m2 :=
  { c with lP0 := 0 }

/-- With no step, zeroing the functional entry keeps the stage identities. PROVED. -/
theorem holds_zeroLam {m0 m1 m2 : ℕ} {c : ChainMat LamI m0 m1 m2} {I : Ideal LamI}
    {f : FrobSeq LamI} (H : c.Holds I f 0) : (zeroLam c).Holds I f 0 :=
  { h10 := H.h10
    h21 := H.h21
    hQVB := fun i hi => absurd hi (Nat.not_lt_zero i)
    hB := fun i hi => absurd hi (Nat.not_lt_zero i)
    hzP0 := H.hzP0
    hlP0 := fun a => by simp [zeroLam]
    hz := fun i hi => absurd hi (Nat.not_lt_zero i)
    hl := fun i hi => absurd hi (Nat.not_lt_zero i)
    hnorm := fun i hi => absurd hi (Nat.not_lt_zero i)
    hnormN := fun i hi => absurd hi (Nat.not_lt_zero i)
    hfun := fun i hi => absurd hi (Nat.not_lt_zero i) }

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}

namespace NoChainAddressV

variable (N : NoChainAddress C D F x U hU)

/-- The old datum has no step. PROVED. -/
theorem ps_eq : N.L.ps = [] := by
  have h := N.L.hps
  rw [N.hU0] at h
  simpa using h

/-- The old stage identities, with no step. PROVED. -/
theorem hs0 : ∀ᶠ s in (U : Filter ℕ), (N.L.c s).Holds (stageIdeal s) N.L.f 0 := by
  have h := N.L.hs
  rw [ps_eq N, List.length_nil] at h
  exact h

/-- The old datum's Frobenius data are the leaf data of the empty chain. PROVED. -/
theorem hf0 : LeafFrob C F x [] N.L.f := by
  have h := N.L.hf
  rw [ps_eq N] at h
  exact h

/-- The view's stage matrices: the old ones with zero functional entry. Definition. -/
abbrev model : ℕ → ChainMat LamI N.L.m0 N.L.m1 N.L.m2 := fun s => zeroLam (N.L.c s)

/-- Their identities hold at `U`-many stages. PROVED. -/
theorem model_holds : ∀ᶠ s in (U : Filter ℕ), (model N s).Holds (stageIdeal s) N.L.f 0 :=
  (hs0 N).mono fun _ h => holds_zeroLam h

/-- The view's limit model is the old limit model. PROVED (`rfl`). -/
theorem limCx_eq : limCxOf (model N) hU N.L.f 0 (model_holds N) = limCxL N.L := rfl

/-- The old functional is closed on the view's limit model. PROVED. -/
theorem lam_closed : limLL N.L ᵥ* (limCxOf (model N) hU N.L.f 0 (model_holds N)).d1 = 0 :=
  limLL_closed N.L

/-- The view's class-level start: the old functional's (`ClassStart.ofLambda`). Definition. -/
abbrev start : ClassStart (limCxOf (model N) hU N.L.f 0 (model_holds N)) :=
  ofLambda _ (limitChain (model N) U).zP0 (limZ_cycle _ hU _ 0 _) (limLL N.L)
    (lam_closed N)

/-- The start's coordinate is the old coordinate. PROVED. -/
theorem start_uprim : (start N).uprim (σV N.L.m0 N.L.m1 N.L.m2) = uPrimL N.L :=
  (uprim_ofLambda _ _ _ (limLL N.L) (lam_closed N) _
    (limLL_closed_fcMap N.L)).trans (uPrimL_eq_uprimAt N.L).symm

end NoChainAddressV

/-- **The view of an old no-chain address** at the same data. Definition. -/
def View.ofAddress (N : NoChainAddress C D F x U hU) : View C D F x U hU where
  hU0 := N.hU0
  hprime := N.L.hprime
  hgood := N.L.hgood
  f := N.L.f
  hf := NoChainAddressV.hf0 N
  m0 := N.L.m0
  m1 := N.L.m1
  m2 := N.L.m2
  model := NoChainAddressV.model N
  hs := NoChainAddressV.model_holds N
  hlam _ := rfl
  start := NoChainAddressV.start N
  hz := rfl
  link := ClassLink.nil _ (etaF ℓ F x) _
  heta := rfl
  hprim := by
    rw [NoChainAddressV.start_uprim N]
    exact N.L.hprim
  htilde := by
    obtain ⟨ε, hε, ht⟩ := N.L.htildeE
    rw [hε (NoChainAddressV.ps_eq N), Units.val_one, map_one, one_mul] at ht
    show IsTExpansion (etaF ℓ F x * (NoChainAddressV.start N).uprim (σV N.L.m0 N.L.m1 N.L.m2)) _
    rw [NoChainAddressV.start_uprim N]
    refine (congrArg (fun u => etaF ℓ F x * u) ?_).symm ▸ ht
    exact congrArg ((fracChain N.L.c U).chainV _) (show 0 = N.L.ps.length by simp [NoChainAddressV.ps_eq N])

/-- **The view's coordinate is the old coordinate.** PROVED. -/
theorem uPrim_ofAddress (N : NoChainAddress C D F x U hU) :
    (View.ofAddress N).uPrim = uPrimL N.L :=
  NoChainAddressV.start_uprim N

/-- The old functional's localization is a representative of the view's start at `𝔭`.
PROVED. -/
theorem isRepAt_ofAddress (N : NoChainAddress C D F x U hU) (P : Ideal Lambda) [P.IsPrime] :
    IsRepAt (View.ofAddress N).X (View.ofAddress N).start.lam.lam P (startLL N.L P) :=
  ⟨fcMap_hlam _ (algebraMap Lambda (Localization.AtPrime P)) (NoChainAddressV.lam_closed N), 0, by
    rw [zero_vecMul, add_zero]
    funext b
    change algebraMap (FractionRing Lambda) KHat
        (algebraMap (Localization.AtPrime P) (FractionRing Lambda)
          (algebraMap Lambda (Localization.AtPrime P) (limLL N.L b))) =
      algebraMap (FractionRing Lambda) KHat (algebraMap Lambda (FractionRing Lambda) (limLL N.L b))
    rw [← IsScalarTower.algebraMap_apply Lambda (Localization.AtPrime P)]⟩

/-- At the old functional's localization, the view's coordinate is nonzero when the old one is.
PROVED. -/
theorem ne_ofAddress (N : NoChainAddress C D F x U hU) (P : Ideal Lambda) [P.IsPrime]
    (hne : uPrimL N.L ≠ 0) :
    uprimAt (View.ofAddress N).X
      (σV (View.ofAddress N).m0 (View.ofAddress N).m1 (View.ofAddress N).m2)
      (View.ofAddress N).start.z
      (View.ofAddress N).start.hz (Localization.AtPrime P) (FractionRing Lambda) (startLL N.L P)
      (isRepAt_ofAddress N P).1 ≠ 0 := by
  rw [(View.ofAddress N).start.uprim_eq_rep _ P (isRepAt_ofAddress N P)]
  show (View.ofAddress N).uPrim ≠ 0
  rw [uPrim_ofAddress]
  exact hne

/-- **At the old functional's localization, the view's start stage is the old start stage.**
PROVED. -/
theorem startStage_ofAddress (N : NoChainAddress C D F x U hU) (P : Ideal Lambda) [P.IsPrime]
    (hP : P.height = 1) (hne : uPrimL N.L ≠ 0) :
    (View.ofAddress N).startStage P hP (isRepAt_ofAddress N P) (ne_ofAddress N P hne) =
      startStageL N.L P hP hne :=
  rfl

open scoped Classical in
/-- **The tree's tied no-chain switching chains give the view's** at the same data: at the old
functional's localization the view's start stage is the old one. PROVED. -/
theorem noChainSwitchLeaves9V_ofAddress {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
    (NP : Ms7E9.NoChainPres C D F x Ψ) (N : NoChainAddress C D F x U hU) (h : Ms7E9.NoChainSwitchLeaves9 NP N) :
    NoChainSwitchLeaves9V NP (View.ofAddress N) := by
  intro P _ hP h2
  refine ⟨startLL N.L P, isRepAt_ofAddress N P, fun hne h1 => ?_⟩
  have hne0 : uPrimL N.L ≠ 0 := by
    rw [← uPrim_ofAddress N]
    show (View.ofAddress N).start.uprim _ ≠ 0
    rw [← (View.ofAddress N).start.uprim_eq_rep _ P (isRepAt_ofAddress N P)]
    exact hne
  have e := startStage_ofAddress N P hP hne0
  rw [e] at h1 ⊢
  exact h P hP h2 hne0 h1

variable {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {h28 : MilneADT_I_2_8}
  {hI : IwasawaGenerators}

/-- The slot with the view of an old slot: the same address package at a chain, the view of the
old address at a no-chain slot. Definition. -/
def slotToV : AddrSlot C D F x Ψ U hU h28 hI → AddrSlotV C D F x Ψ U hU h28 hI
  | .chain A hne => .chain A hne
  | .noChain N => .noChain (View.ofAddress N)

/-- **The tree's switching source of a slot gives the one of its view.** PROVED. -/
theorem slotSourceMS7V_toV (B : AddrSlot C D F x Ψ U hU h28 hI)
    (h : Ms7Final.SlotSourceMS7 B) : SlotSourceMS7V (slotToV B) := by
  cases B with
  | chain A hne => exact h
  | noChain N =>
    obtain ⟨NP, hN⟩ := h
    classical
    exact ⟨NP, noChainSwitchLeaves9V_ofAddress NP N hN⟩

/-- The family package with views of an old family package. Definition. -/
def famToV {Fm : Family} (Q : FamilyPackageE C D Fm h28 hI) : FamilyPackageV C D Fm h28 hI where
  U := Q.U
  hU := Q.hU
  Ψ := Q.Ψ
  hex := Q.hex
  addr x := slotToV (Q.addr x)

/-- **The genuine Selmer package with views of an old package**, at the same data. Definition. -/
def pkgToV {W : WData ℓ} (pkg : GenuineSelmerPackageE W) : GenuineSelmerPackageV W where
  milne := pkg.milne
  iwasawa := pkg.iwasawa
  C := pkg.C
  fam Co Ce Fm hF := famToV (pkg.fam Co Ce Fm hF)

/-- **Old `sw` ⇒ new `sw`**: the tree's switching source over a package gives the source with
views over its package with views. PROVED. -/
theorem switchInputsMS7V_toV {W : WData ℓ} (pkg : GenuineSelmerPackageE W)
    (h : Ms7Final.SwitchInputsMS7 pkg) : SwitchInputsMS7V (pkgToV pkg) :=
  fun Co Ce Fm hF x => slotSourceMS7V_toV _ (h Co Ce Fm hF x)

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
