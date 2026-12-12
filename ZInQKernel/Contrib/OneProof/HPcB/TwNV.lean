import ZInQKernel.Contrib.OneProof.HPcB.TwJCycle
import ZInQKernel.Contrib.OneProof.R10Stages.NV
import ZInQKernel.Contrib.CloudB3E2Norm.RingClassMono
import ZInQKernel.Contrib.CloudB3E2Norm.GenusRingClass

/-!
# Non-vacuity of the twisted no-chain stage data (hPc-B, rule 15)

Manuscript `diophantine_zq.tex`, tex 3895–3921, 4150, 4391–4451, at an address `x` with no unused
prime (`U_x = ∅`) and any `h_x` (in particular `h_x ≠ 1`), over the tree's no-chain producer
`noChainPresOf I`.

* `condC`, `condC_ne_zero`, `thetaCond_eq_condC_mul`, `ringField_le_of_dvd`, **`exists_sqrt_h`**
  (PROVED): copied from lane a2's `R10Stages/ChainPx.lean` (hPc-B-chain handoff, section
  `Sqrt`, unchanged up to the namespace), as the design lead directed (reuse first);
* `coprime_condC` (PROVED): the conductor `c = ∏_{q ∈ Q, λ_q(x) = 1} q` is prime to `N·|D_K|`;
* **`noChainStageDataχ_nonempty`** (PROVED, conditional on `hadm`): for every multiplier `L`, the
  retained models of `C_∅` carrying the classes `zL … L` give stage matrices, a square root `w` of
  `h_x` in `H_c`, and a `NoChainStageDataχ` over the printed datum and `P^χ`. The admissibility
  of the datum at `(c, r_{t+1})` is the hypothesis `hadm` (no main producer at `c ≠ 1`; its
  construction from the held definition awaits the owner's clearance).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.HPcB

open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.MsHeegnerStages (ringField)

/-! ### The conductor and the square root of `h_x` (a2's `ChainPx`, section `Sqrt`) -/

section Sqrt

/-- **The stage-independent part of the conductor** `c = ∏_{q ∈ Q, λ_q(x) = 1} q`. Definition. -/
def condC (F : Family) (x : Addr F.b) : ℕ := ∏ q ∈ F.Q with F.lam q x = 1, q

/-- It is nonzero (the primes of the family). PROVED. -/
theorem condC_ne_zero {F : Family} (x : Addr F.b) (hQ : ∀ q ∈ F.Q, q.Prime ∧ q ≠ 2) :
    condC F x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q hq => (hQ q (Finset.mem_filter.mp hq).1).1.ne_zero

/-- **The conductor of the stage**: `θ_x(r) = c r`. PROVED. -/
theorem thetaCond_eq_condC_mul (F : Family) (x : Addr F.b) (r : ℕ) :
    thetaCond F x r = condC F x * r :=
  mul_comm _ _

variable {K : Type} [Field K] [NumberField K]

/-- Ring class fields grow along divisibility of the conductor. PROVED. -/
theorem ringField_le_of_dvd {n m : ℕ} [NeZero n] [hm : NeZero m] (h : n ∣ m) :
    ringField K n ≤ ringField K m := by
  obtain ⟨k, rfl⟩ := h
  have : NeZero k := ⟨right_ne_zero_of_mul hm.out⟩
  exact ZInQ.Contrib.CloudB3E2.NormCochain.ringClassField_le_mul n k

/-- **`h_x` has a square root in the ring class field of conductor `c`** (genus theory:
`√q* ∈ H_q`, `ZInQ.Contrib.CloudB3E2.GenusRingClass.sqrt_qstar_mem_ringClassField`). PROVED. -/
theorem exists_sqrt_h (h2 : Module.finrank ℚ K = 2) (hcx : NumberField.IsTotallyComplex K)
    {F : Family} (x : Addr F.b) (hQ : ∀ q ∈ F.Q, q.Prime ∧ q ≠ 2) :
    haveI : NeZero (condC F x) := ⟨condC_ne_zero x hQ⟩
    ∃ w : ringField K (condC F x), w ^ 2 = algebraMap K _ ((F.h x : ℤ) : K) := by
  have : NeZero (condC F x) := ⟨condC_ne_zero x hQ⟩
  -- a square root of `q*` in the separable closure, for every `q`
  have hroot : ∀ q : ℕ, ∃ z : SeparableClosure K,
      z ^ 2 = algebraMap K (SeparableClosure K) ((ZInQ.Contrib.CloudB3E2.GenusSquare.qstar q : ℤ) : K) :=
    fun q => IsSepClosed.exists_pow_nat_eq _ 2
  let z : ℕ → SeparableClosure K := fun q => (hroot q).choose
  have hz : ∀ q, z q ^ 2 =
      algebraMap K (SeparableClosure K) ((ZInQ.Contrib.CloudB3E2.GenusSquare.qstar q : ℤ) : K) :=
    fun q => (hroot q).choose_spec
  -- each lies in `H_q ⊆ H_c`
  have hmem : ∀ q ∈ F.Q.filter (fun q => F.lam q x = 1), z q ∈ ringField K (condC F x) := by
    intro q hq
    obtain ⟨hp, h2q⟩ := hQ q (Finset.mem_filter.mp hq).1
    have : Fact q.Prime := ⟨hp⟩
    have : NeZero q := ⟨hp.ne_zero⟩
    have h1 : z q ∈ ringField K q :=
      ZInQ.Contrib.CloudB3E2.GenusRingClass.sqrt_qstar_mem_ringClassField h2 hcx h2q (hz q)
    exact ringField_le_of_dvd (n := q) (m := condC F x)
      (show q ∣ condC F x from Finset.dvd_prod_of_mem _ hq) h1
  have hint : (∏ q ∈ F.Q.filter (fun q => F.lam q x = 1),
      ZInQ.Contrib.CloudB3E2.GenusSquare.qstar q) = F.h x := by
    unfold Family.h
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hp, h2q⟩ := hQ q hq
    have hodd : q % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2q)
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h01 (F.lam q x) with h0 | h1
    · simp [h0]
    · simp only [h1, ite_true, ZInQ.Contrib.CloudB3E2.NormCochain.qstar_eq_rc hodd]
      rw [show ZMod.val (1 : ZMod 2) = 1 from rfl, pow_one]
  refine ⟨⟨∏ q ∈ F.Q.filter (fun q => F.lam q x = 1), z q,
    IntermediateField.prod_mem _ hmem⟩, ?_⟩
  apply Subtype.ext
  change (∏ q ∈ F.Q.filter (fun q => F.lam q x = 1), z q) ^ 2 =
    algebraMap K (SeparableClosure K) ((F.h x : ℤ) : K)
  rw [← Finset.prod_pow, Finset.prod_congr rfl fun q _ => hz q, ← map_prod, ← hint]
  push_cast
  rfl

end Sqrt

/-! ### The record at a no-chain producer slot -/

section NV

open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.R10Stages
open ZInQ.Contrib.CloudB3E2.NormCochain (FullAnchor)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0 NoChainE2Inputs st0Mat)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zActOf zL zL_closed anchorU normRelationsU datumU)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs noChainPresOf noChainE2InputsOf StartPin0
  NoChainPrints exists_cx0_st0 cmPatch ncLam ncLam_closed nc_fixed_finite nc_support
  nc_pos_eventually)
open ZInQ.Contrib.OneProof.Ms7Mx.GE (basePointχ)
open scoped Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

omit [(Ecurve ℓ).IsElliptic] in
/-- The family primes are odd primes. PROVED. -/
theorem primes_of_inputs (I : NoChainInputs (D := D) (x := x) G) :
    ∀ q ∈ F.Q, q.Prime ∧ q ≠ 2 :=
  fun q hq => ⟨(I.hF q hq).1, (I.hF q hq).2.1⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- `c ≠ 0` as an instance-ready fact. PROVED. -/
theorem neZero_condC (I : NoChainInputs (D := D) (x := x) G) : NeZero (condC F x) :=
  ⟨condC_ne_zero x (primes_of_inputs I)⟩

/-- **The conductor is prime to `N·|D_K|`** (from `d ⊥ 2 N |D_K|` and `c ∣ θ_x(r) = d`) for the
printed datum. PROVED. -/
theorem coprime_condC (I : NoChainInputs (D := D) (x := x) G)
    (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
    (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) :
    (condC F x).Coprime ((datumU (noChainE2InputsOf I cd hcomp hrk 0)).N *
      (datumU (noChainE2InputsOf I cd hcomp hrk 0)).DK.natAbs) := by
  rw [(anchorU (noChainE2InputsOf I cd hcomp hrk 0)).anchor.1,
    (anchorU (noChainE2InputsOf I cd hcomp hrk 0)).anchor.2.1]
  have h2 := (noChainE2InputsOf I cd hcomp hrk 0).hd2
  have hcd : condC F x ∣ (noChainE2InputsOf I cd hcomp hrk 0).d :=
    Dvd.intro _ (thetaCond_eq_condC_mul F x (G.r (0 + 1))).symm
  refine (Nat.Coprime.coprime_dvd_left hcd h2).coprime_dvd_right ?_
  exact Dvd.intro_left 2 (mul_assoc _ _ _).symm

/-- **Non-vacuity of the twisted no-chain stage data** (rule 15) at an address `x` with no unused
prime and any `h_x`, from the inputs of the tree's no-chain producer, the splitting of the moving
primes, and the admissibility `hadm` of the printed datum at `(c, r_{t+1})` (hypothesis): for every
`L`, the retained models of `C_∅` carrying the classes `zL … L` give stage matrices `cm`, a square
root `w` of `h_x` in `H_c` (`c = ∏_{q ∈ Q, λ_q(x) = 1} q`), and a `NoChainStageDataχ` over the
printed datum and its twisted base point `P^χ`. PROVED (conditional on `hadm`). -/
theorem noChainStageDataχ_nonempty [((Ecurve ℓ).baseChange C.K).IsElliptic]
    (I : NoChainInputs (D := D) (x := x) G)
    (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
    (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (P : ∀ s, StartPin0 (noChainPresOf I) s)
    (pr : NoChainPrints)
    (hsplit : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape.MovingPrimesSplit G.toFamily)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (L : ℤ)
    (hrs : ∀ t, jacobiSym (NumberField.discr C.K) (G.r (t + 1)) = 1)
    (hadm : ∀ t, (datumU (noChainE2InputsOf I cd hcomp hrk 0)).Admissible (condC F x)
      (G.r (t + 1))) :
    haveI := neZero_condC I
    ∃ (m0 m1 m2 : ℕ) (cm : ℕ → ChainMat LamI m0 m1 m2) (w : ringField C.K (condC F x))
      (Pt : ((Ecurve ℓ).baseChange (ringField C.K (condC F x))).toAffine.Point),
      Nonempty (NoChainStageDataχ (noChainPresOf I) U cm
        (datumU (noChainE2InputsOf I cd hcomp hrk 0)) (condC F x) w Pt L) := by
  have := neZero_condC I
  obtain ⟨w, hw⟩ := exists_sqrt_h I.h2 I.htc x (primes_of_inputs I)
  have hw0 : w ≠ 0 := by
    rintro rfl
    apply Family.h_ne_zero I.hF x
    have h0 : algebraMap C.K (ringField C.K (condC F x)) ((F.h x : ℤ) : C.K) = 0 := by
      rw [← hw]
      ring
    exact_mod_cast (map_eq_zero_iff _ (algebraMap C.K _).injective).mp h0
  obtain ⟨m0, m1, m2, hsh⟩ := exists_cx0_st0 (noChainPresOf I) pr.h410 pr.h51 pr.h28 pr.h23
    pr.hlcd pr.hloc pr.hglob hcomp.1 (nc_fixed_finite I) (nc_support I) hsplit {s : ℕ | 0 < s} U
    (fun _ hs => hs) (nc_pos_eventually U hU) (zL I cd hcomp hrk L) (zL_closed I cd hcomp hrk L)
    (ncLam I P) (ncLam_closed I P)
  let Gs : Set ℕ :=
    {s : ℕ | 0 < s ∧ Nonempty (CMState m0 m1 m2 (cx0 (noChainPresOf I) s) 0)}
  let st : ∀ s, s ∈ Gs → CMState m0 m1 m2 (cx0 (noChainPresOf I) s) 0 := fun s h =>
    cmPatch (Classical.choice h.2) (zL I cd hcomp hrk L s) (zL_closed I cd hcomp hrk L s)
      (ncLam I P s) (ncLam_closed I P s)
  let cm : ℕ → ChainMat LamI m0 m1 m2 := fun s =>
    if h : s ∈ Gs then stageLift s (st0Mat (st s h)) else ChainMat.zeroMat _ _ _ _
  have hcop := coprime_condC I cd hcomp hrk
  exact ⟨m0, m1, m2, cm, w, basePointχ (anchorU (noChainE2InputsOf I cd hcomp hrk 0)) hcop hw hw0,
    ⟨noChainStageDataχOfModels Gs (hsh.mono fun _ hs => ⟨hs.1, hs.2⟩) (fun _ h => h.1) st
      (fun s h => dite_eq_left h) (fun t _ => noChainE2InputsOf I cd hcomp hrk t)
      (fun t _ => anchorU (noChainE2InputsOf I cd hcomp hrk t))
      (normRelationsU (noChainE2InputsOf I cd hcomp hrk 0)) hw hw0 hcop (fun t _ => G.r (t + 1))
      (fun t _ => ⟨(G.r_prime (t + 1)).ne_zero⟩)
      (fun t _ => thetaCond_eq_condC_mul F x (G.r (t + 1))) (fun t _ => hadm t)
      (fun t _ => ZInQ.Contrib.OneProof.Ms3Coherence.split_of_anchor
        (anchorU (noChainE2InputsOf I cd hcomp hrk 0)) (hrs t))
      (fun _ _ => rfl) (fun _ _ => rfl)⟩⟩

end NV

end ZInQ.Contrib.OneProof.HPcB
