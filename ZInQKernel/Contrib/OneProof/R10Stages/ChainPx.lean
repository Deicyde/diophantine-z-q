import ZInQKernel.Contrib.OneProof.R10Stages.ChainP0
import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.TraceTwistStage
import ZInQKernel.Contrib.CloudB3E2Norm.RingClassMono
import ZInQKernel.Contrib.CloudB3E2Norm.GenusRingClass

/-!
# hPc-B-chain (handoff): the conductor and the square root of `h_x` at a chain presentation `P_x`

Manuscript `diophantine_zq.tex`, tex 2914–2936 (the twist by `χ_{h_x}`), 3895–3925 (the stages of
(4.5), `m_i = a_{r_i} − 2 χ_h(r_i)`), 4142–4194 (the chain address `x`, `h_x ≠ 1`).

At a chain address `x`, the conductor of the stage `t + 1` is `θ_x(r_{t+1}) = c · r_{t+1}` with the
stage-independent `c = ∏_{q ∈ Q, λ_q(x) = 1} q`, and `h_x` has a square root in the ring class field
`H_c` (genus theory). These are the `hd` / `hw` inputs of main's G-E `fibreStageInputsTwisted` at
`P_x` (see the README for the per-stage assembly plan).

* `condC` (definition), `condC_ne_zero`, `thetaCond_eq_condC_mul` (PROVED);
* `ringField_le_of_dvd` (PROVED): `H_n ⊆ H_m` for `n ∣ m`;
* **`exists_sqrt_h`** (PROVED): `∃ w ∈ H_c, w² = h_x`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages.ChainPx

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.MsHeegnerStages (ringField)

/-! ### The conductor and the square root of `h_x` -/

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

end ZInQ.Contrib.OneProof.R10Stages.ChainPx
