import ZInQKernel.Contrib.OneProof.HPcB.CentralSpec

/-!
# hPc-B, B1(ii) slot side (i): the central value of a class-start coordinate

Manuscript `diophantine_zq.tex`, the coordinate of `[z] ⊗ [λ]` (tex 3877–3892) read at the
height-one prime `(t)` (tex 3715–3718, 3759–3769) and its central specialization (tex 3924–3985,
4363–4369).

A class start carries a representative of its limit functional at every height-one prime
`𝔭 ≠ (2)`, in particular at `(t)`; the coordinate read there is the start coordinate
(`ClassStart.uprim_eq_rep`). So B1(i) applies to the start coordinate itself.

* `tIdeal_ne_two` (PROVED): `(t) ≠ (2)`;
* `classLamT`, `classLamT_rep`, `uprimAt_classLamT` (definition, PROVED): the representative at
  `(t)`;
* **`central_coord_classStart`** (PROVED): the centre of every `t`-expansion of the start
  coordinate is the coordinate of the central specialization of the start stage at `(t)`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.HPcB

open Matrix
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Wiring (IsTExpansion)
open ZInQ.Manuscript.RC (central)
open ZInQ.Manuscript.RC.Central (IsClassFunctionalCoord)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)

attribute [local instance] tIdeal_isPrime

/-- **`(t) ≠ (2)`**. PROVED. -/
theorem tIdeal_ne_two : tIdeal ≠ Ideal.span {(2 : Lambda)} := by
  intro h
  have h2 : (2 : Lambda) ∈ tIdeal := h ▸ Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_ofNat] at h2
  exact two_ne_zero h2

variable {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  {X : FourCx Lambda ι0 ι1 ι2 ι3} (S : ClassStart X) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ ι3 ⊕ Unit)

/-- **The representative of the limit functional at `(t)`** (definition). -/
def classLamT : ι2 → Localization.AtPrime tIdeal :=
  (S.hrep tIdeal tIdeal_height tIdeal_ne_two).choose

omit [Fintype ι0] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- It is a representative. PROVED. -/
theorem classLamT_rep : IsRepAt X S.lam.lam tIdeal (classLamT S) :=
  (S.hrep tIdeal tIdeal_height tIdeal_ne_two).choose_spec

/-- **The coordinate read at `(t)` is the start coordinate.** PROVED. -/
theorem uprimAt_classLamT :
    uprimAt X σ S.z S.hz (Localization.AtPrime tIdeal) (FractionRing Lambda) (classLamT S)
      (classLamT_rep S).1 = S.uprim σ :=
  S.uprim_eq_rep σ tIdeal (classLamT_rep S)

/-- **The centre of every `t`-expansion of the start coordinate is the coordinate of the central
specialization of the start stage at `(t)`** (tex 3924–3985, 4363–4369), when the coordinate is
nonzero and the stage has nonzero central adjugate. PROVED. -/
theorem central_coord_classStart (m : ℕ) (h1 : Fintype.card ι1 = Fintype.card ι0 + (m + 1))
    (h2 : Fintype.card ι2 = Fintype.card ι3 + (m + 1))
    (hne : uprimAt X σ S.z S.hz (Localization.AtPrime tIdeal) (FractionRing Lambda) (classLamT S)
      (classLamT_rep S).1 ≠ 0)
    (hres : ((startStageAt tIdeal X σ S.z S.hz (classLamT S) (classLamT_rep S).1 tIdeal_height m h1 h2
      hne).D.map rho0).adjugate ≠ 0)
    (U : PowerSeries ℚ_[2]) (hU : IsTExpansion (S.uprim σ) U) :
    IsClassFunctionalCoord
      ((startStageAt tIdeal X σ S.z S.hz (classLamT S) (classLamT_rep S).1 tIdeal_height m h1 h2 hne).D.map rho0)
      (fun i => rho0
        ((startStageAt tIdeal X σ S.z S.hz (classLamT S) (classLamT_rep S).1 tIdeal_height m h1 h2 hne).z i))
      (fun i => rho0
        ((startStageAt tIdeal X σ S.z S.hz (classLamT S) (classLamT_rep S).1 tIdeal_height m h1 h2 hne).w i))
      (central U) :=
  central_coord_uprimAt X σ S.z S.hz (classLamT S) (classLamT_rep S).1 m h1 h2 hne hres U
    (by rw [uprimAt_classLamT S σ]; exact hU)

end ZInQ.Contrib.OneProof.HPcB
