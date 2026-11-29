import ZInQKernel.Contrib.OneProof.RC.SamePlace.HeckeT
import ZInQKernel.Contrib.OneProof.RC.SamePlace.ResidueAt
import ZInQKernel.Contrib.OneProof.RC.PMAdelic.Comparison

/-! # The concrete coarse special fibre `X` (rc-same-place2, item 3 (b), D2)

`coarseFibre K ell N hNk h2k : PMAdelic.CoarseFibre` is the moduli-side coarse special fibre at
an algebraically closed `K` of characteristic `ell` (the lead's rulings R1–R4, R-A, R-G):

* `Point := ssPoint K ell N`, the supersingular pair classes of the pinned level model
  (rc-same-place1), with `ss := Set.univ`;
* `T := heckeT K ell N h2k`, the moduli Hecke sum through chosen separable seams, multiplicities
  kept, `0` off the good primes (D6 pieces 1–3);
* `W q := sigmaQSS ell` (σ_Q through the chosen separable seam at `Quot.out`, rc-same-place1) for
  `q` prime with `0 < N.factorization q`, and the identity at every other `q`;
* `frobenius := frobTwistSS ell`, the Frobenius twist (rc-same-place1).

No field mentions a class-set comparison, `levelDeuringClass`, `levelOrder`, `Adelic.hecke`,
`Adelic.atkin` or `Adelic.uniformizer`: `PMAdelic.OperatorComparison` (ELLIOT) then compares
independently defined maps, and `PMAdelic.JetchevKane` (GLUE) is a claim about the moduli
`X.ss`.

`stageX s i` is the stage family at `K = ResidueAt (StageKummer.place s i)`,
`ell = (s.q.stage i).p`, `N = StageKummer.level ℓ`, with `(N : K) ≠ 0` and `(2 : K) ≠ 0` from
generic8 (`stageNk`, `stage2k`); its `DecidableEq K` is the classical instance (`open scoped
Classical`), the one `GoodRowWire.stageRow` sees.

Provenance: on the spot (c). The manuscript describes supersingular pairs and coarse moduli points
(tex 8464–8473) and asserts that `W` and Frobenius act on the supersingular set (tex 8487–8490);
it has no coarse-fibre structure and no moduli formula for `W`. -/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels
open scoped WeierstrassCurve Classical
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages

namespace ZInQ.Manuscript.RC.SamePlace

open PMGeometry (ResidueAt)

section General

variable (K : Type) [Field K] [DecidableEq K] [IsAlgClosed K]
  (ell N : ℕ) [Fact ell.Prime] [NeZero N] [CharP K ell] [PerfectRing K ell]
  (hNk : (N : K) ≠ 0) (h2k : (2 : K) ≠ 0)

/-- **The moduli Atkin–Lehner operator `X.W`** (total in `q`): `sigmaQSS ell` (σ_Q through the
chosen separable seam at the representative `Quot.out`) for `q` prime with
`0 < N.factorization q`, and the identity at every other `q`. The consumers read only those
indices: `PMAdelic.OperatorComparison.atkin` (RC/PMAdelic/Comparison.lean, field `atkin`),
`SamePlaceData.point_W`, `ModelGeneric7.PointW`, `PMWire.GoodRow.point_W` and
`PMWire.GoodRow.atkin_value`, and the adapter `PMWire.adapter`, which passes `X.W` through at
every index to `atkin_quotient`, which reads only those indices. -/
def atkinW (q : ℕ) (x : ssPoint K ell N) : ssPoint K ell N :=
  if h : q.Prime ∧ 0 < N.factorization q then sigmaQSS ell h.1 h.2 hNk h2k x else x

/-- **The concrete coarse special fibre** at `K`: the supersingular pair classes with
`ss = univ`, the moduli Hecke sum `heckeT` as `T` (read by `OperatorComparison.hecke` at primes
with `¬ p ∣ N * ell`, and through the adapter `PMWire.adapter` by `hecke_quotient`, i.e.
`Relations.hecke` and `HeckePacket.divisor_eq`, only at those primes), σ_Q as `W` (`atkinW`)
and the Frobenius twist as `frobenius`. Built from the actual pair classes, the vendored Vélu
composite, the chosen seam maps and the Frobenius twist only. -/
def coarseFibre : PMAdelic.CoarseFibre where
  Point := ssPoint K ell N
  ss := Set.univ
  T := heckeT K ell N h2k
  W := atkinW K ell N hNk h2k
  frobenius := frobTwistSS ell

theorem coarseFibre_Point : (coarseFibre K ell N hNk h2k).Point = ssPoint K ell N :=
  rfl

theorem coarseFibre_ss : (coarseFibre K ell N hNk h2k).ss = Set.univ :=
  rfl

theorem coarseFibre_frobenius : (coarseFibre K ell N hNk h2k).frobenius = frobTwistSS ell :=
  rfl

variable {K ell N hNk h2k}

/-- `X.W` on the constrained range is σ_Q. -/
theorem coarseFibre_W {q : ℕ} (hq : q.Prime) (he : 0 < N.factorization q)
    (x : ssPoint K ell N) :
    (coarseFibre K ell N hNk h2k).W q x = sigmaQSS ell hq he hNk h2k x :=
  dite_eq_left_of_eq_true (eq_true ⟨hq, he⟩)

/-- `X.T` on the constrained range is the Hecke sum. -/
theorem coarseFibre_T {q : ℕ} (hq : q.Prime) (hgood : ¬ q ∣ N * ell) (x : ssPoint K ell N) :
    (coarseFibre K ell N hNk h2k).T q x =
      heckeSum ell hq (cast_ne_zero_of_not_dvd ell hq hgood) (not_dvd_left_of_not_dvd_mul hgood)
        h2k x :=
  heckeT_of_good ell N h2k hq hgood x

end General

section Stage

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} (s : StageKummer.Setup I L)
  (hN : 0 < StageKummer.level ℓ)
  (hB : (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.B)
  [NeZero (StageKummer.level ℓ)]

/-- **The stage family `X i`**: `coarseFibre` at `K = ResidueAt (StageKummer.place s i)`,
`ell = (s.q.stage i).p`, `N = StageKummer.level ℓ`, with generic8's `(N : K) ≠ 0` and
`(2 : K) ≠ 0` (`stageNk`, `stage2k`). -/
def stageX (i : ℕ) : PMAdelic.CoarseFibre :=
  coarseFibre (ResidueAt (StageKummer.place s i)) (s.q.stage i).p (StageKummer.level ℓ)
    (stageNk s hN hB i) (stage2k s i)

theorem stageX_Point (i : ℕ) : (stageX s hN hB i).Point =
    ssPoint (ResidueAt (StageKummer.place s i)) (s.q.stage i).p (StageKummer.level ℓ) :=
  rfl

theorem stageX_ss (i : ℕ) : (stageX s hN hB i).ss = Set.univ :=
  rfl

end Stage

end ZInQ.Manuscript.RC.SamePlace

#print axioms ZInQ.Manuscript.RC.SamePlace.atkinW
#print axioms ZInQ.Manuscript.RC.SamePlace.coarseFibre
#print axioms ZInQ.Manuscript.RC.SamePlace.coarseFibre_W
#print axioms ZInQ.Manuscript.RC.SamePlace.coarseFibre_T
#print axioms ZInQ.Manuscript.RC.SamePlace.stageX
#print axioms ZInQ.Manuscript.RC.SamePlace.stageX_ss
#print axioms ZInQ.Manuscript.RC.SamePlace.coarseFibre_Point
#print axioms ZInQ.Manuscript.RC.SamePlace.coarseFibre_ss
#print axioms ZInQ.Manuscript.RC.SamePlace.coarseFibre_frobenius
#print axioms ZInQ.Manuscript.RC.SamePlace.stageX_Point
