import ZInQKernel.Contrib.OneProof.RC.GoodRowWire.Row
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric8.ResidueAt
import ZInQKernel.Contrib.OneProof.RC.SamePlace.PointForm
import ZInQKernel.Contrib.OneProof.RC.SamePlace.FrobeniusTwist
import ZInQKernel.Contrib.OneProof.RC.SamePlace.AtkinLehner

/-! # The same-place pieces at the stage residue field (rc-same-place2, item 2, D1)

At stage `i` of a stage setup `s`, with `K := ResidueAt (StageKummer.place s i)`,
`p := (s.q.stage i).p` and `N := StageKummer.level ℓ`, this file instantiates the moduli pieces of
rc-same-place1 at `K`:

* `stagePoint`: `SamePlace.point h₅ htame h₂ K` with the stage-prime hypotheses
  `h₅ := ModelGeneric5.stagePrime_five_le s i`, `htame := ModelGeneric5.stagePrime_not_dvd_tame s hN hB i`
  and `h₂ := ModelGeneric5.two_le_level hN`;
* `stageFrob`: `SamePlace.frobTwistSS p` (the Frobenius twist on supersingular pair classes);
* `stageSigma q`: `SamePlace.sigmaQSS p` (σ_Q through the chosen separable seam at `Quot.out`),
  with `(N : K) ≠ 0` and `(2 : K) ≠ 0` supplied by rc-model-generic8's
  `ModelGeneric8.residueAt_natCast_ne_zero` (from `htame`) and `ModelGeneric8.residueAt_two_ne_zero`
  (from `h₅`) at `v := StageKummer.place s i` (`stageNk`, `stage2k`).

Instances at `K`: `CharP K p`, `Algebra (ZMod p) K` and `IsAlgClosed K` are the tree's
(`RC/WitnessSpec/CurveAtPlace.lean`, `FrobeniusPlace.valuationResidue_charP`,
`valuationResidue_algebra`, `valuationResidue_algClosed`); `Fact p.Prime` is
`O7Assemble.stagePrime`; `PerfectRing K p` is Mathlib's `IsAlgClosed.perfectRing`; `DecidableEq K`
is the classical instance of `open scoped Classical`, the one `GoodRowWire.stageRow` sees.

Provenance: wiring only (c). The printed reasons are `ℓ₀ ∤ N` (tex 8476–8478) and
`ℓ₀ ≡ −1 mod 4` (tex 8437). -/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels
open scoped WeierstrassCurve Classical
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages

namespace ZInQ.Manuscript.RC.SamePlace

open PMGeometry (ResidueAt)
open PMQuotient (residueSource)

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} (s : StageKummer.Setup I L)
  (hN : 0 < StageKummer.level ℓ)
  (hB : (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.B)
  [NeZero (StageKummer.level ℓ)]

include hN hB in
/-- `(N : K) ≠ 0` at the stage residue field: generic8's `residueAt_natCast_ne_zero` at
`v := StageKummer.place s i` and `htame := stagePrime_not_dvd_tame s hN hB i`. -/
theorem stageNk (i : ℕ) : ((StageKummer.level ℓ : ℕ) : ResidueAt (StageKummer.place s i)) ≠ 0 :=
  ModelGeneric8.residueAt_natCast_ne_zero (StageKummer.place s i)
    (ModelGeneric5.stagePrime_not_dvd_tame s hN hB i)

/-- `(2 : K) ≠ 0` at the stage residue field: generic8's `residueAt_two_ne_zero` at
`v := StageKummer.place s i` and `h₅ := stagePrime_five_le s i`. -/
theorem stage2k (i : ℕ) : (2 : ResidueAt (StageKummer.place s i)) ≠ 0 :=
  ModelGeneric8.residueAt_two_ne_zero (StageKummer.place s i) (ModelGeneric5.stagePrime_five_le s i)

/-- The `PerfectRing` instance at the stage residue field is found by instance search (Mathlib's
`IsAlgClosed.perfectRing`). -/
example (i : ℕ) : PerfectRing (ResidueAt (StageKummer.place s i)) (s.q.stage i).p :=
  inferInstance

/-- **SP1's point map at stage `i`**: `SamePlace.point` at `K = ResidueAt (StageKummer.place s i)`
with the stage-prime hypotheses. -/
def stagePoint (i : ℕ) :
    ssPoint (ResidueAt (StageKummer.place s i)) (s.q.stage i).p (StageKummer.level ℓ) →
      (residueSource (s.q.stage i).p (ResidueAt (StageKummer.place s i)) ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom (ModelNeron.closed (s.q.stage i).p)))).obj
          (Pinned.Y0Level (ModelGeneric5.stagePrime_five_le s i)
            (ModelGeneric5.stagePrime_not_dvd_tame s hN hB i) (ModelGeneric5.two_le_level hN))) :=
  point (ModelGeneric5.stagePrime_five_le s i) (ModelGeneric5.stagePrime_not_dvd_tame s hN hB i)
    (ModelGeneric5.two_le_level hN) (ResidueAt (StageKummer.place s i))

/-- **SP1's Frobenius twist at stage `i`**: `SamePlace.frobTwistSS p` on the supersingular pair
classes over `K = ResidueAt (StageKummer.place s i)`. -/
def stageFrob (i : ℕ) :
    ssPoint (ResidueAt (StageKummer.place s i)) (s.q.stage i).p (StageKummer.level ℓ) →
      ssPoint (ResidueAt (StageKummer.place s i)) (s.q.stage i).p (StageKummer.level ℓ) :=
  frobTwistSS (s.q.stage i).p

/-- **SP1's σ_Q at stage `i`**: `SamePlace.sigmaQSS p` over `K = ResidueAt (StageKummer.place s i)`,
with `(N : K) ≠ 0` and `(2 : K) ≠ 0` from generic8 (`stageNk`, `stage2k`). -/
def stageSigma (i : ℕ) {q : ℕ} (hq : q.Prime) (he : 0 < (StageKummer.level ℓ).factorization q) :
    ssPoint (ResidueAt (StageKummer.place s i)) (s.q.stage i).p (StageKummer.level ℓ) →
      ssPoint (ResidueAt (StageKummer.place s i)) (s.q.stage i).p (StageKummer.level ℓ) :=
  sigmaQSS (s.q.stage i).p hq he (stageNk s hN hB i) (stage2k s i)

end ZInQ.Manuscript.RC.SamePlace

#print axioms ZInQ.Manuscript.RC.SamePlace.stageNk
#print axioms ZInQ.Manuscript.RC.SamePlace.stage2k
#print axioms ZInQ.Manuscript.RC.SamePlace.stagePoint
#print axioms ZInQ.Manuscript.RC.SamePlace.stageFrob
#print axioms ZInQ.Manuscript.RC.SamePlace.stageSigma
