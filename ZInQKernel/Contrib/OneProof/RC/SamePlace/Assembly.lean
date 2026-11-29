import ZInQKernel.Contrib.OneProof.RC.SamePlace.CoarseFibre
import ZInQKernel.Contrib.OneProof.RC.SamePlace.PointFrob
import ZInQKernel.Contrib.OneProof.RC.SamePlace.FrobeniusSquare
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric7.Interface

/-! # `SamePlaceData` at the concrete coarse fibre, with `PointW` as a hypothesis
(rc-same-place2, item 5, D4)

`samePlaceData` assembles `GoodRowWire.SamePlaceData h₅ htame h₂ K X` at `X := coarseFibre K p N
hNk h2k` (D2), and `stageSamePlace s hN hB i` is its instance at the stage family
`X i := stageX s hN hB i`, of type `GoodRowWire.StageSamePlace s hN hB (stageX s hN hB i) i`, the
type of `sp i` in `GoodRowWire.oddStagedOfSamePlace`:

* `point`: rc-same-place1's `SamePlace.point h₅ htame h₂ K`;
* `point_W`: **the hypothesis `hW`**, rc-model-generic7's named Prop
  `ModelGeneric7.PointW h₅ htame h₂ (X := X) (SamePlace.point h₅ htame h₂ K)`; this file does not
  prove it (the point_W assembly does, after this run);
* `point_frob`: proved, `SamePlace.point_frob` (D3; no GLUE or ELLIOT input);
* `frobenius_sq`: rc-same-place1's `SamePlace.frobenius_involutive rfl J O`, from the class-set
  comparison `J` (GLUE: `J.classes.surjective`) and the operator comparison `O` (ELLIOT:
  `O.frobenius`) through the uniformizer involution, the route of the lead's ruling R4, not the
  manuscript's `F_{ℓ₀²}`-rationality route (tex 8469–8473; ruling R-L). It inherits the status of both inputs,
  `J` (GLUE) and `O` (ELLIOT): a discharge of `O` alone leaves it resting on `J`, and a future discharge of `J` or `O` must not assume it.

So `stageSamePlace` is conditional on `hW`, `J` and `O`; it retires no hypothesis of
`oddStagedOfSamePlace`. Provenance: assembly, on the spot (c); the compatibilities are asserted
at tex 8476–8492. -/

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

variable {p N : ℕ} [Fact p.Prime] [NeZero N] (h₅ : 5 ≤ p) (htame : ¬ p ∣ N * N.totient)
  (h₂ : 2 ≤ N) (K : Type) [Field K] [Algebra (ZMod p) K] [CharP K p] [DecidableEq K]
  [IsAlgClosed K] (hNk : (N : K) ≠ 0) (h2k : (2 : K) ≠ 0)
  {h : p % 4 = 3} {hN : 0 < N} {hcop : N.Coprime p}

/-- **`SamePlaceData` at the concrete coarse fibre**, with `point_W` the hypothesis `hW`
(`ModelGeneric7.PointW` of SP1's point map), `point_frob` proved (D3) and `frobenius_sq` from
`J` (GLUE) and `O` (ELLIOT). -/
def samePlaceData
    (hW : ModelGeneric7.PointW h₅ htame h₂ (X := coarseFibre K p N hNk h2k)
      (point h₅ htame h₂ K))
    (J : PMAdelic.JetchevKane p h N hN hcop (coarseFibre K p N hNk h2k))
    (O : PMAdelic.OperatorComparison p h N hN hcop (coarseFibre K p N hNk h2k) J) :
    GoodRowWire.SamePlaceData h₅ htame h₂ K (coarseFibre K p N hNk h2k) where
  point := point h₅ htame h₂ K
  point_W := hW
  point_frob := point_frob h₅ htame h₂
  frobenius_sq := frobenius_involutive rfl J O

end General

section Stage

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} (s : StageKummer.Setup I L)
  (hN : 0 < StageKummer.level ℓ)
  (hB : (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.B)
  [NeZero (StageKummer.level ℓ)]

/-- **The same-place data at stage `i`** for the stage family `stageX`: the type of `sp i` in
`GoodRowWire.oddStagedOfSamePlace`, conditional on `hW` (`ModelGeneric7.PointW` for SP1's
point map at `X := stageX s hN hB i`; still a hypothesis), `J` (GLUE) and `O` (ELLIOT). -/
def stageSamePlace (i : ℕ)
    (hW : ModelGeneric7.PointW (ModelGeneric5.stagePrime_five_le s i)
      (ModelGeneric5.stagePrime_not_dvd_tame s hN hB i) (ModelGeneric5.two_le_level hN)
      (X := stageX s hN hB i) (stagePoint s hN hB i))
    (J : PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_four s i)
      (StageKummer.level ℓ) hN (GoodRowWire.stage_coprime s hN hB i) (stageX s hN hB i))
    (O : PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_four s i)
      (StageKummer.level ℓ) hN (GoodRowWire.stage_coprime s hN hB i) (stageX s hN hB i) J) :
    GoodRowWire.StageSamePlace s hN hB (stageX s hN hB i) i :=
  samePlaceData (ModelGeneric5.stagePrime_five_le s i)
    (ModelGeneric5.stagePrime_not_dvd_tame s hN hB i) (ModelGeneric5.two_le_level hN)
    (ResidueAt (StageKummer.place s i)) (stageNk s hN hB i) (stage2k s i) hW J O

/-- The point of the assembled stage data is SP1's point map (so `stageRow`'s point is
`SamePlace.point`, through `GoodRowWire.stageRow_point`). -/
theorem stageSamePlace_point (i : ℕ) hW J O :
    (stageSamePlace s hN hB i hW J O).point = stagePoint s hN hB i :=
  rfl

end Stage

end ZInQ.Manuscript.RC.SamePlace

#print axioms ZInQ.Manuscript.RC.SamePlace.samePlaceData
#print axioms ZInQ.Manuscript.RC.SamePlace.stageSamePlace
#print axioms ZInQ.Manuscript.RC.SamePlace.stageSamePlace_point
