# y3-milne-discharge: four Milne rows proved, the fifth bypassed

- none yet (no fold in this run: the rows stay in `HDec.HSyn.OpenResearchLeaves83` until the lead's fold).
- No error verdict.
- milneTorsionCount: removable by `Y3Buzzard.milneRem84_proof : Y3Buzzard.MilneRem84`.
- milneProp207At3: removable by `Y3Buzzard.milneProp207At3_proof : Y3Buzzard.MilneProp207 3`.
- milneProp207At5: removable by `Y3Buzzard.milneProp207At5_proof : Y3Buzzard.MilneProp207 5`.
- milneThm125Pts: removable by `Y3Buzzard.milneThm125Pts_proof : Y3Buzzard.MilneThm125Pts`.
- milneZeroPreservingHomLN: removable by bypass through `Y3Buzzard.y3FullThreeRepZ30_of_printed_raynaud_red`;
  Milne Cor. 20.2(a) proved only for FECs (abelian schemes of relative dimension 2 with a ring homomorphism from O)
  over reduced locally noetherian bases.
- Main result: all five items closed. `Y3Buzzard.y3FullThreeRepZ30_of_printed_raynaud_red` proves
  `Y3RouteA.Y3FullThreeRepZ30` from the four rows that stay (buzzardXDV15Lit, buzzardLemma22Full5,
  egaIV1757SmoothNormal, raynaudLNM119Normal). Once folded: 30 -> 25. Every new theorem's axioms are propext,
  Classical.choice, Quot.sound.

## For the lead's fold

- Autofold discharges (the DISCHARGES lines below): `OpenResearchLeaves83.milneTorsionCount` by
  `Y3Buzzard.milneRem84_proof`; `.milneProp207At3` by `Y3Buzzard.milneProp207At3_proof`; `.milneProp207At5` by
  `Y3Buzzard.milneProp207At5_proof`; `.milneThm125Pts` by `Y3Buzzard.milneThm125Pts_proof`.
- milneZeroPreservingHomLN leaves only by rerouting the y3FullThreeRepZ30 assignment (ZInQKernel/OneProof/H/TailZ111.lean:186)
  through `Y3Buzzard.y3FullThreeRepZ30_of_printed_raynaud_red hL hBz hE hRay` (or `..._red_ml` with `hMl` if the
  fold keeps milneThm125Pts). This is a hand-written conversion; `#discharges` cannot list it. After the reroute
  nothing on the frozenTarget route consumes `ZeroPreservingIsHomLN`.
- In the same commit, the reviews.tsv rows of the removed fields (docs/one-proof/reviews.tsv:23-26 and :28 at the
  base) move unchanged to docs/one-proof/reviews-retired.tsv, with a new dated note appended to
  docs/one-proof/reviews-retired.md (as earlier folds did; the newest note is the F3 fold's at :32-38), since
  scripts/one_proof/render_open.py:261-264 rejects a reviews row whose field has left kinds.tsv. The four LEAF rows
  carry the maintainer's rulings of 2026-11-27.
- Stale prose a fold would copy (field docstrings at TailZ111.lean:159-175). For the fields that stay: :159, :165, :171, :173.
  :159 and :165 end "One of the eight rows that replace y3FullThreeRepZ30
  (Y3Buzzard.y3FullThreeRepZ30_of_printed_xdv15)", stale since the F3 fold. :171 and :173 end "One of the nine rows
  ... (Y3Buzzard.SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud)", stale once the assignment is rerouted. :159
  names milneProp207At5 as an input of b1Prime_of_literal (now `milneProp207At5_proof`). :165 cites
  serreRigidityFibreZ30_of_leaves (replaced by `serreRigidityFibreZ30_of_leaves_red`) and names milneThm125Pts, which
  leaves. :167 (milneThm125Pts) leaves with its field. The docstrings of the leaving fields (:161, :163, :169, :175)
  leave with them. ZInQKernel/Contrib/OneProof/Y3FullThreeRepZ30/README.md (:18, :249) stays.

## New definitions and theorems (all in ZInQKernel/Contrib/OneProof/Y3MilneDischarge/)

AbVarBridge.lean
- `noncomputable def Y3Buzzard.MilneDischarge.fecAbVar {k : Type} [Field k] (B : FEC (Spec (CommRingCat.of k))) :
  PkgI3.AbVar k`: X := B.F, grp := B.grp, proper := B.proper, Smooth from B.smooth (relative dimension 2),
  GeometricallyIntegral := SGRSplit.smoothGeomConnIntegral k _ B.F.hom _ B.geomConn. Plain def.
- `Y3Buzzard.MilneDischarge.fecAbVar_X : (fecAbVar B).X = B.F` (rfl).

Rem84.lean
- `theorem Y3Buzzard.milneRem84_proof : MilneRem84`. It applies ZInQ.Contrib.CloudB3W16Torsion.card_torsion to
  `ObjBridge.toGrp (fecAbVar (A.pullback s))`, with dimension 2 from
  ZInQ.Contrib.Dim.topologicalKrullDim_eq_of_smoothOfRelativeDimension, and moves the count to points over `s`
  by `Equiv.subtypeEquiv` of `Equiv.ofBijective (fibreMap hpb ht) (fibreMap_bijective hpb ht)` (fibreMap_pow,
  fibreMap_eq_one_iff). No copy.

IotaInjective.lean
- `theorem Y3Buzzard.iota_injective_of_nonempty (S : Over Z30Base) (A : FEC S.left) [Nonempty S.left] :
  Function.Injective A.iota := iota_injective milneRem84_proof S A`.

Prop207.lean (namespace Y3Buzzard.MilneDischarge unless noted)
- `etale_iota_natCast_ring (R : Type) [CommRing R] (A : FEC (Spec (CommRingCat.of R))) (n : ℕ) (hn : IsUnit (n : R)) :
  AlgebraicGeometry.Etale (A.iota (n : O))` (by H101DirectFieldRoute.multiplication_etale and iotaHom_natCast).
- private `fibre_eqToHom_fiberι'`, `fibre_eqToHom_toSpec'`: copies of ZInQ.Contrib.MulEtale.FibreMaps.fibre_eqToHom_fiberι /
  fibre_eqToHom_toSpec (ZInQKernel/Contrib/MulEtale/FibreMaps.lean:142-148, :151-157 at fbe27312a), over a general base.
- `fiberHom_iota_eq {S : Scheme.{0}} (A : FEC S) (a : O) (s : S) : fiberHom (A.iota a) A.F.hom s =
  (eqToIso (congrArg (fun p : A.F.left ⟶ S => p.fiber s) (A.iota_over a))).hom ≫
  (A.pullback (S.fromSpecResidueField s)).iota a`. Its proof adapts the calc of
  ZInQKernel/Contrib/MulEtale/Direct/FibreMultiplication.lean:28-54 at fbe27312a.
- `etale_iota_natCast {S : Scheme.{0}} (A : FEC S) (n : ℕ) (hn : ∀ x : S, IsUnit ((n : ℕ) : S.residueField x)) :
  AlgebraicGeometry.Etale (A.iota (n : O))` (fibre detector etale_of_smooth_structural_and_etale_fibers).
- `isFinite_iota_of_etale {S} (A : FEC S) (a : O) [AlgebraicGeometry.Etale (A.iota a)] : IsFinite (A.iota a)`.
  Its proof adapts ZInQKernel/Contrib/CloudB3W16Torsion/NativeBridges.lean:70-84 at fbe27312a.
- `milneProp207_of_isUnit (n : ℕ) (hn : IsUnit ((n : ℕ) : Y3RouteA.Z30)) : MilneProp207 n`.
- `theorem Y3Buzzard.milneProp207At3_proof : MilneProp207 3` and
  `theorem Y3Buzzard.milneProp207At5_proof : MilneProp207 5`.
- Item 2 route (d) closed directly; the Zariski-local fallback was not needed.

ZeroHomRed.lean (namespace Y3Buzzard.MilneDischarge)
- `def ZeroPreservingIsHomLNRed : Prop := ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] [AlgebraicGeometry.IsReduced S]
  (A A' : FEC S) (f : A.F ⟶ A'.F), letI := A.grp; letI := A'.grp;
  (MonObj.one : 𝟙_ (Over S) ⟶ A.F) ≫ f = MonObj.one → IsMonHom f`.
- `zeroPreservingIsHomLNRed_of (h : ZeroPreservingIsHomLN) : ZeroPreservingIsHomLNRed`.
- `geometricallyReduced_of_smooth' {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] : GeometricallyReduced f`
  (fibres reduced by R1UnivRigid.isReduced_of_smooth).
- `isReduced_tensor_left [IsLocallyNoetherian S] [AlgebraicGeometry.IsReduced S] (A : FEC S) :
  AlgebraicGeometry.IsReduced (A.F ⊗ A.F).left`.
- `zeroPreservingIsHomLNRed_proof : ZeroPreservingIsHomLNRed`: hom_ext_pts on the reduced (A.F ⊗ A.F).left. At
  each field point, field rigidity MulRigidity.isMonHom_of_geometricallyIntegral is applied to
  `(Over.pullback y).map f`, with Mathlib's functor-image group laws. The μ equation is pulled back as at
  FrobChain/Rigidity.lean:184-192 and transported with map_left_fst through `pullback.lift t (𝟙 _) _`.
  This is Milne Cor. 20.2(a) only for FECs (abelian schemes of relative dimension 2 with a ring homomorphism from O)
  over reduced locally noetherian bases.
- `thetaOf_isMonHom_red` (copy of ActionMulCompat.lean:269-272 at fbe27312a, with
  [AlgebraicGeometry.IsReduced S] in place of hB4).
- `def ActionMulCompatLNR : Prop` (ActionMulCompatLN with `AlgebraicGeometry.IsReduced M.X.left →` after
  `IsLocallyNoetherian M.X.left →`). Also `actionMulCompatLNR_of (h : ActionMulCompatLN) : ActionMulCompatLNR`,
  and `actionMulCompatLNR : ActionMulCompatLNR`, a copy of ActionMulCompat.lean:486-493 at fbe27312a with hB4
  dropped, ActionMulCompatLNR in place of ActionMulCompatLN, and thetaOf_isMonHom_red.
- `isReduced_X35 (hB1 : BuzzardThm21Cor23V15') (hB25 : BuzzardFrameRepTorsor 5) (hB23 : BuzzardFrameRepNS 3)
  (hT5 : TorsionRep 5) : AlgebraicGeometry.IsReduced (moduli35 (moduli5 hB1 hB25) hB23).X.left`.

PacketRed.lean
- `def Y3Buzzard.MilneDischarge.y3Packet_of_parts_z30_fsa_red ... : Y3Packet`: a copy of
  SmoothNormal/ChainFSA.lean:82-112 at fbe27312a. It drops hmul, and :93 uses
  `actionMulCompatLNR M Q hLN (isReduced_X35 hB1 hB25 hB23 hT5)`.

RigidityRed.lean
- `Y3Buzzard.MilneDischarge.serreRigidityFibreZ30_of_leaves_red (hthree : ThreeAdicStmt) (hBz : BuzzardLemma22Full5)
  (hMl : MilneThm125Pts) (hR : MilneRem84) (hZ : ZeroPreservingIsHomLNRed) : SerreRigidityFibreZ30`. It copies
  SerreRigidityZ30/Rigidity.lean:141-196 at fbe27312a with hZ's type changed and one added line,
  `haveI : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of k)) := inferInstance`, before the use of hZ.
- `Y3Buzzard.MilneDischarge.serreRigidityFibreZ30_of_leaves_of_red`, with exactly the type of
  serreRigidityFibreZ30_of_leaves, in one line.

Thm125.lean
- `Y3Buzzard.MilneDischarge.eq_of_eq_on_primary_torsion {k : Type} [Field k] [IsAlgClosed k] (B : PkgI3.AbVar k)
  {l : ℕ} (hl : l.Prime) (hlk : (l : k) ≠ 0) (f g : B.X ⟶ B.X) [IsMonHom f] [IsMonHom g]
  (hfg : ∀ n (x : ZInQ.HeightSplit.algPt k k ⟶ B.X), x ^ (l ^ n) = 1 → x ≫ f = x ≫ g) : f = g`.
  The proof sets h := f * g⁻¹. Every l-power torsion point lifts to AVGlue.kerOver h, so
  SZRaynaud.surjective_closedGroup_of_primary_torsion makes (kerι h).left surjective. A surjective closed
  immersion into the reduced B.X is an iso, and kerι_comp gives h = 1. (`set_option
  backward.isDefEq.respectTransparency false in`, as at AbelianTorsionDominance.lean:121.)
- `Y3Buzzard.MilneDischarge.algPtSelfIso (k) : algPt k k ≅ Over.mk (𝟙 (Spec (CommRingCat.of k)))`, a copy of the
  private algPtUnitIso (SZThm33/AbelianTorsionDominance.lean:103-104 at fbe27312a), with Over.mk (𝟙 _) in place of 𝟙_.
- `theorem Y3Buzzard.milneThm125Pts_proof : MilneThm125Pts` (the above on fecAbVar A).

Assembly.lean (namespace Y3Buzzard)
- `y3FullThreeRepZ30_of_printed_raynaud_red_ml (hL : XDV15.BuzzardXDV15Lit) (hBz : BuzzardLemma22Full5)
  (hMl : MilneThm125Pts) (hE : SmoothNormal.EGAIV17_5_7) (hRay : SmoothNormal.RaynaudLNM119Normal) :
  Y3RouteA.Y3FullThreeRepZ30`. It is y3FullThreeRepZ30_of_packet applied to y3Packet_of_parts_z30_fsa_red, with
  the arguments in exactly the order the brief lists. The tree agreed with that list; nothing differed.
- `y3FullThreeRepZ30_of_printed_raynaud_red (hL) (hBz) (hE) (hRay) : Y3RouteA.Y3FullThreeRepZ30 :=
  y3FullThreeRepZ30_of_printed_raynaud_red_ml hL hBz milneThm125Pts_proof hE hRay`.

Axioms (scratch/y3-milne-discharge/axioms.md): all 29 public declarations of the nine files are printed, and each gives [propext, Classical.choice, Quot.sound]; the two private lemmas of Prop207.lean are covered through fiberHom_iota_eq.
The advisory scan (scripts/one_proof/sandbox/scan_contrib.py) reports 0 hits in all nine files. It flags the
scratch files as outside the automatic check's scope; a fold-only PR would carry just the Lean files.

## Discharge check

Run once after `lake build +ZInQKernel.OneProof.Main +ZInQKernel.OneProof.Discharges` and the new modules
(scratch/y3-milne-discharge/Discharges.lean). Base summary: 30 open, 22278 theorems checked, 323 discharge one.
There are four new DISCHARGES lines, each assuming nothing. The existing line for milneZeroPreservingHomLN still assumes
Y3Buzzard.ZeroPreservingIsHom, so it is not a discharge; the evidence for that row is the assemblies' signatures.

```
DISCHARGES [OpenResearchLeaves83.milneProp207At3] by Y3Buzzard.milneProp207At3_proof
  still assumes: []
  axioms: [propext, Classical.choice, Quot.sound]
DISCHARGES [OpenResearchLeaves83.milneProp207At5] by Y3Buzzard.milneProp207At5_proof
  still assumes: []
  axioms: [propext, Classical.choice, Quot.sound]
DISCHARGES [OpenResearchLeaves83.milneTorsionCount] by Y3Buzzard.milneRem84_proof
  still assumes: []
  axioms: [propext, Classical.choice, Quot.sound]
DISCHARGES [OpenResearchLeaves83.milneThm125Pts] by Y3Buzzard.milneThm125Pts_proof
  still assumes: []
  axioms: [propext, Classical.choice, Quot.sound]
DISCHARGES [OpenResearchLeaves83.milneZeroPreservingHomLN] by Y3Buzzard.zeroPreservingIsHomLN_of
  still assumes: [Y3Buzzard.ZeroPreservingIsHom]
  axioms: [propext, Classical.choice, Quot.sound]
#discharges: 30 open hypotheses, 22314 theorems checked, 327 discharge one
```


## The non-reduced case of the fourth row (open, unused)

`Y3Buzzard.ZeroPreservingIsHomLN` itself (any locally noetherian base, possibly non-reduced) stays unproved. It
blocks nothing in Lean once y3Packet_of_parts_z30_fsa_red and serreRigidityFibreZ30_of_leaves_red exist. In-tree
reduction: Cor. 6.4 for endomorphisms follows from RigidityLemma (GIT Prop. 6.1;
ZInQKernel/Contrib/OneProof/MumfordRigidity.lean:65, via isMonHom_of_rigidity, :291). It also follows from
PushforwardStructureSheaf (EGA III 7.8.6; MumfordRigidity.lean:330, via isMonHom_of_pushforward, :511). Neither Prop is a row.
The two-object form of the row is not in the tree. It would follow from the endomorphism form applied to
(a, a') ↦ (a, f a) on A.F ⊗ A'.F (a sketch, not in the tree).

## What remains (for this lane)

| item | tier | reduces to |
|---|---|---|
| ZeroPreservingIsHomLN over non-reduced bases (unused after the reroute) | [large] | Mumford, Geometric Invariant Theory, Prop. 6.1 / Cor. 6.4 (numbers UNVERIFIED), or EGA III 7.8.6 (UNVERIFIED); stated, unproved, at MumfordRigidity.lean:65, :330 |
| the fold itself (autofold of four rows + hand reroute of TailZ111.lean:186 + reviews retirement) | [cheap extraction] | none (bookkeeping) |
| the four rows that stay (buzzardXDV15Lit, buzzardLemma22Full5, egaIV1757SmoothNormal, raynaudLNM119Normal) | not this lane | Buzzard, Duke Math. J. 87 (1997), Thm 2.1, Cor. 2.3, Lemma 2.2; EGA IV (17.5.7); Raynaud, LNM 119 (1970), Ch. XI p. 159 (all as recorded in reviews.tsv) |

## Known issues

- Milne's printed proof of Cor. 20.2(a) applies Prop. 20.1, stated for a connected base (the skeptic lens's MAJOR,
  docs/research/y3-adversarial-readings.md:17). This run proves only the reduced locally noetherian case for
  FECs, which avoids that issue on the frozenTarget route after the reroute. The fidelity argument of
  buzzardXDV15Lit still cites the printed Cor. 20.2(a) over any base (docstring of LevelFibreLit,
  ZInQKernel/Contrib/OneProof/BuzzardXDV15/Leaf.lean:177-184). Cor. 20.2(a) therefore remains relied on there.
- The proof of milneThm125Pts_proof does not use Milne's Thm 12.5. It uses the tree's density of prime-power
  torsion (SZRaynaud.surjective_closedGroup_of_primary_torsion). The kind dispute about that row (kinds.tsv:19 vs
  its docstring) is moot once it leaves; this run changes no rating.
- Inherited (unchanged): the Milne locators at tex 1784-1788 do not state the normalized-newform and Hecke claims.
  Jetchev-Kane (arXiv v1) prints neither the Hecke, Atkin-Lehner nor Frobenius compatibilities; the lead's split
  ruling stands. Ribet 1990 Prop. 3.3 / Rem. 3.5 are not to be cited as sources (Prop. 3.6 is the citable
  converse). The four Milne LEAF ratings rest on the AI reading of the retyped 2022 edition; the comparison with
  the 1986 printing is pending; whether the 1986 volume counts as refereed is UNVERIFIED.
- Build note: in this worktree the first build rebuilt upstream modules (stale traces); not a source issue.

## Manuscript check

This run formalizes no manuscript step and relies on none. No rows.
