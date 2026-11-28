# y3-milne-discharge

- none yet (no fold in this run).
- No error verdict.
- milneTorsionCount: `Y3Buzzard.milneRem84_proof`. milneProp207At3 / milneProp207At5: `Y3Buzzard.milneProp207At3_proof` /
  `Y3Buzzard.milneProp207At5_proof`. milneThm125Pts: `Y3Buzzard.milneThm125Pts_proof`. milneZeroPreservingHomLN:
  removable by bypass through `Y3Buzzard.y3FullThreeRepZ30_of_printed_raynaud_red` (Milne Cor. 20.2(a) proved only for
  FECs, i.e. abelian schemes of relative dimension 2 with a ring homomorphism from O, over reduced locally noetherian bases).
- Main result: all five items closed. 30 -> 25 once the lead folds.

What compiles (nine new files under ZInQKernel/Contrib/OneProof/Y3MilneDischarge/, additive only, no sorry; each new
theorem's axioms are propext, Classical.choice, Quot.sound): AbVarBridge, Rem84, IotaInjective, Prop207, ZeroHomRed,
PacketRed, RigidityRed, Thm125, Assembly. `#discharges` reports 30 open, 22314 theorems checked and 327 discharge one
(base 323), with four new lines, each assuming nothing: milneTorsionCount, milneProp207At3, milneProp207At5 and milneThm125Pts.

For the fold: autofold those four rows. Then reroute the y3FullThreeRepZ30 assignment (TailZ111.lean:186) by hand
through `Y3Buzzard.y3FullThreeRepZ30_of_printed_raynaud_red hL hBz hE hRay`, which drops milneZeroPreservingHomLN.
Retire reviews.tsv:23-26 and :28 into reviews-retired.tsv, with a dated note. Fix the stale field docstrings (details in
docs/research/y3-milne-discharge.md).

What remains: ZeroPreservingIsHomLN over non-reduced bases (GIT Prop. 6.1 / EGA III 7.8.6). After the reroute nothing on the
frozenTarget route uses it; the nine-row assembly and the older bundles still do. The four rows that stay are outside this lane.

Final SHA of the work: dfa77f807 (this line is recorded in the commit after it).
