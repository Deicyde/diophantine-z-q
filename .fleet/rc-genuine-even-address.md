# rc-genuine-even-address

- Retired: none yet. Nothing is retired: RCLeaves, PostLeaves and every field are unchanged, hRC stays one row, and there is no fold.
- Error verdicts: none.
- Main result: ZInQKernel/Contrib/OneProof/RC/GenuineEvenAddress/Receiver.lean builds with the brief's statements unchanged: PostLeavesGenuineEven, PostLeavesGenuineEven.toPostLeaves, RCLeavesGenuineEven, RCLeavesGenuineEven.toRCLeaves and restrictedConverseGenuine_of_genuineEvenLeaves, in ZInQ.Manuscript.RC.Wiring. Leaves.lean (11553 jobs), the 23 EvenReading-closure modules (each built on its own) and the new module (11577 jobs) all build at base 98aa9549b. The axioms are propext, Classical.choice and Quot.sound only.
- Departure 8: the faithful Appendix G.4 form can now be supplied add-only, through the bridge in PostLeavesGenuineEven.toPostLeaves, so a discharge of RCLeaves may supply the address input in that form. The converse stays blocked by O1-O3, and PostLeaves.address keeps its ELLIOT-clause form.

What remains (details in docs/research/rc-genuine-even-address.md):
- The source part: WaldspurgerNonvanishing, WaldspurgerCor2 and RamseyAlgebraicModel are new prints outside Prints and are UNVERIFIED. WaldspurgerCor2's statement comes from an unrefereed preprint.
- The converse: blocked by O1-O3.
- The ELLIOT clauses inside the form: KSplitSeed and EvenDensityModels for RevGen S G.r.

Landing: one new module, additive, with no count change and no records row. Adding it to AllContrib brings 20 of the 23 modules into AllContrib's closure.

Final commit: the commit that adds this note, on top of 646984818.
