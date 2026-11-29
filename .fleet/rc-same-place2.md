# rc-same-place2 (SP2a)

**None yet.** No frozen field, GLUE row or hypothesis of `GoodRowWire.oddStagedOfSamePlace` is retired. The hRC GLUE
row (`docs/one-proof/OPEN.md`, section hRC) and `PreLeaves.odd_staged` are unchanged.

No error verdict.

Main result, with a scoped stop. Items 1–5 and 7 are complete; D5 stopped (stop rule 1); item 8 is open.
* **X**: `stageX s hN hB i` = `coarseFibre` at `ResidueAt (StageKummer.place s i)`. Its points are the supersingular
  pair classes, with `ss = univ`. X.T is the moduli Hecke sum through chosen separable seams (multiplicities kept,
  0 off range). X.W is σ_Q through the chosen separable seam at `Quot.out`. X.frobenius is the Frobenius twist.
* **point_frob**: proved (`point_frob`), with no GLUE or ELLIOT input.
* **SamePlaceData**: `stageSamePlace s hN hB i hW J O : StageSamePlace s hN hB (stageX s hN hB i) i`. point is SP1's.
  point_W is the hypothesis `hW : ModelGeneric7.PointW (X := X i)`, still open (the point_W assembly).
  frobenius_sq comes from J (GLUE) and O (ELLIOT).
* **D8**: `sourceResidue_iff`. **D9 ingredient 3**: `isAlgClosure_residueAt`.
* **D5, scoped stop**: proved in every characteristic are the char-free ext, the translation group law, the
  seam/translation compatibility and Artin + degree. So two separable seams with one kernel differ by a
  function-field automorphism σ (`exists_algEquiv_sepSeam_points`). N34 (an automorphism fixing the origin place
  is a variable change) is missing, so the D5 core, `sigmaAt_eq_of_sepSeam` and item 8 are open; the exact Prop
  is in the report.

What compiles: RC/SamePlace/{ResidueAt, HeckeT, CoarseFibre, PointFrob, Assembly, CMResidue, AlgClosure,
SeamUnique}.lean and item 1's six rebuilt modules. There is no sorry and no axiom declaration; the axioms are only
propext, Classical.choice and Quot.sound.

What remains: N34 (pole spaces `L(2O)`, `L(3O)` in `Affine.FunctionField`, then
`CMHeight62Full.exists_variableChange_of_poleSpaces`); then the D5 core, the point_W assembly and rc-same-place3's
piece 4 are cheap. Also open: piece 5 and D7 (rc-same-place3); the D9 bridge (an SP2 follow-up after the hCM lane's
surjectivity); O (ELLIOT); J (GLUE).

Report: docs/research/rc-same-place2.md. Results log: scratch/rc-same-place2/log.md. Report commit: 034e84155;
this note is the final commit on top of it.
