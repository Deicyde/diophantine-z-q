# rc-same-place2 (SP2a)

**None yet.** No frozen field, GLUE row or hypothesis of `GoodRowWire.oddStagedOfSamePlace` is retired. The hRC GLUE
row (`docs/one-proof/OPEN.md`, section hRC) and `PreLeaves.odd_staged` are unchanged.

No error verdict.

Main result, with a scoped stop. Items 1–5 and 7 are complete; D5 stopped (stop rule 1); item 8 is open. Compiled: the eight new modules under RC/SamePlace/ (ResidueAt, HeckeT, CoarseFibre, PointFrob, Assembly, CMResidue, AlgClosure, SeamUnique) and item 1's six rebuilt modules, with no sorry and no axiom declaration; `#print axioms` shows only propext, Classical.choice and Quot.sound for every printed declaration.
* **X**: `stageX s hN hB i` = `coarseFibre` at `ResidueAt (StageKummer.place s i)`. Its points are the supersingular
  pair classes, with `ss = univ`. X.T is the moduli Hecke sum through chosen separable seams (multiplicities kept,
  0 off range). X.W is σ_Q through the chosen separable seam at `Quot.out`. X.frobenius is the Frobenius twist. Still open: representative independence of X.W and of X.T, seam independence of X.T (rc-same-place3, piece 4) and of X.W (the D5 core, N34).
* **point_frob**: proved (`point_frob`), with no GLUE or ELLIOT input.
* **SamePlaceData**: `stageSamePlace s hN hB i hW J O : StageSamePlace s hN hB (stageX s hN hB i) i`. point is SP1's.
  point_W is the hypothesis `hW : ModelGeneric7.PointW (X := X i)`, still open: the point_W assembly proves it from generic8's `atkinLevel_moduli_special`, generic7's `atkinLevelAlg` and `Wint` lemma, SP1's `pointForm`, φ lemma, `point` and `sigmaQ`, and this run's X and D5, so it also waits on N34.
  frobenius_sq is proved at X from J (GLUE) and O (ELLIOT); it inherits the status of both inputs, J (GLUE) and O (ELLIOT): a discharge of O alone leaves it resting on J, and a future discharge of J or O must not assume it. O.hecke, O.atkin and O.frobenius are now real claims about the moduli X.T, X.W and X.frobenius; J is a real claim about the moduli X.ss.
* **D8**: `sourceResidue_iff`. **D9 ingredient 3**: `isAlgClosure_residueAt`.
* **D5, scoped stop**: proved in every characteristic are the char-free ext, the translation group law, the
  seam/translation compatibility and Artin + degree. So two separable seams with one kernel differ by a
  function-field automorphism σ (`exists_algEquiv_sepSeam_points`). N34 (an automorphism fixing the origin place
  is a variable change) is missing, so the D5 core, `sigmaAt_eq_of_sepSeam` and item 8 are open. N34 as proposed: for every field `K` with `[DecidableEq K] [IsAlgClosed K]`, every `W : WeierstrassCurve K` with `[W.IsElliptic]` and every `σ : W.toAffine.FunctionField ≃ₐ[K] W.toAffine.FunctionField`, if `(ModelGeneric6.pointPlace W 0).restrictAlong σ.toAlgHom hσ = ModelGeneric6.pointPlace W 0`, there are `v : VariableChange K` and `h : v • W = W` with `(ModelGeneric6.pointPlace W R).restrictAlong σ.toAlgHom hσ = ModelGeneric6.pointPlace W (changePoints W W v h R)` for every `R` (`hσ := SamePlace.algEquiv_isIntegral' σ`). Print: Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., 2009, Prop. III.3.1(b) with II.2.4 (UNVERIFIED); a textbook route, not a leaf.


What remains: N34 (a bridge from the gate's origin place to Tau Ceti's place at infinity, whose pole spaces the tree computes, then
`CMHeight62Full.exists_variableChange_of_poleSpaces`); then the D5 core, the point_W assembly and rc-same-place3's
piece 4 are cheap. Also open: piece 5 and D7 (rc-same-place3); the D9 bridge (an SP2 follow-up after the hCM lane's
surjectivity); O (ELLIOT); J (GLUE).

Report: docs/research/rc-same-place2.md. Results log: scratch/rc-same-place2/log.md. Report commit: 034e84155;
this note is the final commit on top of it.
