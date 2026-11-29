# rc-same-place2 results log

Base: d8789401432c88d8f1329fc68441a0476f547e0a (Setup checks pass: branch, 3 ancestors, 10 paths, md5 d6d4a38f47e4cb4d7e23437ad6502df3)

## Build tree
Prebuilt .lake/build and lean/.lake/build copied (reflink) from the integration check tree at the same base SHA.

## Item 1 (doc fixes, R-I)
(H) report :9 "printed declaration"; build-Supersingular.txt regenerated (4 axiom lines + Build completed).
(I) Supersingular.lean:11, PointForm.lean:27 ssPoint K ell N. (J) AtkinLehner.lean:35 Cyclicity.lean:140-159.
(K) report :202-203 both sides named. (M) report :3-4 hRC GLUE row and PreLeaves.odd_staged named.
Seam half: AtkinLehner.lean:24-25 and report :206-207. GoodRowWire owners: SamePlace.lean:12, :28-29;
Assembly.lean:73; Row.lean:21-22, :57. Report :193-194. Line counts kept (git diff --numstat equal +/-).
Rebuilt OK: SamePlace.Supersingular, SamePlace.PointForm, SamePlace.AtkinLehner, GoodRowWire.SamePlace,
GoodRowWire.Row, GoodRowWire.Assembly.

## Item 2 (D1) — RC/SamePlace/ResidueAt.lean
stageNk (generic8 residueAt_natCast_ne_zero at place s i, htame), stage2k (residueAt_two_ne_zero, h₅),
stagePoint (SamePlace.point), stageFrob (frobTwistSS p), stageSigma (sigmaQSS p with stageNk, stage2k).
PerfectRing (ResidueAt v) p: found by instance search (inferInstance), Mathlib IsAlgClosed.perfectRing.
DecidableEq: open scoped Classical (as GoodRowWire.Row). Build OK; axioms propext, Classical.choice, Quot.sound.
