import ZInQBridge

/-!
Run from `bridge/` with `lake env lean ProofCheck.lean`, after `lake build`. Each `example` checks that a theorem of
the bridge has the type of a kernel statement, and each `#print axioms` line should end with
`[propext, Classical.choice, Quot.sound]`.
-/

-- Theorem 5.3 of the manuscript, the kernel's `hRC`.
example : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine :=
  ZInQ.Bridge.restrictedConverseGenuine

-- The height bound with an existential constant, in the kernel's two forms.
example : ZInQ.LogContactMin := ZInQ.Bridge.logContactMin
example : ZInQ.SixContactMinExists := ZInQ.Bridge.sixContactMinExists

-- Classical abc, the hypothesis of the kernel's derivation of the height bounds.
example : ZInQ.BhargavaBurungale.ClassicalABC := ZInQ.Bridge.classicalABC

#print axioms ZInQ.Bridge.restrictedConverseGenuine
#print axioms ZInQ.Bridge.finite_sha
#print axioms ZInQ.Bridge.fg_point_rat
#print axioms ZInQ.Bridge.finrank_eq_one_of_selmerCorankOne
#print axioms ZInQ.Bridge.analyticRankOne_of_rank_eq_one
#print axioms ZInQ.Bridge.logContactMin
#print axioms ZInQ.Bridge.sixContactMinExists
#print axioms ZInQ.Bridge.classicalABC
