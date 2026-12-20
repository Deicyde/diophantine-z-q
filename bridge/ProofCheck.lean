import ZInQBridge

/-!
Run from `bridge/` with `lake env lean ProofCheck.lean`, after `lake build`. It checks that the bridge's theorem has
the type of the kernel's hypothesis `hRC`, and prints the axioms that the theorem and each of its steps depend on.
Every line should end with `[propext, Classical.choice, Quot.sound]`.
-/

example : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine :=
  ZInQ.Bridge.restrictedConverseGenuine

#print axioms ZInQ.Bridge.restrictedConverseGenuine
#print axioms ZInQ.Bridge.finite_sha
#print axioms ZInQ.Bridge.fg_point_rat
#print axioms ZInQ.Bridge.finrank_eq_one_of_selmerCorankOne
#print axioms ZInQ.Bridge.analyticRankOne_of_rank_eq_one
