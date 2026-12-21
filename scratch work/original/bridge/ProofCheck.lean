import ZInQBridge

/-!
Run from `bridge/` with `lake env lean ProofCheck.lean`, after `lake build`. Each `example` checks that a theorem of
the bridge has the type of a kernel statement, or leads from one kernel statement to another, and each
`#print axioms` line should end with `[propext, Classical.choice, Quot.sound]`.
-/

-- The conclusion with no hypotheses, both by name and with the target expanded.
example : ZInQ.Bridge.RootNumberNegOneCurves := ZInQ.Bridge.rootNumberNegOneCurves
example : ZInQ.Headline := ZInQ.Bridge.headline
example : ∃ n : ℕ, ∃ P : MvPolynomial (Fin (n + 1)) ℤ, ∀ q : ℚ,
    (∃ w : Fin n → ℚ, MvPolynomial.eval₂ (Int.castRingHom ℚ) (Fin.cons q w) P = 0) ↔
      ∃ z : ℤ, (z : ℚ) = q := ZInQ.Bridge.headline

#print axioms ZInQ.Bridge.RootNumber.lp_curve_eq_twist
#print axioms ZInQ.Bridge.RootNumber.exists_twist_completion
#print axioms ZInQ.Bridge.RootNumber.sign_eq_of_eulerFactors_eq
#print axioms ZInQ.Bridge.RootNumber.sign_curve_eq
#print axioms ZInQ.Bridge.RootNumber.functionalEquation_neg_of_rank_one
#print axioms ZInQ.Bridge.RootNumber.rank_curve_959
#print axioms ZInQ.Bridge.RootNumber.rank_curve_1139
#print axioms ZInQ.Bridge.rootNumberNegOneCurves
#print axioms ZInQ.Bridge.headline

-- Reject any new axioms, including sorryAx. Check the type itself before reducing definitions.
open Lean Elab Command in
run_cmd liftCoreM do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (decl, target) in [(``ZInQ.Bridge.headline, ``ZInQ.Headline),
      (``ZInQ.Bridge.rootNumberNegOneCurves, ``ZInQ.Bridge.RootNumberNegOneCurves)] do
    let some (.thmInfo info) := (← getEnv).find? decl | throwError "Expected a theorem named {decl}"
    unless info.type == mkConst target do
      throwError "Unexpected type for {decl}: {info.type}"
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"

-- Theorem 5.3 of the manuscript, the kernel's `hRC`.
example : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine :=
  ZInQ.Bridge.restrictedConverseGenuine

-- The height bound with an existential constant, in the kernel's two forms.
example : ZInQ.LogContactMin := ZInQ.Bridge.logContactMin
example : ZInQ.SixContactMinExists := ZInQ.Bridge.sixContactMinExists

-- Classical abc, the hypothesis of the kernel's derivation of the height bounds.
example : ZInQ.BhargavaBurungale.ClassicalABC := ZInQ.Bridge.classicalABC

-- Pole completeness, the second hypothesis of the kernel's main theorem, from the input of Lemma 5.4.
example (hCT : ZInQ.Manuscript.PoleS12.CasselsTateSquareCurves) : ZInQ.PoleCompleteness :=
  ZInQ.Bridge.poleCompleteness_of_casselsTateSquare hCT

-- The headline, with the input of Lemma 5.4 as its one hypothesis, in the kernel's two forms of that input.
example (hCT : ZInQ.Manuscript.PoleS12.CasselsTateSquareCurves) : ZInQ.Headline :=
  ZInQ.Bridge.headline_of_casselsTateSquare hCT
example (hCT : ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic) : ZInQ.Headline :=
  ZInQ.Bridge.headline_of_casselsIV hCT

-- The headline from a weaker hypothesis: `L(E_ℓ, 1) = 0` at the curves of Lemma 5.4. The input of Lemma 5.4 gives
-- that hypothesis, and so does the statement that the functional equation of `L(E_ℓ, s)` has sign `−1`.
example (hV : ZInQ.Bridge.VanishingAtOneCurves) : ZInQ.Headline :=
  ZInQ.Bridge.headline_of_vanishing hV
example (hCT : ZInQ.Manuscript.PoleS12.CasselsTateSquareCurves) : ZInQ.Bridge.VanishingAtOneCurves :=
  ZInQ.Bridge.vanishingAtOneCurves_of_casselsTateSquare hCT
example (hW : ZInQ.Bridge.RootNumberNegOneCurves) : ZInQ.Bridge.VanishingAtOneCurves :=
  ZInQ.Bridge.vanishingAtOneCurves_of_rootNumber hW
example (hW : ZInQ.Bridge.RootNumberNegOneCurves) : ZInQ.Headline :=
  ZInQ.Bridge.headline_of_rootNumber hW

-- The kernel's own step, compiled here: the headline from a height bound with any constant and pole completeness.
example (hH : ZInQ.SixContactMinExists) (hPC : ZInQ.PoleCompleteness) : ZInQ.Headline :=
  ZInQ.headline_of_sixContactMinExists_poleCompleteness hH hPC

#print axioms ZInQ.Bridge.restrictedConverseGenuine
#print axioms ZInQ.Bridge.finite_sha
#print axioms ZInQ.Bridge.fg_point_rat
#print axioms ZInQ.Bridge.finrank_eq_one_of_selmerCorankOne
#print axioms ZInQ.Bridge.analyticRankOne_of_rank_eq_one
#print axioms ZInQ.Bridge.logContactMin
#print axioms ZInQ.Bridge.sixContactMinExists
#print axioms ZInQ.Bridge.classicalABC
#print axioms ZInQ.Bridge.crm_of_casselsTateSquare
#print axioms ZInQ.Bridge.poleCompleteness_of_casselsTateSquare
#print axioms ZInQ.headline_of_sixContactMinExists_poleCompleteness
#print axioms ZInQ.Bridge.headline_of_casselsTateSquare
#print axioms ZInQ.Bridge.headline_of_casselsIV
#print axioms ZInQ.Bridge.exists_not_isOfFinAddOrder_of_vanishesAtOne
#print axioms ZInQ.Bridge.vanishingAtOneCurves_of_casselsTateSquare
#print axioms ZInQ.Bridge.vanishingAtOneCurves_of_rootNumber
#print axioms ZInQ.Bridge.headline_of_vanishing
#print axioms ZInQ.Bridge.headline_of_rootNumber

/-- Every constant that the constants of `todo` depend on: through types, bodies of definitions and proofs of
theorems. -/
partial def proofClosure (env : Lean.Environment) (todo : List Lean.Name) (seen : Lean.NameSet) : Lean.NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then proofClosure env rest seen else
    match env.find? n with
    | none => proofClosure env rest (seen.insert n)
    | some ci =>
      let body := match ci with
        | .defnInfo v => v.value.getUsedConstants
        | .thmInfo v => v.value.getUsedConstants
        | .opaqueInfo v => v.value.getUsedConstants
        | .inductInfo v => v.ctors.toArray
        | .ctorInfo v => #[v.induct]
        | .recInfo v => v.all.toArray
        | _ => #[]
      proofClosure env ((ci.type.getUsedConstants ++ body).toList ++ rest) (seen.insert n)

-- Which theorems the proof of the headline depends on. Expected: OpenAI's abc theorem and finiteness of the
-- Tate–Shafarevich group `true`, OpenAI's Birch–Swinnerton-Dyer theorem and the bridge's Theorem 5.3 `false`, the
-- kernel's Szemerédi theorem in the primes (from the vendored Green–Tao proof) `true`.
open Lean Elab Command in
run_cmd liftCoreM do
  let closure := proofClosure (← getEnv) [``ZInQ.Bridge.headline_of_casselsTateSquare] {}
  logInfo m!"the proof of headline_of_casselsTateSquare depends on {closure.size} constants"
  for n in [``OAI.NumberTheory.ABC.abc.variants.lt_constant_mul, ``OAI.NumberTheory.ShaFiniteness.main,
      ``OAI.NumberTheory.BSD.RADCOM.main, ``ZInQ.Bridge.restrictedConverseGenuine, ``ZInQ.greenTaoDense] do
    logInfo m!"it depends on {n}: {closure.contains n}"

-- The same for the headline from the zeros of `L(E_ℓ, s)` at `s = 1`. Expected: OpenAI's abc theorem `true`; OpenAI's
-- theorem on the rank `true` in both forms (`main` for the `L`-function, `independent` for the point); OpenAI's
-- modularity theorem `true` (it identifies OpenAI's `L`-function with Mathlib's `L`-series); the bridge's Theorem 5.3
-- and its finiteness of the Tate–Shafarevich group `false`; the kernel's Szemerédi theorem in the primes `true`.
open Lean Elab Command in
run_cmd liftCoreM do
  let closure := proofClosure (← getEnv) [``ZInQ.Bridge.headline_of_vanishing] {}
  logInfo m!"the proof of headline_of_vanishing depends on {closure.size} constants"
  for n in [``OAI.NumberTheory.ABC.abc.variants.lt_constant_mul, ``OAI.NumberTheory.BSD.RADCOM.main,
      ``OAI.NumberTheory.BSD.RADCOM.independent, ``OAI.NumberTheory.RankCircuits.LT.modularity,
      ``OAI.NumberTheory.ShaFiniteness.main, ``ZInQ.Bridge.finite_sha, ``ZInQ.Bridge.restrictedConverseGenuine,
      ``ZInQ.greenTaoDense] do
    logInfo m!"it depends on {n}: {closure.contains n}"

-- Check that the final proof follows the root-number route and uses neither conditional headline.
open Lean Elab Command in
run_cmd liftCoreM do
  let deps := proofClosure (← getEnv) [``ZInQ.Bridge.headline] {}
  logInfo m!"the proof of headline depends on {deps.size} constants"
  for n in [``OAI.NumberTheory.ABC.abc.variants.lt_constant_mul, ``OAI.NumberTheory.BSD.RADCOM.main,
      ``OAI.NumberTheory.BSD.RADCOM.independent, ``OAI.NumberTheory.RankCircuits.LT.modularity,
      ``OAI.NumberTheory.RankCircuits.XL.Modularity.completion, ``OAI.NumberTheory.EllipticRank.upper,
      ``ZInQ.Manuscript.PoleS12.dimThreeCount, ``ZInQ.greenTaoDense, ``OAI.NumberTheory.ShaFiniteness.main,
      ``ZInQ.Bridge.finite_sha, ``ZInQ.Bridge.restrictedConverseGenuine] do
    logInfo m!"it depends on {n}: {deps.contains n}"
  for n in [``ZInQ.Bridge.rootNumberNegOneCurves, ``ZInQ.Bridge.headline_of_rootNumber,
      ``ZInQ.Bridge.RootNumber.rank_curve_959, ``ZInQ.Bridge.RootNumber.rank_curve_1139,
      ``ZInQ.Bridge.RootNumber.exists_twist_completion, ``ZInQ.Bridge.RootNumber.sign_eq_of_eulerFactors_eq,
      ``ZInQ.Bridge.sixContactMinExists, ``ZInQ.Bridge.poleCompleteness_of_vanishing] do
    unless deps.contains n do throwError "Missing proof dependency {n}"
  for n in [``ZInQ.Bridge.headline_of_casselsIV, ``ZInQ.Bridge.headline_of_casselsTateSquare,
      ``ZInQ.Manuscript.PoleS12.CasselsTateSquareCurves,
      ``ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic] do
    if deps.contains n then throwError "Unexpected proof dependency {n}"
