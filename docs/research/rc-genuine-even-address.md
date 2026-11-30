# The address input in the form of Appendix G.4, add-only beside RCLeaves

- Retired: none yet. Nothing is retired: RCLeaves, PostLeaves and every field are unchanged, hRC stays one row of frozenTarget, and there is no fold.
- Error verdicts: none.
- Main result: the module ZInQKernel/Contrib/OneProof/RC/GenuineEvenAddress/Receiver.lean builds with the brief's statements unchanged (PostLeavesGenuineEven, PostLeavesGenuineEven.toPostLeaves, RCLeavesGenuineEven, RCLeavesGenuineEven.toRCLeaves, restrictedConverseGenuine_of_genuineEvenLeaves). Leaves.lean, the 23 modules of RC/EvenReading/DensityLeaf.lean's closure that Leaves.lean's closure lacks, and the new module all compile at base 98aa9549b. The three new theorems and defs use propext, Classical.choice and Quot.sound only.
- Departure 8 (docs/research/appendix-plan-1128.md:54 at 318f0fea3): the faithful form can now be supplied add-only. PostLeavesGenuineEven, RCLeavesGenuineEven and restrictedConverseGenuine_of_genuineEvenLeaves take it, and the bridge runs through PostLeavesGenuineEven.toPostLeaves. So a discharge of RCLeaves may supply the address input in Appendix G.4's form. The converse AddressDensityLeaf W → AddressDensityLeafGenuineEven W stays blocked by O1-O3, and PostLeaves.address keeps its ELLIOT-clause form.

## For the lead's landing

The landing is one new module. It is additive: there is no count change, no records row (no row of docs/one-proof/ names an RCLeaves field) and no edit to an existing file. The module imports RC/Wiring/Leaves.lean and RC/EvenReading/DensityLeaf.lean only, and does not import ZInQKernel.OneProof.Main. If the landing adds the module to ZInQKernel/Contrib/AllContrib.lean, as additive landings do, 20 of the 23 modules of item 2 enter AllContrib's closure for the first time. All five names are in namespace ZInQ.Manuscript.RC.Wiring.

## Statements (ZInQKernel/Contrib/OneProof/RC/GenuineEvenAddress/Receiver.lean at the lane's final commit)

- `structure PostLeavesGenuineEven {ℓ : ℕ} (W : WData ℓ) : Prop` (:39). This is a variant of PostLeaves (RC/Wiring/Leaves.lean:386). Its fields, in order:
  - `companion : CompanionLeaf W`
  - `address_genuine_even : ¬ W.OddEmptyUnit → ZInQ.Manuscript.RC.EvenReading.AddressDensityLeafGenuineEven W`
  - `calibration : CalibrationInputsH W.toRCData`
  - `common_coordinate : CommonCoordinateInputsNF W.toRCData`
  - `prim_regular : PrimRegularityInputsHPK W.toRCData`
  - `clearing_model : ClearingInputsG3Q2 W.toRCData`
  - `base_zero : BaseZeroLeafInputsText W.toRCData`
- `theorem PostLeavesGenuineEven.toPostLeaves {ℓ : ℕ} {W : WData ℓ} (q : PostLeavesGenuineEven W) : PostLeaves W` (:70). Its address is `fun hU => addressDensityLeaf_of_genuineEven q.companion hU (q.address_genuine_even hU)`.
- `structure RCLeavesGenuineEven` (:84), a Type and a variant of RCLeaves (RC/Wiring/Leaves.lean:577). Its fields hlPrint, shimuraEmbeddings, carayolEulerFactors, faltingsRigidity, data and pre are copied from RCLeaves with their types. Its last field is `post : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h → ∀ δ : ℤ, IsLeast (data ℓ h).depthSet δ → PostLeavesGenuineEven ((data ℓ h).withChoices h δ)`.
- `def RCLeavesGenuineEven.toRCLeaves (L : RCLeavesGenuineEven) : RCLeaves` (:108). It copies every field and maps post through toPostLeaves.
- `theorem restrictedConverseGenuine_of_genuineEvenLeaves (P : Prints) (L : RCLeavesGenuineEven) : RestrictedConverseGenuine` (:119), equal to `restrictedConverseGenuine_of_leaves P L.toRCLeaves`.

## Builds (each under the throttle, one Lean process at a time)

- (1) `lake build ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves`: `Build completed successfully (11553 jobs).` The first attempt was stopped by the session's 10-minute background limit. The restart reused the modules that had already finished.
- (2) Each of the 23 modules has its own `lake build`. Every one ends in `Build completed successfully` (jobs): AppE.Assembly (10656), AppE.Galois (9467), AppE.Linear (9465), AppE.Phase (9464), AppE.Ramsey (9466), AppE.Rational (9468), Even.EvenPhase (9463), EvenReading.DensityLeaf (10918), EvenReading.Leaf (10917), EvenReading.Normalization (9485), EvenReading.Source (10686), GlueSweep.AnaForward (10635), GlueSweep.AnaNonvanishing (9758), GlueSweep.EvenLowerBound (10648), HalfIntegral.Cusps (2580), HalfIntegral.Fourier (3504), HalfIntegral.Multiplier (3724), HalfIntegral.ThetaGauss (3365), HalfIntegral.ThetaNonvanishing (3237), HalfIntegral.ThetaPoisson (3624), HalfIntegral.Translation (3506), HalfIntegral.Twist (9475), PrintsAnalytic.Waldspurger (9429). All names have the prefix ZInQKernel.Contrib.OneProof.RC. Setup printed the brief's list.
- (3) `lake build ZInQKernel.Contrib.OneProof.RC.GenuineEvenAddress.Receiver`: `✔ [11577/11577] Built ZInQKernel.Contrib.OneProof.RC.GenuineEvenAddress.Receiver (5.4s)`, then `Build completed successfully (11577 jobs).` The new module raises no warning.

Axioms, from `lake env lean scratch/rc-genuine-even-address/Discharges.lean`:
```
'ZInQ.Manuscript.RC.Wiring.PostLeavesGenuineEven.toPostLeaves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ZInQ.Manuscript.RC.Wiring.RCLeavesGenuineEven.toRCLeaves' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZInQ.Manuscript.RC.Wiring.restrictedConverseGenuine_of_genuineEvenLeaves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
No #discharges was run. RCLeavesGenuineEven is a Type, and #discharges peels only non-dependent Prop hypotheses (ZInQKernel/OneProof/Discharges.lean:112-118), so no theorem here can match hRC.

## What remains

| item | tier | reduces to |
|---|---|---|
| (1) The source part (the type-check lane's c06b). genuineEvenSource_for_labels (RC/EvenReading/DensityLeaf.lean:30) builds a GenuineEvenSource from WaldspurgerNonvanishing, WaldspurgerCor2 and RamseyAlgebraicModel (RC/PrintsAnalytic/Waldspurger.lean:169, :137; RC/AppE/Ramsey.lean:62). It also uses BCDT (Prints.bcdt), HasseConvergence (proved, RCLeaves.hasse), 0 < ℓ, CompanionLeaf, the branch and LstarNormalized (proved, lstarNormalized_of_instance). The three prints are new: they are not fields of Prints or RCLeaves and not frozenTarget rows. Departures 2-4 of the plan (docs/research/appendix-plan-1128.md:48-50 at 318f0fea3) record what each one bundles. | [large] | Waldspurger, J. Math. Pures Appl. 60 (1981), Corollaire 2 and Prop. 18; Ramsey, Ann. Inst. Fourier 56 (2006), Def. 3.1 and Thm. 4.2 (all UNVERIFIED). WaldspurgerCor2's statement was taken from Purkait, arXiv:1208.4329, Cor. 5.2, an unrefereed preprint, so it is not LEAF until it is checked against Waldspurger's print. |
| (2) The converse AddressDensityLeaf W → AddressDensityLeafGenuineEven W. | not a reduction | It is blocked by O1-O3. No route exists from RCLeaves, Prints or a proved theorem. Even with the three prints, O1 remains: the density models pin their reading (GaloisDensityModel.reading, RC/AddressGenuine/Chebotarev.lean:370-371), so models for a free Rev say nothing about RevGen S G.r. O2 also remains: one fresh prime (FreshPrime, RC/AddressGenuine/Assembly.lean:215) does not give that every prime of m₁ avoids k. |
| (3) The ELLIOT parts of the faithful form: the K-split seed and the even density models, now for RevGen S G.r. Rewire item 1 of the plan (docs/research/appendix-plan-1128.md:279-283 at 318f0fea3) removes FreshPrime, EvenFilter, EvenReading and the free Rev. It adds the source (S, C, hk, G), Sold with m₁'s primes in it and k prime to it, three support inclusions, and C.Lstar = W.Lstar. The tree has two conditional reductions of KSplitSeed for a GenuineEvenSource reading: kSplitSeed_of_singleton_trace (RC/KSplitSeed/Seed.lean:165) and kSplitSeed_of_trace_at_place (RC/EvenPlace/KSplitBinding.lean:84). | [large] | The manuscript's own argument (tex 10323-10500: the trace identity at a fresh K-split prime and the two-primary torsion count), plus Chebotarev (in the tree) for the density models. These are not a single refereed theorem. |

## Known issues

- Inherited, through the copied fields (RCLeaves's newform fields and PreLeaves.odd_staged):
  - The Milne locators at tex 1784-1788 do not state the normalized-newform and Hecke claims.
  - Jetchev-Kane (arXiv v1; the journal version is unread), cited at tex 8468-8474, cites the class correspondence to Ribet 1990 Prop. 3.3. It does not print the Hecke, Atkin-Lehner or Frobenius compatibilities. The lead's ruling splits the structure: the class correspondence is GLUE, and the three compatibilities are ELLIOT, to be proved in Lean.
  - Ribet 1990 Prop. 3.6, which is proved there, is the citable converse. Ribet's Prop. 3.3 and Rem. 3.5 defer their proofs to Milne 1979, Carayol 1986 and Vigneras, so they are never cited as sources.
  - The level-N correspondence is being built in Lean in the hCM lane from Voight's maximal-level Deuring statements.
- This lane's issues:
  - Unread clauses: the faithful form carries Sold ⊆ S and the inclusion of k's primes in S, which no consumer reads. The bridge discards them (the two `_` at RC/EvenReading/DensityLeaf.lean:70).
  - Order of choices: the companion route makes it explicit. exists_companion's k avoids its base support (ZInQKernel/Contrib/CloudB3RC53/Companion/Leaf.lean:87). CompanionLeaf, however, needs k's primes in W.S (RC/Wiring/CompanionLeaf.lean:27), so W.S is enlarged after k is chosen. companionLeaf_of (Companion/Leaf.lean:116) drops the avoidance.
  - Two descriptions of k's freshness: the manuscript says "excluding the fixed odd support" (tex 2596-2597; every prime of k avoids it) and "At least one prime ramified in K is outside all the old fixed label extensions and torsion ramification" (tex 2600-2602; one fresh prime). The faithful form follows the first (m₁'s primes ⊆ Sold, Sold prime to k, RC/EvenReading/DensityLeaf.lean:61-62). The current field follows the second (FreshPrime). The first implies the second given that m₁'s primes lie in the fixed odd support, so the two descriptions are consistent, not contradictory.
  - Unrefereed source: WaldspurgerCor2's statement comes from an unrefereed preprint (see the table above).

## Manuscript check

This run proves no manuscript step. Each line compares a clause of the form with the text.

- Proposition (tex 10259-10274): k is fixed first, the transported even source is normalized at index 1 on its positive square-unit filter, there is a nonempty K-split unit seed, and the odd seed is needed only off the odd-empty-unit branch. The form follows the same shape: the source G for hk : W.kfin < 0, the filter S0Filter S 1, KSplitSeed for RevGen S G.r, and the guard ¬ W.OddEmptyUnit. Verdict: OK.
- Choice of k (tex 10276-10286, with 2595-2603). The text: "fresh ramification outside the old odd label and torsion fields" (10277-10278), the even symbol "excluding the fixed odd support" (2596-2597), and "At least one prime ramified in K is outside ..." (2600-2602). The form: m₁'s primes ⊆ Sold and Sold prime to k (RC/EvenReading/DensityLeaf.lean:61-62). The current field is FreshPrime (RC/AddressGenuine/Assembly.lean:212-215). Verdict: OK. The form follows 2596-2597, which implies 2600-2602 (Known issues).
- Transport (tex 10288-10297). The text asks for a new source for E^k of sign +1, normalized at 1, whose support contains the old support and the primes of k. The form has GenuineEvenSource (RC/EvenReading/Source.lean:52-62) with Sold ⊆ S and k's primes ⊆ S. The text also takes D prime to that support and in the square unit classes. That is the even filter, which evenFilter_of_genuineEven derives (RC/EvenReading/DensityLeaf.lean:12-17) from m₂'s primes ⊆ S. Verdict: OK.
- Waldspurger comparison and unit bound (tex 10297-10322). In the form these are GenuineEvenSource.coeff_eq (Source.lean:60-62: the coefficient ratio is the phase times r n, with r n² = L*(nk)/L*(k)) and the even reading that evenReading_of_genuineEven derives. Verdict: unverified. The coefficient identity is the source part's Waldspurger print (UNVERIFIED), and this run does not check it.
- Nonempty K-split seed (tex 10323-10500): kept as the clause KSplitSeed for RevGen S G.r and not proved here. Verdict: unverified (ELLIOT clause).
- Branch (tex 10268-10270, 10501-10505): the guard ¬ W.OddEmptyUnit on address_genuine_even, as on PostLeaves.address. Verdict: OK.

No step is used that is in neither the tex nor its citations, so nothing is ON THE SPOT.

Background only, UNVERIFIED as the tree's docstrings mark them: Waldspurger (1981), Corollaire 2 and Proposition 18 (RC/PrintsAnalytic/Waldspurger.lean:128-136, :149-168), and Ramsey (2006), Def. 3.1 and Thm. 4.2 (RC/AppE/Ramsey.lean:53-61). These are the source part's inputs, and this run leaves them outside Prints and RCLeaves.
