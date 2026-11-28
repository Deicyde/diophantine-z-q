# rcleaves-scan-1128: the RCLeaves step fields against the manuscript (read-only scan)

Base: main 4cf2d1088910d977abc50cd341cc07b794ec1336. Manuscript: `diophantine_zq.tex` (11259 lines) at that commit.
Inputs (md5-checked, committed under scratch/rcleaves-scan-1128/inputs/): the roadmap desk's
appendix-plan-1128.md, the reviewer's keys.md and rc-steps.tsv. The results log is
scratch/rcleaves-scan-1128/log.md. Lean paths starting with `RC/` are under `ZInQKernel/Contrib/OneProof/`.
Direction (the owner, verbatim): "Let's make sure we are also following Elliot's original manuscript
there are still several assumptions that need to be decomposed following his appendix".

## Manuscript error (reported first)

**tex 2360–2366 and 10131–10132: the claim "seeds for every total type" is false as written.** At a negative
total type whose filter has root number −1 (half of these types: v₃(N(E_ℓ)) = 1 because the reduction at 3 is
multiplicative, so the type's class at 3 flips χ_d(−N)), every central value in the filter vanishes, so the type
has no source and no unit seed. The proof uses only the type that actually occurs (2384–2385, 10139). That type
has L_*(hk') ≠ 0, so the step is repaired by restricting to types whose filter contains a nonzero central value.
The Lean already makes this restriction (`PreparedType`, `HasReference`). Details: section "Departure 6" below and
.fleet/rcleaves-scan-1128-verdict.md.

## Main result

**Build blocker.** No `RC/` module has an olean in this worktree (the closure of `RC/Wiring/Leaves.lean` lacks
637 of 2505 oleans), and the brief forbids `lake build`. An attempt to borrow another lane's oleans through an
appended `LEAN_PATH` fails, because Lean resolves the package root in the first search-path entry (log, check c01).
So **no implication against an `RC/` declaration was type-checked**. Every route below was read in the source at
the stated line and is marked UNCHECKED. The one check that ran (c04) is an abstract restatement of the G-3
composition.

(main-result counts: see the end of the second pass)

## Plan routes, checked (item 1)

Notation: "⇒" is an implication between the leaf forms, given the other RCLeaves fields and `Prints`. All
implications are UNCHECKED (build blocker) unless marked otherwise. Statuses of hypotheses: **proved** (a theorem
at main, from `Prints` and RCLeaves fields), **Prints** (a field of `Prints`,
ZInQKernel/Contrib/CloudB3RC53/Prints.lean:74: bcdt, kolyvagin, dd, cst), **field** (another RCLeaves field),
**print-new** (a print stated in the tree but neither in `Prints`, nor an RCLeaves field, nor a row of
docs/one-proof/kinds.tsv), **data** (a constraint on `RCLeaves.data`, met by how the discharge builds the data),
**open**.

| item | declarations (file:line, all exist at the stated line unless noted) | hypotheses and status | type-check | fold direction (evidence) | new mark |
|---|---|---|---|---|---|
| G-1 `post.address` → `¬ OddEmptyUnit → AddressDensityLeafGenuineEven W` | `AddressDensityLeafGenuineEven` RC/EvenReading/DensityLeaf.lean:58; `addressDensityLeaf_of_genuineEven` :68; `genuineEvenSource_for_labels` :30; current field `AddressDensityLeaf` RC/AddressGenuine/DensityLeaf.lean:97 | bridge: `CompanionLeaf W` (field), branch (given); `freshPrime_of_support` (RC/EvenReading/Leaf.lean:18), `evenFilter_of_genuineEven` (:15), `evenReading_of_genuineEven` (Leaf.lean:93) proved | UNCHECKED | **genuine ⇒ current** (the bridge, given `companion`). **current ⇒ genuine: not derivable**. Obstructions (O1)–(O3) below. The rewire is at least as strong, and no equivalence is in reach, so the fold rule forbids it as a swap | U → **V for the bridge; refuted as an equivalent swap** |
| G-2 `pre.aux_factor` via `auxFactorInputs_of_compatible_partition` | RC/AuxInputs/Assembly.lean:161; `auxFactorInputs_of_realizations` :149; `symbolFamily_seed` :120; `prepared_hasReference` RC/AuxInputs/Source.lean:31; current `AuxFactorInputs` RC/Wiring/AuxFactor3.lean:89 | `P : SourceFamily W L` (open; `sourceFamily_of_prints` :81 builds one from print-new `WaldspurgerNonvanishing`, `WaldspurgerCor2`, `RamseyAlgebraicModel`, Prints `bcdt`, proved `HasseConvergence`, data `hcond`, and `h9 : EvenLowerBound`, proved from (3.2) by `evenLowerBound_of_evenScalar32`, RC/Even/EvenSource.lean:593); `hS : SupportSpec` proved (`preFields_of_dataSpec`); `hL : LstarTarget` proved (`lstarTarget_of_normalization`, Source.lean:23); `hReal : ∀ τ h B, BudgetRealization` **open** (recorded stop); `hpart` data | UNCHECKED | **new ⇒ current** (the theorem). **current ⇒ new: not derivable**: `AuxFactorInputs` has an arbitrary alphabet and arbitrary symbols `A`, while `BudgetRealization` asks for genuine `GaloisConstituentModel`s of `P.reading`. So the new form is stronger and adds three print-new rows. **Seeds:** the route gives seeds exactly at the τ with `HasReference W τ` (`rules_and_seed`, Assembly.lean:60, via `symbolFamily`, :91, which is 0 off `HasReference`), and `PreparedType ⇒ HasReference`. No seed at types with no nonzero reference, so the route does **not** give seeds at every total type, and departure 6 stays (it is the right restriction, see "Departure 6") | U → **V (route exists); departure 6 not removed** |
| G-3 `EvenSideLeaves` over one source family | `rc11Inputs_of_sourceFamily` RC/EvenUpperCubes/Application.lean:253; `units33a_of_sourceFamily` :180; `evenUpper33b_of_sourceFamily` :263; `withPartitionCertificate_eq` RC/AuxInputs/Assembly.lean:142; `sourceRules_of_realizations` Application.lean:143; current `EvenUpperRC11Inputs` RC/Wiring/EvenUpper3.lean:45 | `hS`, `hCW : C.Lstar = W.Lstar` (from the sketch), `hRules : SourceRules` (from `BudgetRealization` by `sourceRules_of_realizations`), `hℓ`, `ModularNewform` proved (`RCLeaves.modularNewform`, Leaves.lean:631), `HasseConvergence` proved, `EvenScalar32 (N₀ ℓ) C` from the sketch's `AppEOutputs (N₀ ℓ) C` by `evenScalar32_of_appE` (needs N₀ ℓ ≠ 0: `level_pos_of_bcdt`, Prints) | abstract shape CHECKED (log c04); `RC/` composition UNCHECKED | **The sketch's composition is refuted as written.** Both `rc11Inputs_of_sourceFamily` and `evenUpper33b_of_sourceFamily` conclude for `withPartitionCertificate W hS (symbolFamily P hS)`, not for `W`. `EvenUpperRC11Inputs` reads `W.Partitionable` only in the hypothesis of its cube clause (EvenUpper3.lean:50), so passing to `W` needs `W.Partitionable d → partitionCertificate … d`. That is the reverse of the sketch's conjunct `(∀ d, partitionCertificate … d → W.Partitionable d)`, which only `aux_factor` uses (c04: the forward inclusion alone does not suffice; equality, or the reverse inclusion, does). **Fix:** replace the conjunct by `W.Partitionable = partitionCertificate W hS (symbolFamily P hS)` (a data conjunct: the discharge defines `Partitionable` so), then use `withPartitionCertificate_eq`. **Direction:** fixed sketch ⇒ `aux_factor ∧ even_upper`. Converse not derivable (genuine source family, `BudgetRealization`, `AppEOutputs`). It replaces two rows by one stronger row, so it is outside the same-count case of the fold rule: the owner's call | U → **refuted as sketched; V with the equality conjunct** |
| E-9 pin `N₀ := N₀ ℓ` in `even_upper` | `N₀` ZInQKernel/Contrib/RC53Assist/EvenUpper/Faithful.lean:43 (= `CST.newformLevel (Ecurve ℓ)`, ZInQKernel/Contrib/CloudB3RC53/Prints/CST.lean:152); `EvenUpperRC11Inputs` EvenUpper3.lean:45–52 | none new | UNCHECKED (∃-introduction) | **pinned ⇒ current** (∃-intro with N₀ := N₀ ℓ). **current ⇒ pinned: not derivable.** At N₀ = 0, `local_sq` (EvenSource.lean:155) asks h_x h_0 to be a square in every ℚ_p, so families are constant. Then bullet 2 is a constraint on constant families only, and the cube clause becomes "every partitionable corank-zero d satisfies `unitSym d`". Neither form implies the other in general. Pinning is a strictly-not-weaker change at the same count: **forbidden by the fold rule as a swap**. It is the faithful form (tex 1836–1837, 1864–1869) | U → **V (stronger; owner's call)** |
| E-9 alt: consume `evenScalar32_of_kato_fixed` | RC/AppE32Fixed/Fixed.lean:28; `appEOutputs_of_kato_fixed` :16 | print-new `KatoZetaLeaf`; GLUE `CMjInteger` (print-new); Prints `bcdt`; `hE : AppEFromKato (N₀ ℓ) C` **open** (departure 1: one ELLIOT bundle, RC/Even/KatoBridge.lean:39) | UNCHECKED | gives `EvenScalar32 (N₀ ℓ) C ∧ Scalar32 W` (`scalar32_iff_even` makes it hold for every `L` with `L.Lstar = W.Lstar`, so bullet 2 at N₀ ℓ follows). **(Kato, CMj, AppEFromKato) ⇒ bullet 2**. Converse open (`EvenScalar32 ⇒ AppEOutputs` not in the tree). Adds two print-new rows | U → **V (route); not a fold gain** |
| E-9: `evenScalar32_of_kato_ecurve` vs bullet 2 | RC/GlueSweep/EvenKato.lean:31; blueprint section-7/proposition-7-2-even-scalar.md lists it (front matter `lean:`, proof formalized) | as the row above, at any `N ≠ 0` | UNCHECKED | its conclusion `EvenScalar32 (Ecurve ℓ) N L` is bullet 2's body verbatim (EvenUpper3.lean:48–49) at N₀ := N, given `AppEFromKato N L`. It discharges bullet 2 only modulo the open ELLIOT bundle `AppEFromKato` and two print-new rows. It is the same route as `evenScalar32_of_kato_fixed` with N free | keys.md lead → **V (shape matches); conditional on `AppEFromKato`** |
| G-4 `KSplitPacketInputs` in place of `KSplitSeed` | `kSplitSeed_of_packets` RC/KsplitHpacket/Packet.lean:147; `MatchedPacket` :94; `hpacket_of_packets` :112; `KSplitPacketInputs` not in the tree (as the plan says) | hodd, hz, hhalf, hηO (a subring `O ⊆ ℂ` with odd denominators, not containing 1/2, containing the phases and η), hlow (old unit), hint ((O.11) integrality), packets (`MatchedPacket` at each split p): all **open** (ELLIOT; plan G-5) | UNCHECKED | the sketch `KSplitPacketInputs D G → KSplitSeed W D (RevGen S G.r)` typechecks **only with `O` and `B` bound inside** (∃ O B, …), since `kSplitSeed_of_packets` is parametric in both. It is then a projection. **It concludes `KSplitSeed` at `RevGen S G.r` only**, so it can replace a conjunct of the G-1 genuine form, not of the current `AddressDensityLeaf`. There `Rev` is existential, but `KSplitSeed` is not stated over a `GenuineEvenSource`. Direction (inside G-1): packets ⇒ seed; converse not derivable | U → **V (with ∃ O B); usable only after G-1** |
| G-4: the old source at d_k | `hlow` Packet.lean:152; `EvenSource.lower` RC/AuxInputs/Source.lean:63 | — | UNCHECKED | `hlow` says ω(n) ≤ v₂ r_G(n) on the transported filter, i.e. the reference index 1 (that is, k itself) attains the minimum of v₂a − ω for the source of k's type, restricted to the indices n|k|. G.2's `EvenSource` of k's type τ_k (negative filter, reference D₀) gives only `δ ≤ v₂ r(D) − ω(D)` with δ attained at some D, not necessarily at |k|. So `hlow` follows from G.2's source **iff |k| is a minimizer** for τ_k. The text gets this from "k … in the unit filter" of the even symbol (a unit means equality to the minimum, tex 10085–10086). The tree has no theorem linking `GenuineEvenSource` (twist by k, index n) to `EvenSource W L τ_k` (index D = n|k|) | U → **refuted as stated** ("should be G.2's EvenSource" needs the extra hypothesis that |k| is a unit of that source) |
| F-2 `stage_support` | `StageSupport` RC/Wiring/StageData.lean:94; `stageSupport_withPreparedStagesSeparated` :301; `withPreparedStagesSeparated` :296 | `hS` (primes) data; `hunit : Sunit ⊆ Sexcl`, `hbase : S0 ℓ ⊆ Sunit`, `hh : primes(h_*) ⊆ Sunit` data (take Sunit := S0 ℓ ∪ primes(h_*) = the text's S', 8254–8256); `hdisj : Disjoint Sunit primes(k)`: in Branch 2 from `CompanionLeaf` (unit square at primes of 2N, coprime to h_*) **plus** S0 ℓ ⊆ primes(2N) (GLUE: 3 ∣ N by multiplicative reduction, ℓ's primes by additive reduction, tex 1763–1765; no Lean lemma found, open); in Branch 1 the data's k is free (choose it prime to Sunit) | UNCHECKED (c01 failed) | not a rewire: `stage_support` is a data constraint, and the theorem shows that data built by `withPreparedStagesSeparated` meet it by `rfl`. **A discharge, not a fold** | V |
| F-2: `withParamIndices a` vs `withPreparedStagesSeparated` | `withParamIndices` RC/SelectorTotal/Assembly.lean:62 (a second copy RC/CMScope/Selector.lean:62); `withStages` RC/Stages/Sequence.lean:18 | — | UNCHECKED | `withParamIndices a` rewrites only `jgen`, `jrc` (reading `W₀.hstar`). `withPreparedStagesSeparated` rewrites `S`, `hstar`, `prepared` and the stage fields. The fields are disjoint, so the two record updates commute when the separated support is installed first: take `W₀ := withPreparedStagesSeparated W Sunit Sexcl h_* q` and `a : ParamInputs W₀`. `ParamInputs` asks `SupportSpec W₀`, `PreparedSpec W₀` (`StageSupport.preparedSpec`, StageData.lean:112) and `hpreparedLoc`: prepared ⇒ square at primes of 2N, true because `positivePrepared Sunit` tests squares at Sunit ⊇ S0 ℓ ⊇ primes(2N) (`hlevel0`). The stage sequence q is built from the genus instance of `withParamIndices a`, so q cannot be an input of W₀: install S, h_* and `prepared` first, then `withStages` after `withParamIndices` (commuting by the same field disjointness) | U → **V by field reading (UNCHECKED)** |
| (f) `companion` | `CompanionLeaf` RC/Wiring/CompanionLeaf.lean:25; `exists_companion` ZInQKernel/Contrib/CloudB3RC53/Companion/Leaf.lean:79; `companionLeaf_of` :116 | `exists_companion`: `HoffsteinLuo` proved (`RCLeaves.hl`, Leaves.lean:639, from field `hlPrint`), `BFHTwistSign` proved (`RCLeaves.twistSign`, :650), Prints `bcdt`, `RootNumber (Ecurve ℓ) (−1)` proved (Dokchitser–Dokchitser `dd`, from Selmer corank one), S conditions data; `companionLeaf_of`: `LstarTarget` proved, `hS : primes(k) ⊆ W.S` **data** | UNCHECKED | **The tree gives a full route** (the plan does not name it): every conjunct but the support one comes from `exists_companion`, and the support conjunct is a data choice. So `companion` is discharged once `RCLeaves.data` takes `kfin` from `exists_companion` (with S ⊇ S0 ℓ ∪ primes(N) ∪ primes(D_w)) and `W.S ⊇ primes(k)`. The text's further conditions (k avoids the old odd support and the old label fields, 2596–2597, 2605–2608, 10276–10286) are not conjuncts of `CompanionLeaf`. They enter only through `FreshPrime` (address). Their G.4 lines (10282, 10292–10293, 10519–10521) are the support conjunct and the order-of-choices departure the docstring records. **Caveat (new departure 23):** the text's k is "a unit" of a separate even symbol on negative discriminants square at 2N (tex 2596–2599, 10260, 10276), and G.4 uses "the old unit condition at d_k" (10312–10314) for v₂a_new(D) ≥ ω(D). `CompanionLeaf` has no unit conjunct, and `exists_companion`'s k comes from Hoffstein–Luo nonvanishing (`genusPartner`), not from a unit of that symbol. The address leaf (`KSplitSeed`, or `hlow` in G-4) needs this condition at the same k. A discharge that takes k from `exists_companion` may therefore leave `address` unprovable for that data. The faithful route picks k as a unit of the even source of its type, which also gives L_*(k) ≠ 0 | new → **V (route in the tree; see caveat)** |

**G-1, exactly.** Disappear from the leaf: `FreshPrime W D`, `EvenFilter W D Rev`, `EvenReading W D Rev` and the
free reading `Rev` (it becomes `RevGen S G.r`). Added: `Sold`, `S : Finset ℕ`, `C : CentralNormalization (Ecurve ℓ)`,
`hk : W.kfin < 0`, `G : GenuineEvenSource C hk S`, and the conjuncts `∀ p, p.Prime → p ∣ D.m₁ → p ∈ Sold`,
`∀ p ∈ Sold, ¬ (p:ℤ) ∣ W.kfin`, `Sold ⊆ S`, `primes(k) ⊆ S`, `primes(m₂) ⊆ S`, `C.Lstar = W.Lstar`. Kept, but at
`RevGen S G.r` in place of `Rev`: `EvenDensityModels`, `KSplitSeed`. Kept as is: `OddDensityModels`, `OddFilter`,
`PreparedFilter`.

Obstructions to the converse `AddressDensityLeaf W → AddressDensityLeafGenuineEven W`:
- (O1) **The reading is pinned.** `GaloisDensityModel.reading` (RC/AddressGenuine/Chebotarev.lean:370) fixes
  `R (insert q U) = read U (t (frob q) (F U))`, so `EvenDensityModels W D Rev` determines `Rev` on every nonempty
  budgeted set of good primes. Transport to `RevGen S G.r` needs `Rev = RevGen S G.r` there. No conjunct of
  `AddressDensityLeaf` relates the two: `EvenReading` is only an upper bound for `Rev`'s units, while `RevGen`
  gives equality (`lstar_eq_of_revGen`, RC/EvenReading/Leaf.lean:71). The same holds for `KSplitSeed`, whose
  hypothesis reads `Rev` on the K-split sets.
- (O2) **The odd modulus must avoid k entirely.** The genuine form asks every prime of `D.m₁` to lie in `Sold`
  and `Sold` to avoid `k`. `FreshPrime` gives one prime of k outside `m₁`, and `CompanionLeaf` only puts k's
  primes into `W.S`. So `m₁` coprime to k is not available (a different `D` cannot help: `LabelData.bad₁` pins
  the primes of 6ℓ into `m₁`, and the odd density models are tied to `D`).
- (O3) **G needs prints outside the target.** `GenuineEvenSource` is constructed only by
  `genuineEvenSource_of_prints` (RC/EvenReading/Source.lean:70), from `WaldspurgerNonvanishing`,
  `WaldspurgerCor2` and `RamseyAlgebraicModel` (print-new), with BCDT and Hasse. `LstarNormalized` for
  `C.Lstar = W.Lstar` is proved (`lstarNormalized_of_instance`, RC/Wiring/GenusOdd34.lean:116).
Conclusion: G-1 is the faithful route (the text reads the seed and the even models on the very source of (E.11),
tex 10288–10322), but under the fold rule it is a stronger hypothesis at the same count. It can enter only as an
add-only variant, or by the owner's acceptance.

## Departure 6, for the owner (item 3)

**Question.** The text: "Prepare these sources and nonempty seeds for every total type at the fixed support"
(tex 10131–10132), and "Prepare an even symbol for every possible total type at the finite fixed support [...]
so this seed is nonempty" (tex 2360–2366). The Lean asks for seeds only at prepared types (`AuxFactorInputs`,
RC/Wiring/AuxFactor3.lean:95; `PreparedType` :64). Its docstring (:82–87) says the text's version fails at negative
types of root number −1.

**Answer: the docstring is right. The sentence is false as written, and true under a reading the text supports.**
From the manuscript's own definitions:
1. *Total type.* A type records a prime's values under the fixed quadratic characters and its unit squareclasses at
   S, including its class mod 8 (Definition `ex:sec7-typed-graph`, tex 2016–2021). A fixed filter prescribes the
   total type and "the signed parameter convention of the source", h = σD (tex 2042–2045). The fixed support
   contains 2, 3 and the bad primes (tex 1974–1975). So a negative total type is a signed unit filter in the sense
   of Proposition `ex:sec7-nonvanishing`.
2. *The root-number sign coordinate.* The text gives w(E^{(d)}) = w(E) χ_d(−N) for (d, N) = 1 (tex 8586–8588).
   The parity is constant on a signed unit filter, and the text itself distinguishes even filters from odd filters,
   "In an odd filter there is a simple-zero parameter" (tex 1976–1979). For E_ℓ (tex 1763–1765), c₄ = 208ℓ² and
   Δ = 2304ℓ⁶, so the reduction at 3 is multiplicative and v₃(N) = 1. Flipping the unit class of d at 3 flips
   χ_d(−N) and does not move the class mod 8. So among the negative types with D ≡ 7 (mod 8) (the rough
   companion's, tex 10096–10098), half have root number −1.
3. *Even symbol and unit seeds.* At such a type every central value vanishes, so (E.11) (tex 8141–8143) leaves no
   reference with L_*(σD₀) ≠ 0 (the reference that Proposition `ex:app-even-phase` and tex 10083–10084 require). A
   symbol read from zero coefficients is identically zero (Definition `ex:sec7-symbol`, tex 2068–2079), and a unit
   seed is a graph with symbol one (tex 2177–2178). So there is no source and no seed. "The negative-discriminant
   parity at two makes the total label nonzero, so this seed is nonempty" (tex 2365–2366) proves nonemptiness of a
   seed that need not exist.
4. *The supported reading.* The proof uses a seed only at "the actual resulting total type" (tex 2384–2385) or "the
   total type that actually occurs" (tex 10139). That type is the type of hk' with L_*(hk') ≠ 0 (tex 2349–2352,
   10064–10066), so its filter contains a nonzero value. The set of types whose filter contains a nonzero central
   value is finite and independent of h, so preparing sources and seeds for exactly those types, before h, is
   enough. This uses the text's own "a nonzero reference coefficient" (tex 10083).

**Lean.** Both Lean forms implement the supported reading. `PreparedType` (types of negative squarefree d ≡ 1 mod
8 prime to S with analytic rank zero) is contained in `HasReference` (RC/AuxInputs/Source.lean:20; containment
`prepared_hasReference`, :31). The source-family route of G-2 produces seeds at every `HasReference` type. So
departure 6 is not a narrowing of a true statement: it is the correction of a false one. The ERRORS-AT-ONCE note is
.fleet/rcleaves-scan-1128-verdict.md. **For the owner:** accept the Lean's restriction as the faithful reading
(suggested manuscript fix: "for every total type at the fixed support whose filter contains a parameter with nonzero
central value"). The fold rule is not engaged, since no field changes.
