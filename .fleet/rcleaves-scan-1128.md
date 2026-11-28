# rcleaves-scan-1128: final note

Report: docs/research/rcleaves-scan-1128.md. Log: scratch/rcleaves-scan-1128/log.md. Verdict:
.fleet/rcleaves-scan-1128-verdict.md. Inputs md5-checked (all three match).

**Manuscript error (ERRORS AT ONCE).** tex 2360–2366 and 10131–10132 ("seeds for every total type") are false
at negative total types of root number −1 (v₃(N(E_ℓ)) = 1, so half of these types are odd filters, with no nonzero
reference, hence no source and no seed). The proof needs only types with a nonzero central value. The Lean
(`PreparedType` ⊆ `HasReference`) already implements that reading. Departure 6 is therefore a manuscript
correction, not a narrowing.

**Blocker.** The worktree has no `RC/` oleans, and `lake build` is forbidden, so no `RC/` implication was
type-checked (all UNCHECKED). One abstract check passed (c04, the G-3 composition shape).

**Item 1 (the plan's appendix routes).**
- G-1: the bridge holds (genuine ⇒ current), but the rewire is not an equivalent swap. The density models'
  `reading` pins `Rev`, m₁ must avoid k, and `GenuineEvenSource` needs three prints outside `Prints`.
- G-2: the route exists, but is stronger. Its seeds are exactly at `HasReference` types.
- G-3: refuted as sketched. It needs `W.Partitionable = partitionCertificate …`, not the forward inclusion.
- E-9: pinning N₀ is stronger (owner's call). `evenScalar32_of_kato_fixed`/`_ecurve` give bullet 2 modulo
  `AppEFromKato` and two prints outside `Prints`.
- G-4: typechecks only with ∃ O B inside, and is usable only after G-1. The old-source premise needs |k| to be a
  unit of G.2's source.
- F-2: a discharge by data construction.
- companion: full route in the tree (`exists_companion` + `companionLeaf_of`). Caveat (new departure 23): the
  text's k is a unit of an even symbol, which `CompanionLeaf` omits.

**Item 2 (second pass; 45 clauses over the six Section 7–9 fields).**
- Q1: complete routes for 8 clauses, conditional or partial routes for 22.
- Q2: partial routes for 16 clauses, none complete.
- Q3: 35 clauses decomposed. 0 unresolved (the two left are a wrapper and a definition).
- Strongest findings:
  - calibration is effectively (4.6) itself. Every clause but `hmilne` (the Milne I.7.3 core) has free witnesses.
  - The regularity parts of eq35 and prim_regular reduce to Elliot's `u ∈ Λ[1/2]` plus an ON THE SPOT `hE`
    (one-stage residue fibres), which is open for characteristic-zero coefficients.
  - base_zero's `hprimId` builds in part of the lemma's own conclusion.

**What remains.**
- Type-check the routes once an `RC/` build exists. In order: G-1 bridge, G-3 with equality, E-9 ∃-intro,
  companion route.
- Owner decisions: departure 6 (accept as manuscript correction), the E-9 pin, G-1/G-3 (stronger rewires), and
  the unit-k selection (departure 23).

Final SHA: 992149b067b787d68996ae2f90c2ca3312515798 (the commit that completed the report, log and this note; the only later commit is this SHA line).
