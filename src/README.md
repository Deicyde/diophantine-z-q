# Proof sources

This folder is to hold the sources of the Lean proof of `ZInQ.DegreeBound.headline_bounded`, so that the
proof builds without fetching the Deicyde fork. It now holds the 536 Tau Ceti modules of the proof, imported
from the fork at
[`abbf606`](https://github.com/Deicyde/diophantine-z-q/tree/abbf6066d340594257f5ceca0844a57f58a83610/src).
[qualitative/prepare.py](../qualitative/prepare.py) reads them from here and records that commit as `REV`.
Each file is byte-identical to the fork's adapted file at the same path, not to upstream Tau Ceti, and
`prepare.py` checks its SHA-256 against [qualitative/audit/inputs.sha256](../qualitative/audit/inputs.sha256)
before it copies the file. The build still fetches its other dependencies, Mathlib and the `openai/math`
library, at their pinned commits.

The modules come from two sources, both distributed under the Apache License 2.0 (see
[licences/TauCeti/](licences/TauCeti/), copied from `qualitative/licences/TauCeti/`):

- Those under `ZInQKernel/Contrib/TauCeti/` belong to the port of the
  [Tau Ceti project](https://github.com/TauCetiProject/TauCeti) that [licences/TauCeti/NOTICE](licences/TauCeti/NOTICE)
  describes, with its source commits and every locally modified file.
- The six under `ZInQBridge/TauCetiMW/` come from Tau Ceti commit
  [`3bed7e3`](https://github.com/TauCetiProject/TauCeti/tree/3bed7e37f3c504a99e8c07e9f309540812a7aa90), with
  imports redirected and the proof of `valuation_algebraMap_eq` in `BadPrimes.lean` adjusted, as
  [qualitative/THIRD_PARTY_NOTICES.md](../qualitative/THIRD_PARTY_NOTICES.md) says.

Their credits, the fork's notice and the third-party notices are in
[qualitative/CONTRIBUTORS.md](../qualitative/CONTRIBUTORS.md), [qualitative/NOTICE](../qualitative/NOTICE) and
[qualitative/THIRD_PARTY_NOTICES.md](../qualitative/THIRD_PARTY_NOTICES.md).
