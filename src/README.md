# Proof sources

This folder is to hold the sources of the Lean proof of `ZInQ.DegreeBound.headline_bounded`, so that the
proof builds from this repository alone. It now holds Tau Ceti modules that
[qualitative/prepare.py](../qualitative/prepare.py) fetches from the Deicyde fork at
[`abbf606`](https://github.com/Deicyde/diophantine-z-q/tree/abbf6066d340594257f5ceca0844a57f58a83610/src).
Each file is byte-identical to the fork's file at the same path, and its SHA-256 is the one recorded in
[qualitative/audit/inputs.sha256](../qualitative/audit/inputs.sha256). Nothing builds from this folder until
all 536 of those modules are here and `prepare.py` reads them from it.

The modules come from the [Tau Ceti project](https://github.com/TauCetiProject/TauCeti) and are distributed
under the Apache License 2.0: see [licences/TauCeti/](licences/TauCeti/), copied from
`qualitative/licences/TauCeti/`. Their credits, the fork's notice and the third-party notices are in
[qualitative/CONTRIBUTORS.md](../qualitative/CONTRIBUTORS.md), [qualitative/NOTICE](../qualitative/NOTICE) and
[qualitative/THIRD_PARTY_NOTICES.md](../qualitative/THIRD_PARTY_NOTICES.md).
