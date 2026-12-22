# Research records

This folder holds the informal research behind the manuscripts: the records of each manuscript version in
the `version*/` folders, the `quartic214*/` records, contributions, collaborator notes and the polynomial
packages in [quartics/](quartics/README.md).

The reorganization moved these paths here and kept every file byte for byte:

| Here | Before |
| --- | --- |
| [quartics/](quartics/README.md) | `quartics/` |
| [construction/](construction/README.md) | `construction/` |
| [degree8-original/](degree8-original/) | `degree8-original/` |
| [handoff/](handoff/README.md) | `handoff/` |
| [release-notes/](release-notes/) | the `CURRENT_*.md` notes of earlier editions and `SHA256SUMS` from the root; the current edition's note, such as `CURRENT_VERSION23.md`, stays at the root |
| [KERNEL_PLAN.md](KERNEL_PLAN.md) | `KERNEL_PLAN.md` |
| [docs/](docs/) | eighteen notes, folders and records from `docs/` |
| [version14/build-paper/](version14/build-paper/) | `build/paper/` |

Relative links inside a moved file still start from its old folder. [RELOCATION.json](RELOCATION.json) gives
the current path, size and SHA-256 digest of every moved file.

Several manual workflows, among them `archived-review-checks.yml` and the `quartic214-*` workflows, run
their validators on the review archive `005b17ab`, which keeps the old layout. To run such a validator
locally, check out that commit.
