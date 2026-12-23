# Research review for contributors

Future pull requests are reviewed under [Protocol B, edition 2](https://github.com/elliotglazer/protocols/blob/main/Protocol_B.md).

- The public policy requires the computation checks and `Protocol B / review` from the designated GitHub App on the current PR revision. Astra read back that configuration through Elliot Glazer's authorized GitHub session on November 13, 2026, 18:57 PST; the [dated evidence and limits](reviews/activation-2026-11-13/README.md) distinguish that observation from independent anonymous verification. See also the [public ruleset](https://github.com/elliotglazer/diophantine-z-q/rules/26781429). A same-name Actions check does not satisfy the App requirement. The private repository has no ruleset.
- Mathematical and policy changes require both approved reviewers, Astra 6 and Fable 5.2, to complete the required scope without blocking findings, except for the source-access limitation and explicit admin decisions described below. Editorial notes do not block acceptance. A narrowly defined editorial path can pass without model calls; the [setup and test checklist](protocol-b-setup.md) gives its exact limits.
- A current repository admin can explicitly override a recorded finding or incomplete-review scope item, one item at a time. The summary names the admin and reason, and marks the affected claims **not outside reviewed**. An override does not repair the mathematics or complete an unfinished review; the record preserves what was not reviewed.
- Passing CI shows that the recorded computations and builds reproduce. It does not establish that an argument is correct.
- An official new record needs a complete updated manuscript in TeX and PDF and the next integer version; see the [release policy](../release-policy.md).
- Objections and repairs follow the [audit-history protocol](../audit-history/PROTOCOL.md).
- Lean contributions follow the [Lean contribution policy](../lean-contributions.md).

## How review runs

**Check the current commit.** Look for the designated App's `Protocol B / review`
check and the review reports on the PR. Green builds alone can leave a PR
waiting for its first review. GitHub's [default event policy](https://docs.github.com/en/actions/reference/security/securely-using-pull_request_target#default-policy-for-pull_request_target)
blocked the automatic trigger on [December 14](https://github.com/elliotglazer/diophantine-z-q/actions/runs/49303203225)
and [December 18](https://github.com/elliotglazer/diophantine-z-q/actions/runs/50285323614).
Both runs stopped before any review job started.

**PRs by write collaborators.** The hourly and computation-completion checks
skip PR authors with write, maintain or admin access, including those working
from forks. If the automatic trigger is blocked, a current write collaborator
can post `/protocol-b review` as the entire text of a new PR comment. First
check that the PR is ready, current with the default branch, and has no
review in progress or unresolved attempt. The command can spend review
credits. The live workflow can merge a collaborator's PR, including a Lean
PR, after acceptance and all required checks, without another merge command.

**PRs that change the Lean project.** The Lean project is every file under
`src/`, `comparator/` and `scripts/lean/` and the root files `lakefile.toml`,
`lake-manifest.json`, `lean-toolchain` and `openai-math.rev`. No hosted runner
configured for this repository builds it. Before a review can start, a
repository admin posts a record of a local build and an independent kernel
check with `/protocol-b lean-evidence`. The gate calls no model without a valid
record for the head's build inputs, or before every other required check has
passed on the head. An outside contributor's pull request there gets no
unattended review. After the record, a collaborator requests the review with
`/protocol-b review`. The reviewers read every changed file in full, proof
bodies included. Any later change to a file of the project needs a new build
and a new record. The gate reads the record again before it decides,
publishes or merges, and a record that changed ends the acceptance. See
[Owner-attested Lean evidence](protocol-b-setup.md#owner-attested-lean-evidence)
and the [registered targets](lean-targets/README.md).

**PRs by outside contributors.** The following admission and separate merge
rules apply when the author lacks write access.

Outside contributors can receive one unattended review attempt after the
[mechanical screen and bounded triage](protocol-b-setup.md#unattended-outside-reviews).
Complete the PR template, including AI use, and wait for the required computation
checks to pass. The limits are 20 files, 2,000 changed lines, three attempts per
author in seven days, five per day and forty per month across the project.
Protected paths and Lean lexical flags need a collaborator's explicit review
command. A first-time contributor's CI may also need GitHub approval from a
maintainer. Rejection or interruption still uses an admitted attempt.

Both approved reviewers assess an admitted PR; triage is not acceptance.
After the first round, a write collaborator must request another with
`/protocol-b review`. A changed head still requires its own valid acceptance.
The light profile also limits qualifying small documentation changes to one
paid round. Only an admin may override a finding; a collaborator who is not
the author may accept itemized incomplete-scope items on a pull request confined
to `research/contributions/`, as the setup guide describes.

Modifications to `docs/building.md` and newly added note/data files under
`research/contributions/` may merge automatically after acceptance. Deletions,
renames, existing research records, README credits and other documentation do
not qualify. Main advancing can still require a collaborator to update and
request review again. All Lean and other outside contributions need
a current write collaborator's `/protocol-b merge <full head SHA>` comment.
That command uses an existing successful App check and all required merge
checks without calling a model. A review command alone does not approve merging.

Completion of Research checks or the Headline workflow and the hourly maintenance
run can each revisit eligible outside PRs. Contributors need no API keys or
local review runner. Repair a finding by updating the branch. If a review
is still needed, ask a write collaborator to check the current head and
[request review](protocol-b-setup.md#collaborator-commands).

Only the designated App's review check satisfies this policy. The workflow
uses keys from the `protocol-b` Environment, whose `main`-only deployment rule
was present in the dated operator readback. That snapshot does not prove key
rotation, absence of copies elsewhere, or a live branch/tag access-denial test.
The App is used by this repository's workflow; there is no separate controller.
An unfinished review blocks unless an admin explicitly accepts its recorded scope item,
or a collaborator who is not the author does so under the setup guide's narrow rule.
The record still identifies the incomplete scope and does not claim model acceptance.
A finding that only reports inability to open
a source is a recorded, nonblocking limitation if the other approved reviewer
read the same passage and checked its application without objection. Substantive
objections still block. This does not claim both reviewers read that source.

The gate retains App-authenticated acceptances of an unchanged head across
rounds and calls only the reviewer still needed. A rebased PR can reuse completed
reviews when its complete diff, reviewed passages and discovery results are unchanged.
PDFs and policy inputs retain whole-file checks.
Disjoint PRs can therefore proceed concurrently; changes to a reviewed dependency
require fresh review. New discussion receives a scoped supplement when neither
retained review examined it. Original heads, runs, findings and reuse decisions stay
recorded. The checklist
documents override commands, context limits and the remaining test limitations.
The [pre-activation review record](https://github.com/elliotglazer/diophantine-z-q/blob/005b17abfbefd8bee7b34f3bbe8f5aabf872eb1f/docs/research-review/reviews/pre-activation-reviews.md) preserves
the review requirement and records how it was addressed, including the
owner-reported reviews and PR88's exceptional bootstrap merge.

This requirement applies to future changes. It does not retroactively certify
the repository's historical arguments under Protocol B.

## Earlier review policy

Releases through Version 17 were reviewed under the project's earlier review protocol. Its texts are retained here as historical policy: [version 1.4](PROTOCOL.md), [version 1.3](protocol-v1.3.md), [version 1.2](protocol-v1.2.md) and [version 1.1](protocol-v1.1.md), with the [Astra acceptance policy](ASTRA-REVIEW-POLICY.md) and the [version 1.4 adoption record](ADOPTION-V1.4.md). Those releases and their review records keep their original standard and scope.

## Archived review records

The complete historical records tracked in this repository before archiving are preserved at the [review-archive-v17 tag](https://github.com/elliotglazer/diophantine-z-q/tree/review-archive-v17), commit `005b17abfbefd8bee7b34f3bbe8f5aabf872eb1f`. The six original files in [distilled/](distilled/README.md), supplied by Elliot Glazer from his work with Claude Fable 5.2 and its reader agents, are preserved unchanged as their summary and recorded judgments. The internal findings previously recorded as open have now been checked against Version 17 in [open-findings-check.md](distilled/open-findings-check.md), preserved unchanged from the owner-supplied file. Fable 5.2 assembled that check from six reader agents: it examines 131 entries, identifies one real gap in the written proof (R2-F7) and one step needing a short proof or checked source (R3-F20), and lists additional citation, exposition and unresolved supplier checks. Its “Fixes for Version 18” section is the Version 18 work list. The file distinguishes locating a passage or citation from re-deriving its mathematics; it did not re-examine the 114 findings recorded as repaired and accepted. This archival addition does not declare the listed repairs complete, close the separate outside-audit findings below, or constitute new whole-proof acceptance.

The folder includes new same-family reader-agent checks of Version 17, not just extracts of old reviews. Their mathematical verdicts have not received cross-family acceptance under Protocol B and are not adopted as new proof acceptance by this transfer. In particular, the broad “none is a real gap” sentence in the original distilled README must not be applied to the outside objections or unread proof ranges; the owner-supplied follow-up records the contrary R2-F7 result. The outside objections recorded OPEN (E8, E34, E37, E38, E43), PARTIAL (E5, E7, E23, E28, E32, E35, E36, E42), or UNLOCATED (E24) have not been re-checked by this archival update and are not closed by archiving the internal-findings check. The earlier Atkin–Lehner verdict also remains a reported reader judgment, not an accepted resolution of the prime-to-level issue.

Erratum to the unchanged ledger: E32 and E43 incorrectly say Version 17 no longer contains the indices `4,6,2` sentence. It remains at line 5842 of `manuscripts/quartic_v17.tex`, in the height argument. E43 therefore concerns current text; its argument-level effect is unresolved here. Preserving the original files does not endorse this erroneous statement or close that objection.

The archive tag preserves the repository corpus, not every external source used to compile the summaries. Part 1 of the ledger also relies on nine locally held Fable audit PDFs and a task brief. The tag contains `research/version16/audits/fable-5-2-audit-4.pdf`, but not all the other local PDFs or that brief. In particular, the original out-of-tree sources for E1–E7, E23–E24 and E27–E29 are not supplied by the tag; E30, E32 and E33 include provisional objector attribution from the brief. These are source and provenance qualifications, not a fresh audit of the claims.

Historical preparation scripts and manual replay workflows are described in [Replaying historical review tools](archived-tools.md). Current computation checks and the manuscript build continue to use their retained inputs on the current branch.
