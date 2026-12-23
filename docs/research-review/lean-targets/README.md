# Registered Lean targets

The Protocol B gate accepts owner-attested Lean evidence only for the theorems
registered here. The [setup guide](../protocol-b-setup.md#owner-attested-lean-evidence)
describes the lane.

| Theorem | Folder | Registered |
| --- | --- | --- |
| `ZInQ.DegreeBound.headline_bounded` | [`headline_bounded/`](headline_bounded/) | 21 December 2026 |

## What a target holds

Each folder holds three files. They import Mathlib and each other, and nothing
from this repository or from a contributor's fork.

- `ReferenceBounds.lean` states the theorem's type from Mathlib alone.
- `RequestedBound.lean` asks for the theorem by name with that type and gives
  no proof. The `sorry` is deliberate. The verifier exports the request, and the
  checker must find a theorem of the same name and type in the proof's export.
- `WrongBound.lean` gives the same name another type. The checker must reject
  it. A run that accepts it is void.

The clean verifier compiles these files before any proof data is present. It
never compiles a pull request's own statement file. The meaning of a checked
theorem is therefore fixed by these files and Mathlib.

## How the gate uses them

`OWNER_LEAN_TARGETS` in `.github/workflows/protocol-b.yml` pins the SHA-256 of
every file. A record must name exactly the registered theorems and exactly
these hashes. Each time the gate reads a record it also hashes these files on
the default branch, and it refuses the record if a file differs from its pin.
`tests/protocol_b/test_owner_lean_evidence.py` fails when a pin and a file
differ, and a pull request that changes a file here runs that test.

Each reviewer that runs in a review that uses a record reads these files and
decides whether they state what the pull request claims. A report that the
gate reuses from an earlier round was written with that round's record. When
a pull request and its documents claim no theorem, the reviewer still reads
these files and says that there is no claim to compare them with.

## Changing a target or adding one

A new theorem, or any edit to a registered file, is a gate change. It needs its
own pull request, with the files, the pins and the table above changed together,
and the gate's ordinary review. Someone other than the author of the proof
writes the statement. A pull request that claims a theorem that is not
registered gets no evidence for it.

## Origin

Astra wrote the three `headline_bounded` files on 21 December 2026. Astra
here is the owner's local Codex assistant on the machine that ran the check.
It is a separate session from the gate's two protected reviewers, and its work
is not a Protocol B review. It wrote the files for the independent check of
[PR 185](https://github.com/elliotglazer/diophantine-z-q/pull/185), before the
proof data reached the verifier. Astra matched the statement against that pull
request's `comparator/challenge.lean` by tokens, apart from comments, binder
names and parentheses. The owner reports that the check that used them
accepted the proof's theorem and rejected `WrongBound.lean`. That run was
local, and nothing in this repository records it.
At that time the package's own record of its run, then at
`qualitative/audit/results.txt`, said that the export comparison was not run
in the contributors' own rerun.
