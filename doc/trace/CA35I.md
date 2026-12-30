# Step CA35I: a third kind of query for the shared driver (30 December)

Source: `doc/TASK-AGDA-CA35.md` (PR 1507), CA35I. Report `doc/reports/REPORT-CA35I.md`. Base `7e6261fac493e606c37f0c6597398a549b8a5fa4`. New files only, under `agda/clients/CA35I/`, `agda/test/refused/CA35I/` and `agda/ca35i/`, and the step's own `agda/caf3/inventory/CA35I.tsv`. `Saved`, CA19F, the guide, the pins, `check.sh` and CI are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The installed `Saved.Driver` with a third family, CA19F's `bundle` | `Bundles`, `Program` | The type `Client`; `Right.same-tree` |
| The minimum of client-specific code | 13 lines in `Bundles`, 4 in `Program` | Part 4 of `run.py` |
| The program identity that the interface needs | `print-it` over `numbers-of` and `tree-of` | Part 3 of `run.py`; `Controls.another-program` |
| Never stopped, beside stop, print, reopen in a new process, complete | `Whole.in-two`, `nothing-lost`; `Right.as-ask`, `each-once` | `never-stopped`, `stopped`, `reopened`, `in-calls`; part 1 |
| A cut | `in-two` holds for any quota | `cut-page`, `from-the-cut`; part 1 |
| A changed bound | `Queries.back` | `other-numbers`; `WiderBound` and `ForgottenBound` refused; part 2 |
| A different program | `Changed` | `another-program`; part 3 |
| Insufficient replay | The premise of `in-two` | `one-short`; `OneCallShort` refused; part 1 |
| The stored format stays | No change to `Saved` | Part 2 judges texts by a second account of format 1 |
| If `bundle` isn't supported, the first construct that isn't | Not needed: the whole query is supported | `same-tree`, `each-once` |

## Audit of the roots

`Bundles`, `Changed`, `Whole` and `Right` are verified core. `Program` and `Controls` are executable support, since `Saved.Driver` reaches `Agda.Builtin.Strict`. All have the options `--safe --cubical-compatible`. `ca35i/Main.agda` is a driver with one postulate, for input and output. The files under `test/refused/CA35I/` must fail, and no root imports them.

## Decisions, and what was rejected

**`tree-of` calls the generated program, and not `tree bundle-offer`.** Both are the same tree, by `refl`. But the print follows every function that is named, so the second would count the guard of CA19F's package, which no saved search uses. A better guard would then make old texts useless.

**The queries are in the core and the client in support.** One file would do for a user. With two, the theorems about the queries don't import text.

**The theorem about two processes is for any `Queries`.** Nothing in it belongs to `bundle`. `Right` has only the link to CA19F and to the source.

**The premise about the calls is the number that the first reply shows** (`last-number`). `Saved.RepliesRight.resumed` names a number inside a proof, which a caller can't read off.

**`Changed` is generated beside the original,** so that Agda itself computes two prints. `run.py` also changes CA19F's own source, on a copy.

## Left open

Whether the way in which answers are written should count for the print. Today it doesn't, by design of the format. See section 4 of the report.
