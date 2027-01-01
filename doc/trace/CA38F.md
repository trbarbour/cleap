# Step CA38F: certificates from the anchor scan (1 January)

Source: `doc/TASK-AGDA-CA38.md`, CA38F (PR 1701). Starting commit `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`. Report `doc/reports/REPORT-CA38F.md`. New files only, under `agda/clients/CA38F/`, `agda/test/refused/CA38F/` and `agda/ca38f/`, with their lines in `agda/caf3/inventory/CA38F.tsv`. All older files are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A corrected account of CA37F's section 2 and `Anchor`'s comment | Section 2 of the report | `Right.General.lower-bound`; `UpperBound` is refused |
| The lower-bound direction, with a strict example | `lower-bound`, `Strict.strict` | Proof, closed proof |
| The largest shares for a fixed anchor are complete under exact counts | `Largest.largest-best`, on CA37F's own `largest-of`; `Right.none-left-out` | Proof; equal books in `recorded.txt` |
| The guarantee under missing entries | `stream-right`, `evidence-right`; section 3 of the report | Proof; `Controls.no-numbers`, `one-unknown`; small budgets in `run.py` |
| A bounded private stream | `Stream.stream`, `evidence` | `Keys.within`, `in-parts` |
| Distinct ordered keys for unordered fives | `Stream.in-place` | `Keys.same-key`, `one-key`, `collect-apart`; `TwoEntries` is refused |
| The greatest excess for each key | `Stream.note` | `Keys.retained`, `Controls.greatest` |
| First hit and maximum against CA37F | `Right.first-hit` | Proof for the first; `run.py` for both, each family |
| Group count, reads, allocation | `run.py`, `work` and `measured` | `recorded.txt`, `times.txt`, `raw.csv` |
| Old files intact | | `gate.py inventory` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA38F/{Stream,Largest,Keys,Right,Exact,Strict,Controls}` | Verified core | None |
| `clients/CA38F/Program` | Executable support | `Agda.Builtin.Char`, `Agda.Builtin.String` |
| `ca38f/Main` | Driver | `Agda.Builtin.IO` |
| `test/refused/CA38F/*` | Refused | None |

## Decisions, and what was rejected

**CA37F's own functions are used.** `choices`, `at-most-of`, `at-least-of`, `put` and `judged-by` come from `CA37F.Anchor`. So the theorems are about the landed scan, and the counts compare the same functions.

**The largest of each anchor comes first.** A stream by anchors alone would begin with many fives of one anchor. With a small bound the greatest number would often be missing.

**A part is entered only if something positive is in it.** Trying all choices would judge all groups of three others for each anchor. The test needs the largest entries from each member on, which are made once for an anchor.

**A key is made from the list of all members, not by sorting.** It depends only on who is in the five, so equal sets give equal keys without a proof about sorting.

**The strict example is about sets, not blocks.** For blocks there is none, by `Exact.exact-if-positive`. That was found when a block example was looked for.

## Left open

Adding entries with a common block, and whether the stream pays in a client, are CA38S's questions.
