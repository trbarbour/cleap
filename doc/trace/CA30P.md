# Step CA30P: the first side made once in two selections (27 December)

Source: `doc/TASK-AGDA-CA30.md` (PR 1202, corrected by PR 1203), CA30P. Report `doc/reports/REPORT-CA30P.md`. Base `087b1f369ed54d39dcb70968ec6951830119a4de`, which has CA25F, CA28H and CA29H. New files only, under `agda/clients/CA30P/`, `agda/test/refused/CA30P/` and `agda/ca30p/`, and the step's own `agda/caf3/inventory/CA30P.tsv`. CA15B, CA25F, CA28H, CA29H, the other shared sources, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Private copies of CA25F's `pickC` and CA28H's `picked-at` that share the first side | `Shared.row`, `Shared.mark`, with `once` | the counts of `run.py` |
| Each copy equal to its original | | `row-same`, `mark-same`, for any list of paths; `by-lookup-is`, `by-marks-is` from the search |
| Exact, stop-only and capped arithmetic, with identical sharing and demand | `Sharing`, `Adding`, CA29H's `Way` for the numbers; `walked` stops adding but still reads the list | `run.py`, `recorded.txt` |
| Rank and residual agree, above all at the boundary | `judge` | `judge-is`, `at-boundary`, `last-on-side`, `after-side`, `other-side`; `boundary`, `wide-ends`, `tied-fails` |
| Construction, visits and bit widths for the first, middle and past-end ranks on crossed paths | | `run.py`, `recorded.txt`; section 5 of the report |

## Audit of the roots

`CA30P.Shared`, `CA30P.Exact` and `CA30P.Controls`, each at `clients/CA30P/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA30P.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca30p/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA30P/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The sharing is a switch.** Copies that only share could be compared with nothing but the originals. With the switch, `twice` does the original's work inside the same code, and the counts of the two agree exactly. So a difference between `twice` and `once` comes from the sharing alone.

**`walked` is there for the demand.** Agda's compiled code makes a list only as far as it is read. A sum that stops early therefore saves the additions and also the rest of the list. `walked` stops adding, but reads the list to its end, as the whole sum does. The difference between `whole` and `walked` is the arithmetic, and the one between `walked` and `stopped` is the reading.

**Two copies, not one with the test for an open key as an argument.** The brief asks for a copy of each, and each stays close enough to its original to be compared line by line.

**The capped case is proved through CA28H.** CA29H's proof is about its own selection, with marks. Both originals equal it for any list of paths, so no new induction over the keys was needed.

## Left open

Whether CA25F and CA28H should be changed, which is a question for the review.
