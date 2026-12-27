# Step CA30D: a larger lower limit for the union of many blocks, from triples (27 December)

Source: `doc/TASK-AGDA-CA30.md` (PR 1202), CA30D, and `doc/REVIEW-AGDA-CA29.md`, "A stronger lower bound to try". Report `doc/reports/REPORT-CA30D.md`. Base `087b1f369ed54d39dcb70968ec6951830119a4de`, which has CA28P and CA29D. New files only, under `agda/clients/CA30D/`, `agda/test/refused/CA30D/` and `agda/ca30d/`, and the step's own `agda/caf3/inventory/CA30D.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The triple correction for arbitrary finite families, on CA29D's representation | `Triples.Corrected`, `Exact.General` | `lower-corrected`; `triple-inequality` |
| Start with one forest restricted to prefixes | `Triples.prefixes` | `limits-meet`; `meet-exactly` |
| Show when equality holds | `Exact.Linked` | `corrected-exact`, `triple-equality`, both directions; `run.py` |
| Deleting selected triples is safe | `Exact.Fewer` | `fewer-lower`, `fewer-safe`; `left-out` |
| All triples fail on four equal singletons | `every-triple` | `every-fails`, `every-neighbour`, `Every` |
| At least one term is a renamed three-block solve | `with-edge` | `term`; `three-blocks` against CA28P's `in-any` |
| Report the intersections needed | | `run.py`, `recorded.txt`; section 5 of the report |

## Audit of the roots

`CA30D.Triples`, `CA30D.Exact`, `CA30D.OfBlocks` and `CA30D.Controls`, each at `clients/CA30D/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA30D.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca30d/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA30D/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**CA29D's upper limit is applied to what the new block shares,** instead of the review's count for each tuple. That count needs, for each tuple, that a forest on r blocks has at most r − 1 edges, and an exchange of two sums. Here both are inside a theorem that is there already, and the condition for equality comes with it.

**A forest for each block, and one forest as a special case.** The general form costs nothing in the proof, and leaving out triples is then only another plan. A list of triples with a proof that it is allowed would need that proof from every client.

**The triple is CA28P's, of three blocks.** The proof needs "a with X" joined with "b with X", which has X's names twice. `once` shows that both show the same, so the program solves the smaller one.

**The two limits are compared as computed numbers** in `meet-exactly`, though the subtraction stops at 0, because both are then the union.

## Left open

Choosing a good forest or order. Leaving out triples whose pairs are empty.
