# Step CA10F: a source-linked workload with sharing (24 December)

Source: `doc/TASK-CA10F.md` (PR 453), started on Tim's word of 24 December. Report `doc/reports/REPORT-CA10F.md`. Base `e9da3fd6`. Code only in `agda/clients/CA10F/`, `agda/test/refused/CA10F/` and `agda/ca10f/`. No shared file, generator, registry, pin or CI file is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Replay the source agreement of `ranked` and `rankedLast` on the generated trees | `Ranked.certified`, from the shared `rankedᵗ` and `rankedLastᵗ` | Any fuel; the tables by `refl` |
| How the projection affects order, sharing and fuel | `Ranked` (three observers), `Projected` | Tables; `never-together` |
| An independent expected bag | `price` and `priced` in `ca10f/run.py` | 197 cases, and every measured request |
| 1. `x` bound once; each (x, y) with y ≤ x ≤ n once | `Workload.triangle`; `Exact.triangle-yields`, `pairs≅` | Every n |
| 1. (n+1)(n+2)/2 positions | `pairs-size`, `twice-triangular`, `pairs-found` | Every n |
| 1. A fresh second draw allows an impossible pair | `loose`; `unshared`, `never-shared`, `no-translation` | Every n ≥ 1; `test/refused/CA10F/SharedByLoose`, `PairFromTwoRuns` |
| 2. A local generated declaration; what is generated; where the proof starts | `certify` on `links`, in `Workload` | Report, section 2 |
| 2. A translation for variable input, and the certificate at any fuel | `Linked.translated`, `Linked.certified` | No missing lemma |
| 3. Full observation and a specified projection; mapping apart from laziness | `firstᴸ`, `secondᴸ`, `mapped-first`; `search-mapped`, `mapped-copies`, `first-copies` | Every n; `test/refused/CA10F/MappedIsLazy` |
| 3. Zero, shallow cut, near exhaustion, exhaustion | `Closed.closed` at every fuel; `full-needs-one-more` | `vectors.txt`; `test/refused/CA10F/AbsentFromCut` |
| 3. Common measurements | `run.py measure` | Report, section 5 |
| A tree constructor and vectors for another store | `Workload.tree`, `ca10f/vectors.txt` | `run.py check` |
| Negative controls | Five files in `test/refused/CA10F`, each with an accepted twin | `agda/scripts/check.sh` |

## Imports of the new roots

Taken by `run.py roots` from a fresh `--dependency-graph` of each root. Every module of ours that is reached has exactly `--safe --cubical-compatible`. No Cubical module, `Agda.Builtin.IO` or postulate is reached.

| Root | Modules of ours | Agda's own |
| --- | ---: | --- |
| `Linked` | 36 | `Bool Char Equality Float Int List Maybe Nat Reflection Sigma String Unit Word`, `Agda.Primitive` |
| `Exact` | 38 | The same |
| `Projected` | 39 | The same |
| `Ranked` | 33 | The same |
| `Program`, which runs | 21 | The same, and `Strict` for `primForce` |

`Float`, `Word`, `Char`, `Int` and `String` come with `Reflection`. The driver `agda/ca10f/Main.agda` is outside the verified roots and has the one postulate, for input and output.

## Decisions

**The declarations are generated here**, since `certify` can extend a registry from another module. Composing generated calls by hand was the fallback, and wasn't needed.

**The closed form is about every fuel.** The bag at exhaustion would have met the brief. Agreement at a cut is what tells stores apart, and the general statement was no harder to prove: `drawn` follows open choices, and `followed` those that are decided.

**One lemma for every context.** Both lemmas are about any `T` that asks for its argument first, so they serve the pair, both projections and the independent draws.

**The account in Python prices each answer** instead of walking a tree. A mistake in the order of a walk can't be made twice in this way.

**Memory is taken from GHC's runtime.** The kernel's figure for a small child process is the parent's peak.

**Agda 2.8 warns of `UnsupportedIndexedMatch` even in the core's mode**, where a match needs an equation of pairs to be split. Such matches were written as two equations, since the check makes warnings errors.

## Left open

The cause of the growth in cost per answer (CA10C). Other stores on this family (CA10D and the joint step). Declarations that match on a pair, which the source language doesn't have.
