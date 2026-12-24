# Step CU0: what compiling univalent transport would take (24 December)

Source: `doc/TASK-CU0.md`, assigned by Tim through PR 423. Report `doc/reports/REPORT-CU0.md`. Base `8f37209`. No change to code, toolchain or CI, and no outside contact.

| Requirement of the brief | Section of the report | Evidence |
| --- | --- | --- |
| 1: entry check, imported modules, one transport followed through | 2.1, 2.2 | Agda `cccf42fa` (2.8.0.2) and `153f16c7` (upstream), by file and line; Treeless output of `Wrong.agda` |
| 1: what may be erased, refuted for all paths, choice at run time | 2.3 | `Wrong.agda` prints `true` against a proof of `false`; `Core.agda` on four inputs |
| 1: rules under an interval binder, dependent example, higher and indexed types | 2.4 | `Pair.agda`, `Vecs.agda`, `Cubical.hs`, `Glue.hs` |
| 1: stuck term, refusal and missing optimisation apart | 2.5 | `OpenAny.agda`, `Full.agda`, the timings in 4.2 |
| 1: costs, and what would refute a claim | 2.7 | |
| 2: dated table, erasure result, issues, evaluators | 3 | Papers, GitHub's search, sources of `cctt` and `cubical` |
| 2: who chooses, who proves, what runs | 3, last table | `Univalence.agda` and `SIP.agda` of cubical 0.9; the papers in `NOTE-REPRESENTATION.md` |
| 3: options and common examples | 4.1, 4.2 | `Proof.agda`, `CompoundBad.agda`, `Main.agda` |
| 3: finding the map, disagreeing routes, a relation | 4.3 | `Core.agda`, `Direct.agda`; the store example by argument only |
| 4: CU1, the case for generation, where to stop | 5 | |
| 4: recommendations and unsent note | 6 | |

## Decisions, and what was rejected

**A general backend is deferred.** It isn't shown to be impossible. It needs a run-time form for types, and no client of CLeaP needs an arbitrary path at run time.

**Rejected: removing the check that refuses `--cubical`.** Types are erased before code is generated, so transport would silently return its input. `Wrong.agda` shows this in the two modes that compile, through a postulate. We didn't build a changed Agda.

**Rejected: erasing all paths.** Identity and negation on Bool have the same end points.

**Rejected: `--cubical=no-glue` as a route to transport.** It leaves out univalence. It stays an option for a core that uses paths.

**Rejected: `uaβ` as a rewrite rule.** Agda ignores it because its left side reduces, and `--safe` forbids such rules.

**Rejected: reusing cctt.** Its interval theory isn't Agda's. The techniques transfer.

**A run-time evaluator isn't recommended.** It would add a second theory to trust, and a dependent client would still want native operations.

**CU1 as a separate step isn't recommended.** The probes cover its core. Its extra requirement, a choice of equivalence at run time, fits in CA8.

## Evidence gaps

- The erasure theorem rests on Conjecture 4.1 of its paper and is about a small language.
- Issue 9031 was read and not run. Issue 9032 was run on 2.8.0.2 and 2.9.0.
- The gandr evaluator's page couldn't be read, and other experimental checkers of 2026 weren't assessed.
- Effort ranges are judgement. Timings are single runs. The figures for cctt against Agda are its author's.

## Dependency on CA7

None for the findings. The advice to fold CU1 into CA8 assumes that CA7 finds a route on which a separate client can use both the operation and its law, or falls back to a separate proof module, which our probe used.

## Left open

Whether CU1 or its part in CA8 is commissioned, whether the note to the maintainers is sent, and whether a computed path ever turns up in a CLeaP client. These are Tim's decisions, or wait for a client.
