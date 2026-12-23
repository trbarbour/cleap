# Report: step I14 (the import graph)

22 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I14.md` · Trace `doc/trace/I14.md` · PRs 334, 337, 342

## 1. Summary

- **A change to the lifter** rebuilds 385 modules, not 459. Its longest chain is 381 seconds, not 645, and the build took 12 minutes, not 15, on 4 cores.
- **A change to `Extract`** gains only in its longest chain, 461 seconds and not 576. The build takes as long as before, since 4 cores are busy all the time.
- **A new entry in the library list** rebuilds an estimated 19 modules, not 82.
- **`AbsCases`**, the slowest file at 103 to 150 seconds, is ten files with about 25 seconds along their longest chain.

No statement changed, and the only messages that changed are those of E9 and E2, with one pin that got tighter (section 5). No checker accepts more than it did.

## 2. Measurements

Whole builds with `lake build` (which includes the comparison of the audit's memos, `AuditEqual`), one after another on one machine with 4 cores, not on CI's runner. Before is `main` at `bde2650`; after is PR 342's head, which also holds the steps that landed in between (I15's first parts, V24's second and third, A9). Each edit adds a comment line near the top of the file, after a complete build. The chain is the longest path of imports, with the seconds that this build took for each module.

| Edit | | Modules built | Seconds in all | Longest chain | Time taken |
| --- | --- | --- | --- | --- | --- |
| `Cleap/Meta/Lift.lean` | before | 459 | 2828 | 645 s | 895 s |
| | after | 385 | 2092 | 381 s | 719 s |
| `Cleap/Bridge/Extract.lean` | before | 317 | 2297 | 576 s | 751 s |
| | after | 333 | 2211 | 461 s | 740 s |

The same graph read with the seconds of one CI build (324's), as in the brief:

| Edit | Before | After |
| --- | --- | --- |
| `Cleap/Meta/Lift.lean` | 459 modules, 3399 s, chain 647 s | 391 modules, 2812 s, chain 371 s |
| `Cleap/Bridge/Extract.lean` | 317 modules, 2724 s, chain 608 s | 342 modules, 2623 s, chain 389 s |
| `Cleap/Meta/PairTarget.lean` | 197 modules, 1913 s, chain 362 s | 210 modules, 1926 s, chain 316 s |
| An entry in `Audit/Library.lean` | 82 modules, 1046 s, chain 257 s | 19 modules, 189 s, chain 97 s |
| Everything | 698 modules, chain 751 s | 729 modules, chain 486 s |

New modules of other steps are counted at one second each in this second table, so its "after" is slightly low.

**How to read them.** On 4 cores the lifter's build is bounded by the work in all and not by the chain: 2092 seconds over 4 cores is 523 seconds, already more than the chain. So the shorter chains pay fully only with more cores or with fewer modules to build. For `Extract` the work in all hardly fell, because what it rebuilds depends on it by right. Each build was timed once, so a difference of a few percent means nothing.

A comment at the *end* of a file rebuilds only that file: Lean's output is the same, and Lake compares the output.

## 3. What was done

- **I14.1.** Eleven files import less; where a client had received evidence by an import that nobody chose, the command's own module now imports the generator. `scripts/import-bounds.py` holds the cut edges, by a list with reasons.
- **I14.2.** `AbsCases` is ten modules. Splitting alone left two parts at 54 and 32 seconds.
- **I14.3.** Tests on the longest chains import no test. `E4Boundary` (E7) needs the audit's *environment* and not its verdict, so it runs beside the audit now, and so do `P15Inventory` and `V18Tests`.
- **I14.4.** The check that a fixture runs (`Audit.RegistrationCheck`) is apart from the project's list of generators (`Audit.Registration`), which only the census reads. The audit of types and the owners' contracts read no list either.

T1 to T4 pass; where each is, is in the trace.

## 4. Findings

- **Why the checker's proofs were slow.** `unfold`, `simp only [f]` and `fun_induction` derive the equations of `f` again in every module that uses them. For a function by cases on two types at once, such as `checkX`, that takes 5 to 10 seconds each time. A proof by `cases` that lets the definition compute needs none of it. The same trick may help in other slow files; it is the cheapest thing found in this step.
- **A match belongs to its module.** Two functions that are equal by `rfl` stop being so when they are put into different files, because each file makes its own auxiliary for the same `match`.
- **V19's to V22's tests imported the audit** through V18's, so the audit never visited them itself. It does now, with the same verdict.

## 5. Departures from the brief

- Four proofs of `AbsCases` were rewritten for speed, and small steps in two parts; the brief allowed only what a move needs. The statements are the same as text. `proposeS_eq` now depends on `propext` alone.
- Two lemmas are new, `checkX_freeN` and `checkX_parity`.
- E6 is done for the longest chains, not everywhere: 34 imports of a test by a test in `Cleap/Bridge` remain, all to share examples. The longest chain among them runs from step P12's tests to P22's.
- The measurements were taken on one machine of this session and not on CI's runner.

## 6. What is most expensive now

In the lifter's build after the step, by measured seconds: `AuditEqual` 117, `A7Tests` 72, `AuditAll` 71, `E4Boundary` 51, `Fairness` 42, `A6Tests` 38, `P21Tests` 35.

**The most expensive edge left** is `AuditEqual` on `AuditAll`. It ends the longest chain of both edits, and the two together take about 190 of its seconds.

## 7. Proposals

- **P1.** Give the slow tests the treatment of section 4 before any more splitting, `A7Tests` first.
- **P2.** Let `AuditEqual` compare a sample that doesn't wait for the audit: it needs the audit's environment and its functions, not its verdict (not tried).
