# Report: step CAF3 (a two-class audit for Agda)

24 December 2026 · Claude for Timothy Barbour · Brief [CAF3](../TASK-AGDA-AFTER-474.md#caf3) · Policy [Agda audit classes](../ARCHITECTURE.md#agda-audit-classes-and-strictness) · Trace [`doc/trace/CAF3.md`](../trace/CAF3.md) · Base `79a7bbc` · Everything run is under [`agda/caf3/`](../../agda/caf3/)

## 1. Answer

**The gate runs, and the study passes it.** All 82 core roots are verified core. The two Program modules are executable support. `Agda.Builtin.Strict` enters at one import only, in `CA10F.Program`. No current claim of the study is affected.

**The gate gives the verdicts that the brief asks for** on 36 changed copies: 18 are refused, 8 get no verdict, and 10 pass. Each copy ran the job as CI would. A further test shows that the order of the roots makes no difference.

**Recommendation: enable it as an eighth part of the Agda job**, with [`candidate.patch`](../../agda/caf3/candidate.patch), after the coordinator has added the roots that land meanwhile (section 7). Nothing live is changed here.

## 2. The baseline, reconciled

[CAF2](REPORT-CAF2.md), unchanged, ran on the 68 [CA10J roots](../../agda/ca10j/roots.txt). The study's sources are the same at `fed8504`, where it ran, and at the base.

| Modules under `src/` and `clients/` that ask for the core's options | Number | CAF2 | Now |
| --- | --- | --- | --- |
| The CA10J roots | 68 | core | `core-root` |
| Reached from those roots | 52 | core | `core` |
| Reached by none of them, and proofs or controls | 14 | core | `core-root` |
| `CA10F.Program`, `CA10J.Program` | 2 | refused, only for `Agda.Builtin.Strict` | `support-root` |
| **Total** | **136** | | |

**The 14 were a gap.** The CA10J list and its closure leave them out, though the join trial, which selects by options, checks them. They are `CA9B.Histories`, `CA9B.Joint`, `Plain`, `Reading`, `Controls`, `Reuse`, `Kics.Counting`, `Kics.Sharing`, `Kics.Tests`, and `Link.Caller`, `Component`, `Double`, `Faults` and `Runs`. CAF2 finds them all in the core, so they are roots now.

The closures are recorded: [the 68](../../agda/caf3/recorded/caf2-68-roots.tsv), [the 14](../../agda/caf3/recorded/caf2-14-more.tsv), [the Programs](../../agda/caf3/recorded/caf2-programs.tsv). For each of the 84 roots, the new collector finds as many modules as CAF2 does.

## 3. The inventory

[`agda/caf3/inventory/`](../../agda/caf3/inventory/) has one line for every Agda source and library file under `agda/`, in one file for each step. A line gives the kind, the path, the expected options and, outside the core, the reason.

| Kind | Lines | |
| --- | --- | --- |
| `core-root`, `core` | 82, 52 | Audited as core |
| `support-root`, `support` | 2, 0 | Audited as support |
| `driver` | 24 | Input and output, with foreign bindings or importing them |
| `provisional` | 17 | Cubical modes |
| `refused` | 113 | Agda must refuse them |
| `adverse` | 46 | Reproductions of Agda's defects, and their controls |
| `newer` | 5 | For another Agda |
| `library` | 7 | Library files, with their settings |
| `builtin` | 15 | Not files: what core, or support alone, may import. Every run holds the core's 14 to CAF2's list |

These fail, whatever else passes:

- a file without a line, or a line without a file;
- a file whose options or settings aren't those of its line;
- a kind that doesn't fit the place or the options, such as `driver` for a safe module;
- a module that asks for no Cubical mode under `src/` but isn't audited;
- a `core` or `support` line that no root reaches, or a module reached without a line of the four audited kinds.

**To weaken anything takes a second file.** Against the base commit, a line may be added freely. To remove or change one, the same change must add a line to `changes/` with the path, the state before, the state after and the reason. So a dropped root, a demotion or a changed header can't pass unseen. The gate checks that the reason is there. A reviewer must judge it. A move is a removal and an addition.

**For concurrent work:** each thread adds its own `inventory/<STEP>.tsv`, starting from `gate.py propose`. Two threads then edit no common file. If both reach the same tree, the second to land sees the combined verdict.

**It has worked once already.** CAF4 landed during this step. The gate named its 12 unlisted files, and [`CAF4.tsv`](../../agda/caf3/inventory/CAF4.tsv) admits them.

## 4. The audit

1. The collector [`Collect.hs`](../../agda/caf3/src/Collect.hs) copies the study and lets Agda check all roots there, in one run and with no interfaces from before. It reads the graph, the trace and each interface with CAF2's own modules. All of CAF2's checks apply to both classes: one source for each module, the source that the interface was made from, no library module, all options equal to those of an empty core module, no postulate, no replacement in compiled code, no warning.
2. It reports each import. It judges none of them.
3. [`gate.py`](../../agda/caf3/gate.py) judges **each import by the class of the module that imports**. Core may import core and CAF2's 14 builtins. Support may also import support and `Agda.Builtin.Strict`. The root plays no part, so a support root can't lend its permission to a core module below it.
4. Each violation is reported with the path from a root, for example:

```text
FINDING     CA99.Between is core and imports Agda.Builtin.Strict, which only executable support may use [CA99.Proof -> CA99.Between -> Agda.Builtin.Strict]
```

| Exit | Meaning |
| --- | --- |
| 0 | The inventory is right, the evidence is whole, and every rule holds |
| 1 | A rule is broken. Everything else was established |
| 2 | Something couldn't be established, even if a violation was found as well |

Machine-readable result: [`recorded/result.tsv`](../../agda/caf3/recorded/result.tsv) with the revision, the policy, and for each root its class, verdict, modules and builtins, then the exceptions. It was made at `fa9ebcb`, this step's own commit. The uncommitted files that it mentions are records of this step.

## 5. Tests on changed copies

[`mutants.py`](../../agda/caf3/mutants.py) builds a small repository from a part of the study, applies the patch, makes one change, and runs `check.sh roots`. The findings must be exactly those expected. Then it asks the patched `all green` for its verdict. Output: [`recorded/mutants.txt`](../../agda/caf3/recorded/mutants.txt).

| The brief's case | Result |
| --- | --- |
| 68 roots, then the Programs in their classes | All pass. Strict enters at `CA10F.Program`. Declared core, the Programs fail |
| Core imports Strict directly, through core, or through either Program | Refused, 4 copies. Also when the core module is reached from a support root alone |
| Core imports harmless support | Refused. The reversed import passes |
| Support imports `Agda.Builtin.IO` | Refused. A consumer that forces a sum passes |
| Support first, then core, and the reverse | The same verdicts and the same path |
| Dropped root, unlisted file, changed header, silent demotion | Refused, except that a changed header gave exit 2 (below). A dropped root or a demotion with a reason passes, and so does a new file with a line |
| Warning switched off over several lines; library file made lenient | Refused, **also with a line and a reason**. Other layouts of the right options pass |
| A module in two places, a missing interface, a killed or silent collector, a failed download | No verdict, exit 2 |

A header that asks for a Cubical mode gives exit 2, with the finding printed. Agda itself refuses the import, so there is no evidence about the roots.

## 6. The count and the sum, compiled

This is separate from the audit and proves nothing about it. [`count.py`](../../agda/caf3/count.py) compiles both Programs. The expected values are written by hand, and also found by CA10F's filtering of a grid, which shares no code with the search. Output: [`recorded/count.txt`](../../agda/caf3/recorded/count.txt).

| Request | Status, count, sum |
| --- | --- |
| Pairs up to 2, enough fuel | exhausted 6 12 |
| The same, fuel 2 | cut 2 4 |
| The same, no fuel | cut 0 0, the empty result |
| Numbers up to 100 | exhausted 101 5050 |

257 requests agree. The workload has no request that is both empty and exhausted.

**A request for the first answer never enters `totals`.** GHC's coverage counts how often each function is entered. For 28 such requests, on all four engines, the count is 0. For each of the 257 sums it is the number of answers plus one, so the probe does see the function. This is an observation of these runs, not a theorem about demand.

## 7. Proposal for CI

[`candidate.patch`](../../agda/caf3/candidate.patch) changes three shared files:

| File | Change |
| --- | --- |
| `agda/scripts/check.sh` | An eighth part, `roots`, beside `modules`, `studies1`, `studies2`, `clients`, `generator`, `collision` and `routes`. It has a toolchain of its own, so it runs before the study's is entered |
| `.github/workflows/ci.yml` | `roots` in the matrix; `fetch-depth: 2`, so that the base is there to compare with |
| `scripts/change_routes.py` | The self-test refuses a workflow without the part, with a step that can be skipped, or without the base |

[`ci_trial.py`](../../agda/caf3/ci_trial.py) tried the patch on a clone. Its self-test refused eight weakened workflows. `all green` refuses a study change if the job failed, was cancelled, was skipped or is missing. A change to documents alone still runs no Agda job and is green. Both failure exits fail the job (section 5). Output: [`recorded/ci_trial.txt`](../../agda/caf3/recorded/ci_trial.txt).

| Cost, measured on this machine with 4 cores | |
| --- | --- |
| Fetching and building the toolchain with an empty store | 1 min 40 s, 6.3 GB |
| The audit of all 84 roots, toolchain present | 7 min 56 s and 8 min 44 s, in two runs. Nearly all is Agda checking the study |
| The inventory alone | under a second, without Nix |

So a cold job is about ten minutes here. **It hasn't been timed on GitHub's machines.** If it is the slowest part there, the roots can be split over two jobs, at the price of checking shared modules twice.

**To enable it**, on one branch:

1. Run `python3 agda/caf3/gate.py propose` on current main, and add a reviewed inventory line for each file that landed.
2. Apply the patch. If CI has changed meanwhile, `ci_trial.py` says so.
3. Run `python3 agda/caf3/gate.py check --base origin/main`.

CA11E and CA11G landed after the base, and have no lines yet. Step 1 will name their files.

To undo it, revert the patch. `agda/caf3/` then has no effect on any check.

## 8. What the verdict rests on, and its limits

- **CAF2's trusted boundary, unchanged:** Agda's checker for the compatible mode and its own reports, 14 of Agda's own modules, Nix and the pinned downloads. For compiled programs, also GHC, its runtime and the drivers.
- **`Agda.Builtin.Strict` adds one trusted module, for support alone.** It declares two primitives, `primForce` and `primForceLemma`, and no postulate.
- **The gate says what a module rests on, not that its theorem says the right thing.** It doesn't check what a support program chooses to force.
- **The kind is a reviewed claim.** The gate can't tell that a module marked `support` ought to be core.
- **Without `--base`, weakened lines aren't noticed.** The gate then says that it compared nothing. A pull request can also change the gate itself, as with every check in this repository.
- **Outside the four audited kinds only path, options and place are checked.**
- **A new pin** may need changes in the reader, as for CAF2.

## 9. Replay

From a clean clone, with Nix, Git and Python 3.12:

```sh
python3 agda/caf3/gate.py --self-test                                  # a second
python3 agda/caf3/gate.py check --base origin/main --result result.tsv # 9 minutes
python3 agda/caf3/mutants.py                                           # 3 minutes on 4 cores
python3 agda/caf3/ci_trial.py                                          # seconds, no Nix
nix-shell agda/toolchain.nix --run 'python3 agda/caf3/count.py'        # 3 minutes
agda/caf2/run.sh roots $(grep -v '^#' agda/ca10j/roots.txt)            # the baseline, 9 minutes
```
