# Report: step I29 (can local checks detect generated-list conflicts before a refresh?)

24 December 2026 · Claude for Timothy Barbour · Brief: "I29" in `doc/TASK-LEAN-PARALLEL-478.md` · Scripts `scripts/i29/` · Trace `doc/trace/I29.md` · Base: `b3d205366e05fb6bdd29e8cdbfbea76871676dc2`

Offline only. The queue, CI, the checks and every existing script are unchanged. No refresh, no push to another branch, no credentials.

## 1. Answer

**Yes, and the cheapest check is enough in nearly every case.**

- On the 37 merges made on the branches of rounds 3.16 and 3.17, six needed a repair. The preflight names all six, with exactly the files that were repaired, and raises no false alarm on the other 31.
- In all 37, the textual merge **as GitHub makes it** already gives the same answer. It takes 0.3 seconds and no Lean. Generating the lists as well takes 2 to 5 seconds, or 10 to 13 when the inventory program must be built first.
- Six of the fourteen Lean changes had such a conflict at the front of the queue. **None of the six showed against `main` when the change became ready. All six showed against the changes that were ready before it.**
- "A clean merge that is wrong" (3.16) came from the *local* merge, which `.gitattributes` tells to keep the lines of both sides in any order. GitHub's merge of the same commits reports a conflict.

**Recommendation.** Run the text check at readiness, against `main` *and* against each change ahead in the queue. Generate the lists once, on the author's own head before it is submitted, and again only where the text check reports a conflict. Nothing new is needed at the front, where `scripts/integrate.py` and CI already do the work. This is advice: adopting it would change how the queue is run.

## 2. What the preflight does

`scripts/i29/preflight.py BASE HEAD`:

1. Merges the two as GitHub does, without attributes.
2. If a file conflicts, makes a trial that keeps the lines of both sides, but only in generated files and in the three hand-written lists that the tools check (`Audit/Library.lean`, `Audit/Inventory.lean`, `CleapTests.lean`), where both sides only add lines.
3. Unpacks the merged tree into a scratch directory and asks **that tree's own tools**: `lake exe inventory` and `scripts/gen-e3-company.py --check`. It also looks for a module that `CleapTests.lean` imports twice.
4. Lets the tools write there, asks again, and reports.

| Answer | Meaning | Likely cost of the repair |
| --- | --- | --- |
| CLEAN | Nothing to repair in the lists that it knows | none |
| REWRITE | The tools repair everything | One command. The review stays if only the inventory's three files change (rule 5 of `doc/CHECKS.md`); the company modules aren't among them, so they need a new review |
| JOIN | Hand-written lists conflict, both sides only add, and the trial passes | A person joins them, then the same command; a new review |
| PERSON | Anything else | A person looks |
| UNKNOWN | An input is missing | Run again where it is available |

The report names each affected file, what each side added, the landings on `main` that did it, and the commands to repeat it. `--json` gives the same for a program. It holds no time, so the same commits give the same bytes.

**What keeps it read-only.** Git's new objects go to a scratch store, not to the clone. `test_repeat` compares every file of the clone, `.git` included, before and after. The tools run without the caller's environment, so without a token. They are programs of the merged tree, so use the preflight for branches of this repository only.

## 3. The historic cases

`scripts/i29/cases.json` freezes 37 merges and 33 landings: every merge on the branch of each change in the tables of 3.16 and 3.17. `scripts/i29/replay.py --freeze` makes the file again from the history. The truth of a case is the merge commit that somebody made: which paths conflicted, and where the commit differs from git's own merge. It doesn't come from the preflight.

| Change | Merge commit | Files repaired | Wrong and unreported after a local merge | Answer |
| --- | --- | --- | --- | --- |
| 446 (REP3, onto REP2's branch) | `f85592fe4c` | All six | `AuditAllImports`, `InventoryExamples` | JOIN |
| 462 (M15) | `0587e9e83a` | The inventory's two | none | REWRITE |
| 469 (M14) | `f77c6aab55` | The inventory's two | none | REWRITE |
| 464 (REP4) | `c25ebb0fed` | All but `Library` | none | JOIN |
| 465 (REP5) | `a29f568525` | All six | `AuditAllImports`, `InventoryExamples` | JOIN |
| 466 (REP7, onto REP5's branch) | `1e4bb4b28f` | All six | `AuditAllImports`, `InventoryExamples` | JOIN |

"All six" are `Audit/InventoryExamples.lean`, `Cleap/Bridge/AuditAllImports.lean`, `E3CompanyV5.lean`, `E3CompanyV7.lean`, `Audit/Library.lean` and `CleapTests.lean`. 446 is the inventory that was out of order. The other 31 needed no repair, for example 457 (`815bb5de81`) and, as unrelated changes, the Agda ones.

**The trial's text.** For the inventory's files it equals the commit byte for byte in all six cases. In the four JOIN cases the hand-written files and the company modules hold the same lines as the commit, but some in another order. No tool checks the order of a hand-written list, and the company modules follow the order of `CleapTests.lean`. So the trial shows that a join works, and isn't the join.

**When could each have been seen?** By text alone, with each branch as it was at its first readiness:

| Lean changes | Against `main` then | Against the changes ready before it and not landed | At the front |
| --- | --- | --- | --- |
| 446, 462, 464, 465, 466, 469 | nothing | the same files as at the front | conflict |
| 434, 443, 445, 447, 457, 459, 460, 472 | nothing | nothing | nothing |

The conflicting owner came out too: 443 for 446, 460 for 462, 460 and 462 for 469, 457 for 464, 457 and 464 for 465, and those with 465 for 466. This costs 0.3 seconds for each change ahead. The readiness times come from the log, to the minute.

## 4. Made-up cases

`scripts/i29/test_preflight.py`, on a disposable clone of the base. **All of these are synthetic.**

| Case | Test | Answer | Does the text alone see it? |
| --- | --- | --- | --- |
| Two examples side by side, either first | `test_orders` | REWRITE, the same result both ways. One of the two is wrong in order only | yes |
| Two examples far apart | `test_apart` | CLEAN | - |
| Two test modules side by side, either first | `test_company` | JOIN; the two orders give different company modules | yes |
| Company modules not written again by the author | `test_company_forgotten` | REWRITE | **no** |
| One side edits a company client, the other the test root | `test_company_client` | CLEAN | - |
| One side puts a module above the audit, the other imports it | `test_import_graph` | PERSON | **no** |
| An entry left out | `test_omitted` | PERSON | **no** |
| One module listed twice, in two places | `test_duplicates` | PERSON | **no** |
| A company module deleted | `test_deleted` | REWRITE | **no** |
| One of the inventory's own lists deleted, which it won't make from nothing | `test_deleted` | PERSON | **no** |
| A header that can't be read, in a hand list, an inventory list or a company module | `test_headers` | PERSON; REWRITE if a tool can still make the file | **no** |
| A file that a tool reads is deleted, so that the tool stops | `test_tool_stops` | PERSON | **no** |
| A list committed with other line endings | `test_line_endings` | REWRITE | **no** |
| Both sides add a definition at one place of a source file | `test_source_beside_source` | PERSON, since no tool checks such a join | yes |
| An Agda or a document change | `test_unrelated` | CLEAN | - |
| An edit on both sides; changed and deleted; a list that no longer compiles | `test_person` | PERSON | the first two |
| A commit or its files missing, a head that has landed, no Lean, another Lean | `test_unavailable` | UNKNOWN | - |
| Lean installed by elan; elan without that toolchain | `test_elan` | found without starting elan; UNKNOWN, and nothing is downloaded | - |
| `BASE` moves during the run | `test_base_moves` | UNKNOWN | - |
| Run three times | `test_repeat` | The same bytes, the clone untouched | - |

`test_judge` also tries 1,280 combinations of the facts: CLEAN is given only when nothing is wrong. Four faults put into the preflight on purpose (objects written to the clone, a moved base ignored, an edit taken for an addition, the company tool not run) each made a test fail. So did undoing each of the first five repairs that came out of the review of this change: a cache named by a relative path, a deleted company module, imports counted by the look of a line, Python's compiled files written to the checkout, and a replay that passed with a wrong answer.

**Why the text was enough in the history.** The generated lists are sorted. If both sides are sorted and only add lines, two additions at one place conflict, and two at different places stay in order. What is left is a fault that the head has by itself (a file not written again, an entry left out), a duplicate in two places of a hand-written list, and the import graph. The first kind belongs on the author's machine. The other two didn't occur in these rounds. This is an argument about git's merge, not a proof.

## 5. What it misses

- **A test module that `CleapTests.lean` doesn't import.** No tool of the repository says so either.
- **Lean that compiles on each side and not together.** `test_known_misses` holds an example with a renamed definition. The preflight compiles nothing of the change, so it never replaces CI, and says so in each report.
- Pins, coverage, the registration check and the classical-free lists. They need the built tree.
- A fault that `main` has already would be reported as if the change had it.
- The order of a hand-written list.

The history here is two rounds of one day, with six conflicts in all. No false alarm in 37 doesn't mean there will be none.

## 6. Cost and gain

| | Seconds |
| --- | ---: |
| Text alone | 0.3 |
| With the lists, no conflict | 2.1 to 2.3 |
| With the lists and a trial | 4.8 to 5.1 |
| First run after a hand list, the build file or the toolchain changed | 10 to 13 |

Measured on a machine with 4 cores, one run at a time. The program is built once for each version of the hand-written lists and kept with `--cache`.

What it could have saved in these rounds is a matter of order and not of runs. The four JOIN changes (446, 464, 465, 466) needed a join and a second review whatever was known. Known at readiness, the join could have been made while the change ahead was being tested, as the integrator did for REP7, where 3.17 says that it saved the wait of one more round. The two REWRITE changes cost nothing extra: the queue's script already refreshes them.

## 7. Recommendation

1. **At readiness, the text check, against `main` and each change ahead.** It costs almost nothing, and in these rounds it would have named every later conflict and its owner. Against `main` alone it would have found none.
2. **Before submission, the lists once on the author's own head**: `lake exe inventory` and `python3 scripts/gen-e3-company.py --check`, which the rules ask for already. This is where the faults that the text can't see belong.
3. **At the front, nothing new.** After a merge that GitHub calls clean, the lists were right in 31 of 31 cases, and CI checks them anyway.
4. **After a local merge of `main`, always run the tools**, as rule 4 of `doc/CHECKS.md` says. In three of the six cases git reported nothing about lists that were wrong.

Whoever adopts this should decide who runs point 1: each thread would need to know the queue, and the integrator already does. No change is made here.

## 8. Checks

| Command | Result |
| --- | --- |
| `scripts/i29/test_preflight.py` | 26 tests pass, about 100 seconds |
| `scripts/i29/replay.py` | every frozen case as expected: conflicts, files and answer, about 75 seconds |
| `MYPYPATH=scripts:scripts/i29 python3 -m mypy --strict scripts/i29/*.py` | no errors |
| `scripts/check-trace.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh` | pass |

Lean 4.36.0 from its release was used to build the inventory program, and nothing else. Left to CI: the Lean suite, which runs because files under `scripts/` are added. CI doesn't run the scripts of this step.

**What is trusted:** git's merge with an empty attribute source as GitHub's, as in `scripts/integrate.py`; the inventory's own statement that it reads its examples from the entry files and not from the compiled list; the log's times.

**Difference from the brief:** none in scope. The brief's case "out of order despite a clean merge" is clean only for a local merge (section 1).
