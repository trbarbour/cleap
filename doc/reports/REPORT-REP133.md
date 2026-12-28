# Report: step REP133 (failing paths from the text of a query)

28 December 2026 · Claude for Timothy Barbour · Brief [REP133](../TASK-LEAN-AFTER-1201.md) (PR 1258) · Base `c0e7d49f` (PR 1257), which has [REP123](REPORT-REP123.md) (PR 1226) and [REP124](REPORT-REP124.md) (PR 1230) · Lean 4.36.0 · New module `Cleap/Bridge/REP133Text.lean` · Tests `Cleap/Tests/REP133Queries.lean`, `Cleap/Tests/REP133Client.lean` · Trace [REP133](../trace/REP133.md)

## 1. Answer

**The failing paths of a query can be read off its text, and they are all of its failures.** REP123 counts failures from a list of paths, but each path needed a proof by hand. Now `walk` goes through the text and lists the paths, and one theorem covers every text in the fragment of REP101. No proof about a single query is needed.

* **Exact** (`failures_iff`): an assignment is on a listed path exactly if the text gives nothing there. So no set of failures has more (`text_full`), and counts and failures together make up the world (`text_books`).
* **At every fuel:** the paths don't come from a run, so they also hold where a match was cut.
* **Disjoint** (`failures_apart`): the number of failures is a plain sum of products over what is unread.
* **The interval of REP114** is now too wide only by what the run hasn't counted yet of the other value (`text_high`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How it works

* **A path is split only where a bit is read.** The parts come from REP123's `meet`, which uses the runtime's own `addBinds`. So a part ends if its entries conflict, also through equalities.
* **A `let` is lazy.** The walk of its expression is handed on, and an unknown that nothing reads never splits a path.
* **Equal leaves are joined** (`tidy`). If a part gives nothing on all of its leaves, it is one path, whatever was read in it.
* **There is no fuel and no node budget.** The walk is by recursion on the text.

## 3. The tests

| Query | Assignments | `true`, `false` | Failing | Paths |
| --- | --- | --- | --- | --- |
| `hopeless` (REP107), with a match cut at fuel 0 | 8 | 2, 2 | 4 | 1 |
| `hopeful` (REP107), the same with a live branch | 8 | 3, 2 | 3 | 2 |
| `clash`: `x = y`, `y = z`, `x` true, `z` false | 16 | 4, 4 | 8 | 1 |
| `noClash`: the same with `z` true | 16 | 5, 4 | 7 | |
| `behind`: a failure behind `x = y` | 4 | 1, 0 | 3 | 3 |
| `every` (REP124), draws in both branches | 128 | 44, 24 | 60 | 6 |
| `wide` (REP123) | 2^28 | 2^25, 2^25 | 3 · 2^26 | 2 |

**The intervals after a run:**

| Query | Fuel 0 | Fuel 1 |
| --- | --- | --- |
| `hopeless` | 2 and 2, exact | 2 and 2, exact |
| `hopeful` | 2 to 3 for both values | 3 and 2, exact |
| `clash` | 0 to 8 for both values | 4 and 4, exact |
| `wide` | 2^25 and 2^25, exact | 2^25 and 2^25, exact |

* **The search alone** has closed 2 of the 4 failures of `hopeless` at fuel 0.
* **The indirect clash:** in `clash` no unknown is given two values. If the entries are written one after the other, 2 assignments seem to be left, where there is none (`clash_meet`).
* **Refused by an equality:** in `refused` of REP107 the two failing assignments are on no path of the search. Here they are listed.

**Controls:**

* **A live branch** (`live_refused`): nobody can prove that all of `c = false` fails in `hopeful`. It would be 4 failures, and there are 3.
* **Disjointness** (`sum_needs_apart`): for the two overlapping paths `c = false` and `d = false` the plain sum is 8, and 6 is right. `mass_apart` has disjointness as a premise, and the list from the text is proved to have it.

The whole test file is checked in about 4 seconds on this machine. No assignment is listed in it.

## 4. What is not claimed

* **The cost isn't bounded.** The walk is a decision tree over the bits that are read, so it can grow exponentially with them. Joining the leaves makes the list shorter, but not the walk.
* **The list isn't the shortest** one.
* **The fragment** is that of REP101: bits, `let`, `free`, `<|>`, matches, `=:=` and `&>`. No calls, and no unknowns of other types.
* **The agreement of the program with its text** is a premise. In the tests `late_agreement%` of REP124 proves it.
* **First unmet obligation:** unknowns of nested types. REP123's `meet` has them already, but the texts don't.

I propose no change to the library now.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,364 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 100,219 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP133Client
```

The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
