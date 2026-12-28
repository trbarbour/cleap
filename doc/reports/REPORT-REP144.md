# Report: step REP144 (nested failure paths)

28 December 2026 · Claude for Timothy Barbour · Brief [REP144](../TASK-LEAN-AFTER-1258.md) (PR 1314) · Base `be9e3a71` (PR 1312), which has [REP133](REPORT-REP133.md) (PR 1272) and [REP77](REPORT-REP77.md) · Lean 4.36.0 · New modules `Cleap/Bridge/REP144Walk.lean`, `Cleap/Bridge/REP144Runs.lean` · Tests `Cleap/Tests/REP144Queries.lean`, `Cleap/Tests/REP144Client.lean` · Trace [REP144](../trace/REP144.md)

## 1. Answer

**REP133's walk works for unknown pairs of bits, and for every nested finite type.** The pair was asked for. The proof is by recursion on the type, so it covers products, options and types inside each other without extra work.

* **Exact** (`failures_iff`): an assignment is on a listed path exactly if the text gives nothing there.
* **Disjoint** (`failures_apart`): no assignment is on two paths, so the number of failures is a plain sum of products (`dead_mass`).
* **Shared projections are one place.** However often `p.1` is taken out of `p`, the walk splits on it once (`twice_path`).
* **An indirect conflict is found**, also if it goes through the projections of another binding (`clash_paths`).
* **A cut isn't taken for a failure** (`never_iff`, `cut_isnt_failure`). With the list, what a run leaves open is only values that it hasn't counted yet (`left_open`).

**Limit:** this is about the texts of REP77. The generated queries with pairs were compared with them by counting, not by a proof of agreement.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How it works

* **The texts** are those of REP77: a match on an unknown gives names to its fields, and a name is a place in the unknown. So a projection taken twice is the same place, with no rule for it.
* **One more entry** (`post`) goes through the runtime's own `addBind`. Conflicts through equalities are found there. REP123's `meet` can't be used, since an entry about a field doesn't fit the types without the constructor above it (`alone_unfit`).
* **Two unknowns that differ** (`differ`) are the new part. REP133 needed only two bits. Here the constructors differ, or they are the same and the fields differ, first at one place. The fields before that place are made equal, so the paths are disjoint.
* **Fuel** (`trim`): REP77's term has none, so a cut could not be tested. Now a search takes at most `n` matches one below another, and the next one is `cut`. At the depth of the text nothing is cut (`cut_left`).

## 3. The tests

**Small worlds.** The number of failing assignments from the paths, against a count of all inputs one by one:

| Text | Assignments | `true`, `false` | Failing, by paths | Failing, one by one |
| --- | --- | --- | --- | --- |
| `clashT`: the first bits of `p`, `q` and `r` are equal, `p.1` true, `r.1` false | 128 | 32, 32 | 64 | 64 |
| `liveT`: the same with `r.1` true | 128 | 40, 32 | 56 | 56 |
| `wholeClash`: `p = q` and `q = r` as pairs, `p.1` true, `r.1` false | 64 | 0, 0 | 64 | 64 |
| `wholeLive`: the same with `r.1` true | 64 | 2, 0 | 62 | 62 |
| `twiceT`: `p.1` taken out twice | 4 | 1, 2 | 1 | 1 |
| `equalS` (REP77): a pair inside an option | 30 | 5, 5 | 20 | 20 |
| `againS` (REP77): nothing fails | 6 | 5, 1 | 0 | 0 |

For `liveT`, `wholeLive` and `equalS` each assignment was also looked up: it is on one path if it fails, and on none otherwise (`small_matched`).

**Failure and cut.** What the 128 assignments of `liveT` give, by fuel:

| Fuel | A value | Failure reached | Cut, and the text fails | Cut, and the text has a value | Interval of `true` |
| --- | --- | --- | --- | --- | --- |
| 2 | 0 | 0 | 56 | 72 | 0 to 72 |
| 3 | 64 | 32 | 24 | 8 | 32 to 40 |
| 5 | 64 | 56 | 0 | 8 | 32 to 40 |
| 6 | 72 | 56 | 0 | 0 | 40, exact |

* **A run can't tell the fourth column from the fifth.** The paths can: they give 56 failures at every fuel.
* **The clash at fuel 3** still has a cut match, and its counts are exact all the same, 32 and 32. What is cut there only fails.
* **A spent budget** is the other way to be incomplete. With enough fuel and 12 nodes the interval of `true` is again 32 to 40, and with 13 nodes it is exact.

**A large world.** With 11 more pairs that nobody reads there are 2^29 assignments. One path covers the 2^28 that fail, and the counts are exact at 2^27 each. No assignment is visited (`wide_paths`, `wide_count`).

**Controls:**

* **A live branch** (`live_refused`): nobody can prove that all of `c = false` fails in `liveT`. It would be 64 failures, and there are 56.
* **A cut as a failure** (`cut_isnt_failure`): some assignment is cut at fuel 3 and has a value later.
* **Entries one after the other** (`clash_entries`): the clash seems to leave 16 assignments, where there is none. `addBinds` refuses it.
* **Disjointness** (`sum_needs_apart`): for two overlapping paths the plain sum is 4, and 3 is right.

**Generated queries.** `clash` and `live` are `@[logic]` definitions with `free : Bool × Bool`. Their searches count the same as the texts: 32 and 32, 40 and 32 (`generated`). The generator has no `=:=` for whole pairs, so those equalities are tested in the texts only.

The test file is checked in about 30 seconds on this machine. Most of it is the kernel's work on the deepest names of `liveT`.

## 4. What is not claimed

* **The cost isn't bounded.** The walk is a decision tree, and an equality of two large types adds a path for each place where they can differ. A pair has 4 such paths.
* **The list isn't the shortest** one.
* **The fuel is that of `trim`**, not the generator's. A generated query is cut at other places.
* **The texts** have matches on unknowns, equalities of unknowns, results and failures. A `let` of a computed pair must be written out first.
* **First unmet obligation:** a proof that a generated query with unknown pairs follows its text. REP101's texts and `late_agreement%` have only bits.

I propose no change to the library.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,496 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 103,745 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP144Client
```

The four modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
