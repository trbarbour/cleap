# Report: step REP156 (generated pairs and failure paths)

29 December 2026 · Claude for Timothy Barbour · Brief REP156 of the work packages after #1314 (`TASK-LEAN-AFTER-1314.md`, #1379) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` (`main` with #1375), which has [REP144](REPORT-REP144.md) (#1337) · Lean 4.36.0 · New modules `Cleap/Bridge/REP156Pairs.lean` and `Cleap/Bridge/REP156Runs.lean` · Tests `Cleap/Tests/REP156Queries.lean` and `Cleap/Tests/REP156Client.lean` · Trace [REP156](../trace/REP156.md)

## 1. Answer

**The generated program of a query with an unknown pair now follows a typed text by proof.** Step REP144 had only compared their counts. So its failing paths are the failures of the generated program itself, and the counts that they close are its counts.

* **Agreement** (`Follows`): the program is one definite term at every fuel and under every supply, with the same unknowns, projections, equality constraints and labels. Seven programs are proved so, among them `clash` and `live` of step REP144.
* **The relation of the two fuels** (`fuels_agree`): if the generator's fuel is at least 1 and the text's fuel is at least its depth, both say the same for every assignment. At other fuels one of the two may say `cut`, and nothing else can happen (`fuels_any`).
* **Failures** (`never_query`): an assignment never gives a value in the program exactly if it is on a failing path of the text. A cut isn't one.
* **Direct counts and paths agree** in all six cases that were listed input by input.

**Limit:** the agreement is proved query by query. A small tactic applies the rules, but the query's text is written by hand, and there is no reader like `late_agreement%` for pairs. That is the first unmet obligation.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How it works

`Query` is a small language for such queries: matches on a bit, a match on a pair, `(a =:= b) &> q`, `(a =:= true) &> q`, results and `fail`. A bit is an unknown bit or a projection of an unknown pair. Three things are read from a query:

| Reading | What it is | Theorem |
| --- | --- | --- |
| `Query.eval` | what it means, with no search in it | |
| `Query.src` | its text for step REP144's walk | `src_eval`: it says what the query means |
| `Query.run` | the generator's term | `run_sem`: it means what the query means, or `cut` without fuel |

`Follow` has one rule for each constructor of `Query`, and `Follows q b` says that the generated program `q` is the term of `b`. The rules use step REP76's theorem about the generator's matches.

**What the generator does with a pair**, as the rules state it:

* **Labels.** The unknowns take the first ones, in their order. Then each equality takes one. In a match the branch for `false` comes first. A projection takes none.
* **A projection** first asks for the pair and then for its bit. It costs no fuel. Inside `match p with | (a, b) => …` the generator takes `p.1` for `a`, and doesn't ask again.
* **An equality** of a place with itself is dropped. Otherwise it is one constraint, below the projections.

## 3. The two fuels

The generator's fuel is spent at a match, and each branch gets all of it. The fuel of the text is spent along the path. So one unit of the first is enough for any query of this language, and the second needs the depth. For `conflict`, whose text has depth 7, the number of its 8 assignments for which both say the same (`fuel_table`):

| Generator's fuel | Text at 0 | at 3 | at 6 | at 7 | at 8 |
| --- | --- | --- | --- | --- | --- |
| 0 | 8 | 2 | 1 | 0 | 0 |
| 1 | 0 | 6 | 7 | 8 | 8 |
| 2 | 0 | 6 | 7 | 8 | 8 |

## 4. The comparisons

**Direct counts** go through all inputs with the meaning of the query. **Paths** are the sum of products of step REP144.

| Query | What it tests | Inputs | `true`, `false` | Failing, directly | Failing, by paths |
| --- | --- | --- | --- | --- | --- |
| `twice` | `p.1` read twice, two unknowns never read | 32 | 8, 8 | 16 | 16 |
| `opened` | a match on the pair, and `p.1` below it | 4 | 1, 1 | 2 | 2 |
| `conflict` | `p.1 = p.2`, `p.1` true, `p.2` false | 8 | 2, 2 | 4 | 4 |
| `exchanged` | the same with the first two equalities exchanged | 8 | 2, 2 | 4 | 4 |
| `clash` (REP144) | a conflict through three pairs | 128 | 32, 32 | 64 | 64 |
| `live` (REP144) | the same with a live branch | 128 | 40, 32 | 56 | 56 |

* **Shared projections.** The paths of `twice` have `p.1` once, and nothing about the unread unknowns (`twice_paths`).
* **Indirect conflicts.** The branch of each conflict is one path (`conflict_paths`). `live` has the five paths of the text that step REP144 wrote by hand (`hand_paths`), although the new text opens a pair at each projection.
* **A cut.** `live` at fuel 0: the interval of `true` is 0 to 72, since the 56 failures are off already. At fuel 1 it is 40, exact. With fuel 1 and 6, 7, 8 and 12 nodes it goes from 0 to 72 over 0 to 40 and 32 to 40 to 40 (`live_rows`).
* **Unused coordinates.** With eight more pairs that nobody reads there are 2^19 assignments. One path covers the 2^18 that fail, and the counts are exact at 2^17 each (`wide_rows`). No assignment is listed.

**Controls:**

* **Another order** (`order_refused`): the program of `conflict` provably doesn't follow the query of `exchanged`, although both have the same counts and the same paths. So the agreement says more than the counts.
* **Other labels** (`label_refused`): with labels that start one later the agreement is false.
* **A cut as a failure** (`cut_isnt_failure`): some assignment is cut at fuel 0 and has a value at fuel 1.

## 5. What is not claimed

* **The searches aren't the same.** `(x =:= true)` is an equality in the program and a match in the text. `live` is done after 12 nodes and its text after 13. The theorems are about what each assignment gives.
* **The fragment** has bits and pairs of bits, with no recursion, no `<|>`, no call and no `let` of a computed value. The result is a known bit. A query that returns `p.1` itself is outside, since its answer can be an unknown.
* `=:=` for whole pairs doesn't exist in the generator, so no such query is tested.
* **First unmet obligation:** a program that reads the query from the definition and writes the proof, as `late_agreement%` does for bits. The rules are there, one for each constructor.

I propose no change to the library.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,608 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 107,095 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP156Client
```

The test file is checked in about 9 seconds on this machine. The four modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No library module, command, setting or CI file changed.
