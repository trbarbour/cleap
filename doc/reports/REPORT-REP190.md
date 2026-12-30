# Report: step REP190 (two fuels and generated recursive paths)

30 December 2026 · Claude for Timothy Barbour · Brief REP190 of the work packages after #1508 (`TASK-LEAN-AFTER-1508.md`, #1570) · Base `001d878051e87f7514eb0b44309bd2989dde4260` (`main` with #1569), which has [REP157](REPORT-REP157.md), [REP168](REPORT-REP168.md), [REP178](REPORT-REP178.md) and [REP179](REPORT-REP179.md) · Lean 4.36.0 · New modules `Cleap/Bridge/REP190Fuels.lean`, `Cleap/Bridge/REP190Paths.lean` · Tests `Cleap/Tests/REP190Client.lean` · Trace [REP190](../trace/REP190.md)

## 1. Answer

**Both parts are proved.** They are independent, and each has its own module.

1. **With both fuels the recursive text covers `callingDeep`**, at every fuel and place and for all inputs, open or not (`callingDeep_follows`). The new text contains step REP157's and step REP178's texts on bits, with the same programs. So nothing older is lost, and the call rule no longer asks that the called branches use no fuel.
2. **A path of the search of a generated query with an unknown number has the tag of step REP179**: its number, and a bit for exactly the draws that it used. Its weight is 2^k for the k draws that it left open. **The weights of the answers are the solutions**: 4 for `anyGated` on 0 to 3, and not 15. This is proved for every recursive text of step REP157 with an unknown number, at every fuel and budget (`answers_between`, `total_exact`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Two fuels

Step REP178 found that a match on a parameter takes a unit of fuel when it opens an unknown, and that its branches run on the rest. Step REP157's text gave them all the fuel. The new `Text` has a joined match (`test`), `enter` for a match of its own and `leave` for a branch with the caller's fuel. A call begins with all the fuel that is there.

* `old_run`: each text of step REP157 is one here, where each match is one of its own.
* `called_run`: each text of step REP178 on bits is one here, for any arguments. `Writes.call` is the call rule that follows from it. A pair has no such text (`no_pairs`).
* `Rec.follows`: the generator's equations give agreement, as in step REP157.

**Inputs that are there, and inputs that the search opens** (`rows`). All bits are `true`, and `c` is a cut:

| Number | Bit `b` | Fuel 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- | --- |
| 1, there | known | c | true | true | true | true |
| 1, there | unknown | c | **c** | **true** | true | true |
| 1, unknown | known | c | **c** | **true** | true | true |
| 1, unknown | unknown | c | c | c | true | true |
| 2, unknown | unknown | c | c | c | c | true |
| 0, unknown | unknown | c | true | true | true | true |

`Rec.run_says` proves a fuel from which on nothing is cut, for every text. For `callingDeep` it is 2 for a number that is there, from 1 on, and `d + 2` for an unknown number `d`, from 1 on (`fuels_needed`). The table shows that no less is enough for 1 and 2. With less fuel the program says the meaning or is cut, so it is never wrong.

**The control.** The older text of `callingDeep` is refused here too (`one_fuel_fails`). It says `true` at fuel 1 where the program is cut.

## 3. From a path to its tag

`anyGated` is `let n := free; gated n true`. At every fuel its program is step REP168's with an unknown number (`anyGated_ask`). Its search finds the number one `succ` at a time, with the draws in between.

* **A path decides nothing but its number and draws for that number** (`path_asks`). This is said for an assignment: if it has the number `d` and satisfies the path, then each entry is a part of `d` or a draw for `d`.
* `fits d D` is a computed check that the path `D` belongs to `d`. `seen d D` is the tag: `d` with the bits, and `none` for a draw that wasn't used. **An assignment of step REP179's one world is on the path exactly if the path fits its number and shows its draws** (`tag_iff`).
* **`all_paths`**: each assignment is on exactly one path of a round, whatever the fuel and the budget. So the weights add up to the assignments for `d`.
* **`answers_between`**, `failed_between`: answers and failures are never more than there are, and what is missing is on a path that is cut or waits. If no such path fits `d`, the counts are exact (`answers_exact`). From fuel `d + 2` on no cut path does (`cut_none`).

The paths of `anyGated` at fuel 4, with `t` and `f` for the bits, and `_` for a draw that wasn't used:

| Path | Tags for the numbers 0 to 3 | Weight |
| --- | --- | --- |
| answer | 0 | 1 |
| answer | 1 t | 1 |
| answer | 2 t t | 1 |
| answer | 3 t t t | 1 |
| fails | 1 f; 2 f _; 3 f _ _ | 1 + 2 + 4 |
| fails | 2 t f; 3 t f _ | 1 + 2 |
| fails | 3 t t f | 1 |
| cut, twice | none: at least 4 | 0 |

**A path that fails can have several tags**, because `gated` looks at a draw before it goes on with the number. A path that found the number has one at most (`fits_one`).

## 4. Counts

The assignments for 0 to 3 on the paths, by fuel (`fuels`). They are step REP168's tallies, which it found by going through all assignments:

| Fuel | `true` | Failing | Open | Sum |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 15 | 15 |
| 1 | 1 | 0 | 14 | 15 |
| 2 | 2 | 7 | 6 | 15 |
| 3 | 3 | 10 | 2 | 15 |
| 4 | **4** | **11** | **0** | 15 |

* **The runtime's flag isn't enough.** At fuel 4 the search still reports a cut, because there are larger numbers (`solutions`). Nothing for 0 to 3 is cut.
* **Repeated numbers** (`repeated`). For the list 1, 1, 2 the path of 1 has its tag twice. The sum is 3, and 2 without the repetition.
* **Cuts and failures** (`cut_refused`). At fuel 1 the solution for 1 is on an open path and no path fails.
* **Padding** (`padded`). If every path is given all three draws of the list, the four answers count for 8, 4, 2 and 1. That is the 15 of step REP179's naive world. It is refused, since a tag has only the draws of its own number.
* `step`, which gets a draw of its caller, has 25 and 17 on 0 to 2, as in step REP179.

## 5. What is not claimed

* The number is unknown, but a count is for a number or a finite list. No fuel serves all numbers.
* `Spare` is a premise: the caller's label 0 is the number's, and no argument of the call is drawn there (`not_spare`).
* The runtime's result has the answers (`reported`), and only a flag for the paths that are cut. The exact count uses step REP24's `round`, which lists them.
* **First unmet, part one:** a reader. `deepT` is written by hand, though its called body is what `joined%` reads, and the proof is by hand. `recursion%` and `recursion_agreement%` still give and prove the older text only.
* **First unmet, part two:** the same for paths of a text with two fuels, such as `callingDeep`. It needs `run_along` and step REP168's `Kept` for the new text. The equality of the query with step REP168's program is proved for `anyGated` by hand.

I propose no change to the library.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (4,044 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 116,941 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP190Client
```

The three modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
