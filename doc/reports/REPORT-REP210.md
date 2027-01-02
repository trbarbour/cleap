# Report: step REP210 (counts for a generated definition)

1 January 2027 · Claude for Timothy Barbour · Brief REP210 of the work packages after #1635 (`TASK-LEAN-AFTER-1635.md`, #1702) · Base `b89a8f2a82032568907d006db9ce221a1d32dafa` (`main` with #1700), which has [REP190](REPORT-REP190.md), [REP200](REPORT-REP200.md) and [REP201](REPORT-REP201.md) · Lean 4.36.0 · New module `Cleap/Bridge/REP210Count.lean` · Test `Cleap/Tests/REP210Client.lean`, with two queries in `REP210Queries.lean` · Trace [REP210](../trace/REP210.md)

## 1. Answer

**The counts of `callingDeep` now come from its definition.** The text is `fuels% callingDeep`, and the proof that the generated program follows it is `fuels_agreement% callingDeep`. Both are step REP200's. `query_ask` turns them into the program that step REP201 counts (`query_call`), so the text isn't written by hand.

For the numbers 0 to 3 there are again **4 assignments for `true`, 8 for `false` and 18 failures** (`exact`). These are all 30 assignments of the number and its draws. They say nothing of larger numbers.

**The bounds hold whichever fuel is short** (`bounds`). They are theorems for every number, every budget and every choice of the fuels below.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The fuels apart

The generated program has one fuel `n`, and uses it for three things. `spread` gives each its own:

* `l` constructors of the unknown number can be opened;
* `F j` has two fuels for the matches, where `j` more constructors can be opened: one for a joined match, and one for its caller.

The match on the answer has a fourth, `c`. `spread_run` and `ask_run` prove that the generated program is the case in which all are equal. `reads` proves that with any fuels the program asks only for the number and the draws, and says what the text means or is cut. All of step REP201's counting theorems need just that. With one fuel, `Enough` is step REP190's `found` (`enough_found`).

The table has the 30 assignments for 0 to 3 as `true`, `false`, failed, cut (`short`). The match on the answer has one unit.

| Constructors | Matches 0 | Matches 1 | Matches 2 or 3 |
| ---: | ---: | ---: | ---: |
| 0 | 0, 0, 0, 30 | 0, 0, 0, 30 | 0, 0, 0, 30 |
| 1 | 1, 1, 0, 28 | 1, 8, 14, 7 | 1, 8, 14, 7 |
| 2 | 1, 1, 0, 28 | 1, 8, 17, 4 | 2, 8, 17, 3 |
| 3 | 1, 1, 0, 28 | 1, 8, 18, 3 | 3, 8, 18, 1 |
| 4 | 1, 1, 0, 28 | 1, 8, 18, 3 | 4, 8, 18, 0 |

What is missing is always cut. No answer or failure is ever too many.

**In `callingDeep` the caller's fuel costs nothing**, because all its matches are joined. So its column is for the fuel 0. To see that fuel run short, `caller_short` has a small text with one match of each kind, written by hand. With either one missing, assignments are cut.

## 3. Draws that meet

* **One draw for two bits** is right, and is counted once. The query `sameTwice` gives the same unknown bit to both bits of `swap`. For 0 and 1 it has 3, 3 and 4 assignments, and with two draws 5, 7 and 8 (`shared`).
* **The number's own unknown as the bit** is wrong (`clash_wrong`). The program finds 0 and 3, the text has 2 and 2, and nothing is open.

## 4. Where `Free` suffices, and where more is needed

`Free` says that the place of the number is no draw.

| Claim | Premise |
| --- | --- |
| the bounds, with any fuels | `Free` for the number |
| no cuts | also `Enough`: more constructors than the number has, and the cost of each match where it stands; and a unit for the answer |
| the counts are exact | also nothing open for these numbers |
| each path counts once | also a list without repetition (`one_tag`) |

For the list `[1, 1, 2]` the count is 3, since positions are counted. The path for the number 1 has two tags there, and one in `[1, 2]` (`repeated`). `fits_one` needs only `Free`, where step REP190 asked for `Spare`.

## 5. What is open

**First unmet obligation:** two unknown numbers in one call, as in step REP201. The number has one place here.

I propose no change to the library, and there is no decision for Tim.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (4,368 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 121,723 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. No proof of the test takes one second.

```sh
lake build Cleap.Tests.REP210Client      # under 10 s after its imports
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
