# Report: step REP129 (seven fields need 6,399 orders)

28 December 2026 · Claude for Timothy Barbour · Brief REP129 in `doc/TASK-LEAN-AFTER-1201.md` (PR 1258) · Base `a8f3e7f7222c973f08e442237c1d0f58d0a20b46` (`main`), with steps REP127 (#1300) and REP128 (#1299) · Lean 4.36.0 · Test `Cleap/Tests/REP129Join.lean` · Script `scripts/rep129/pairs.py` · Trace [REP129](../trace/REP129.md)

## 1. Answer

**Seven fields need at least 6,399 orders** (`next_bound`). The theorem has no premise about lists, order or tables. No 1,959 tails are enough (`not_enough`), because a table with two extra lists doesn't exist (`no_final`). The fixed orders are now between **6,399 and 6,433**. The lower bound was 6,398.

| Step | Part of the proof |
| --- | --- |
| REP109 to REP112, REP117 | 1,959 tails would give a table with two extra lists in one of seven sizes |
| REP121, REP127, REP128 | a part for six fields can lack 3 lists of four fields, 14 of five and 21 of six, and no others |
| REP126, REP131, REP131B | no table has two extra lists that go with those |
| this step | the join, and an independent count of the pairs |

The brief asks for the reduction under premises. That is `covered`, and its premise `Complete` is a theorem now (`complete`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The reduction

`Complete L` says that a table for six fields which lacks one list of four fields or more, and has no other surplus, lacks a list of `L`. Take a table for the seven fields `0` to `6` that lacks two lists `p` and `q`, where each has a field that the other hasn't. Leave out a field of `p` alone. The rest lacks only `q`, with the names of six fields, so `q` is in `L`. This holds for every field of one list alone. `normal L s` is the list of all pairs of size `s` that pass, and **`covered`** proves that the pair is in it, for any `L`.

**With step REP119** (`covered_run`): if all parts that have neither all of `p` nor all of `q` are tight, the common fields are in one of the four runs of that step. This premise (`Cut`) stays explicit. The bound doesn't use it.

## 3. The counts

Pairs up to an exchange of the two lists and the mirror image (`counts`):

| Fields of `p`, `q`, common | 4,4,1 | 4,4,2 | 4,4,3 | 5,4,2 | 5,4,3 | 5,5,3 | 6,4,3 | Sum |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| All pairs | 2 | 4 | 60 | 30 | 120 | 186 | 336 | |
| **Different ones** | 1 | 1 | 16 | 15 | 60 | 49 | 168 | **310** |
| Pairs in a run | 2 | 4 | 34 | 26 | 92 | 90 | 252 | |
| **Different ones in a run** | 1 | 1 | 9 | 13 | 46 | 24 | 126 | **220** |

These are the numbers of step REP121's script.

**A second way to count** (`fixed`). No pair is its own mirror image, and none is its own exchange. With sizes 4,4,1, 4,4,3 and 5,5,3 there are 2, 4 and 10 pairs that are their own mirror image after an exchange, and 2, 2 and 6 in a run. So with lists of the same length the number of different pairs is (all + those) / 4, such as (186 + 10) / 4 = 49 and (90 + 6) / 4 = 24. With lists of different length it is half of all, such as 336 / 2 = 168. All fourteen numbers agree. The program `scripts/rep129/pairs.py`, which shares no code with the Lean file and counts orbits, gives the same numbers.

## 4. Controls

* `omitted`: without the list `0 1 4 3 5` the premise is false, since there is a table that lacks it, and pairs of size 5,4,3 are lost.
* `wrong_end`: with the run `1 2 3` for `1 2 3 4` the seven counts differ.

## 5. Cost

The module takes about 25 seconds, with the modules it joins built. Those take 11 minutes (REP128) and 13 minutes (REP127), and step REP131B's report has its own.

## 6. What is left

The first question that is open now is whether 1,960 tails are enough. Such tails would leave room for three extra lists, and nothing above is about three. The upper bound is still step REP90's 6,433.

## 7. Checks and reproduction

Here, on the base above, with success: `lake build --wfail Cleap.Tests.REP129Join` and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build, `lake test`, `lake exe coverage`, `lake exe inventory` and the self-tests are left to CI.

```text
lake build Cleap.Tests.REP129Join
python3 scripts/rep129/pairs.py
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
