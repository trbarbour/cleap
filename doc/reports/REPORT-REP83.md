# Report: step REP83 (a table for six fields whose surplus comes from no two tails)

26 December 2026 · Claude for Timothy Barbour · Brief REP83 in `doc/TASK-LEAN-AFTER-928.md` (PR 976) · Base `aa683e36` (#920) · Lean 4.36.0 · New module `Cleap/Bridge/REP83Table.lean` · Tests `Cleap/Tests/REP83Six.lean` · Check `scripts/rep83/check.py` · Trace [REP83](../trace/REP83.md)

## 1. Answer

**Yes, such pairs can be the two extras of a table of 328 tails.** The table is in the test file, and the kernel checks it.

| Question | Answer | Status | In Lean |
| --- | --- | --- | --- |
| Do the note's six pairs agree on what two of them share? | yes, all 15 overlaps | checked in the kernel | `overlap` |
| Does one list fit all six? | no | proved for all lists | `none_fits` |
| So do the pairs come from two lists? | no | proved | `no_two` |
| Is there a table whose surplus is exactly these pairs? | **yes, with 328 tails** | checked in the kernel | `six`, `big_length` |
| Can a tail of that table be left out? | no | proved for **every** table with these pairs | `every_needed` |

For six fields, "two tails more than the least number" doesn't mean "a least table and two tails". An argument about 1,959 tails for seven fields may not use the six-field version. The note starts at seven, so it isn't affected.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. What is stated

`Table ws es xs` counts. Without the field `m`, each list over the other fields comes once from the tails `ws`, and once more for each time that it is in `es m`. The empty tail must be in `ws` itself. This is a demand of its own: for two fields the tails `0`, `1` and `0 1` give every list over one field, but the result has no test (`no_empty`).

With 326 lists over five fields, the count is exact: 328 tails, 326 demands and two extras for each field.

The table meets the condition of REP46 (`big_passes`). With it, and the tails of REP53 for fewer fields, 1,101 orders decide every client that shares a result and six bits (`clients`). The least number is 1,099.

## 3. Why no tail can be left out

This needs no search. Suppose that a tail can be left out, or is there twice. Then for each field `m` another tail is the same without `m`. So the list comes twice, and it is in the surplus of `m`. This holds for every `m`, so the tail *fits* (`spare_fits`, `dup_fits`). No list fits the note's pairs, so no tail is spare in **any** table with these pairs (`every_needed`).

The converse isn't used. In the control for three fields the surplus does come from two tails, and there they can be left out (`control_spare`).

One consequence: the table has no spare tail, and it isn't a least one (`least_or_not`). Leaving out tails one at a time until none is spare needn't give a least table.

## 4. How the table was found

A solver found it when this package was planned. It asked for a number of copies of each of the 1,957 lists, with the exact count for each of the 1,956 demands. **Nothing here depends on the solver.** The kernel checks the counts, and `check.py` checks them again from the definitions, with no code in common.

The check `tally` sorts the tails by their first member, then by the second, as the check of REP53 does. `table_iff` says that it is exact, so it can also refuse: a tail less, a tail twice, one list of the pairs changed (`one_less`, `one_twice`, `other_pair`).

## 5. Limits

* **Six fields and these six pairs.** Whether other pairs without a common origin come from tables isn't studied, nor how many such tables there are.
* **Nothing about seven fields.** That the pairs must come from two lists there is the subject of REP82.
* The best list fits four of the six pairs. That is a finite check in `check.py`, not a theorem.

## 6. Checks and reproduction

On the submitted sources, all pass: `lake build --wfail` (2,735 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations, no violations), `lake exe coverage`, `lake exe inventory`, the seven `check-*.sh` scripts, `gen-e3-company.py --check` and `value_readers.py`. The self-tests of the checks are left to CI.

```text
lake build Cleap.Tests.REP83Six     # about 20 seconds after its imports
python3 scripts/rep83/check.py      # a second
```

**Shared files changed:** none. The two modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
