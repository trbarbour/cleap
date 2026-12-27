# Report: step REP81 (compatible pairs from two surplus tails)

26 December 2026 · Claude for Timothy Barbour · Brief [REP81](../TASK-LEAN-AFTER-928.md) · Base `99c108b0` · Lean 4.36.0 · Module `Cleap/Bridge/REP81Pairs.lean`, tests `Cleap/Tests/REP81Two.lean` · Trace [REP81](../trace/REP81.md)

## 1. Answer

**The first section of the [note](https://github.com/trbarbour/cleap/pull/976) is right, and more general than it says.** A *table* is a list of tails that meets the condition of REP46: without any field `m`, its tails give each list over the others. Take each of these *required* lists out once. What is left are the *spare* lists for `m`.

1. **There are as many spare lists for each field as the table has tails too many** (`spare_length`). With 1,959 tails for seven fields these are two (`seven`).
2. **They fit together in pairs** (`compatible`): the spare lists for `i` without `j` are those for `j` without `i`, each as often.

| | The note | Proved here |
| --- | --- | --- |
| tails too many | two | any number |
| fields | seven | two or more |
| the spare lists differ | not assumed | not assumed |
| the tails | without repetitions | any lists, also with a field twice |

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

This step stops at compatibility, as the brief asks. That the pairs come from two tails is REP82's question.

## 2. The proof

To take out `i` and then `j` is the same as the other way round. So the two double deletions of the whole table are the same. Each has a required part and a spare part. The required part is the same for both orders (`targets_swap`): a list `v` over the other fields is there `|v| + 2` times, by REP71's `targets_count`, and any other list not at all. Equal parts cancel, and the spare parts remain.

`count_spare` states the count itself: `|v| + 2`, and once more for each spare list that gives `v`.

The extraction `spare` is a program. It takes the required lists out one after the other.

## 3. Examples and controls

All are for four fields, where 16 tails are the least, and checked in the kernel.

* **One tail twice more** (`copies`): the two spare lists are the same for each field. `copies_all` has this for any tail and any number of copies.
* **Two tails that are the same without one field** (`one_without`): `c, a, b` and `a, c, b`. For `c` the spare lists are the same, for the others they differ.
* **A tail with a field twice** (`odd_tail`) stays among the spare lists as it is.
* **A spare tail that isn't in the table** (`one_absent`), from REP71's example.
* **A demand is missing** (`short`): as many tails, but `d` in the place of `b, d`. The extraction gives three lists instead of two for each field but `b`, and they don't fit together.
* **To fit together isn't enough** (`short_fits`): without the tail `b, d` altogether the lists do fit together, although the family isn't a table. So a program that starts from the spare lists has to check the condition first.

## 4. Difference from the brief

The brief gives `aa683e36` (#920) as the base and names REP46 and REP53. I started from `99c108b0`, where REP71 has landed, and use its `targets_count`. Otherwise the same proof would be in the repository twice.

## 5. What is left

* **REP82** has the lemma that such pairs come from two tails for seven fields. With `seven` here it can be used on tables.
* **Six fields.** The planning thread found a table with 328 tails whose spare pairs come from no two tails. `compatible` holds there too. That example isn't checked here, it is REP83's.
* **Whether 1,959 tails are possible** for seven fields is open.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP81Two      # seconds
```

**Shared files changed:** none. Both modules are registered as examples, each by a file of its own. No declaration is generated. No production, CI, command or policy change.
