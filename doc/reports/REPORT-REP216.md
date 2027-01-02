# Report: step REP216 (two absent lists of four fields that share three)

2 January 2027 · Claude for Timothy Barbour · "REP216 — Two intersecting fours" in `doc/TASK-LEAN-AFTER-1702.md` (PR 1763) · Base `6033410b14c7c8a5657709e6d8f19b706db05f73` (#1786), which has step REP213 · Lean 4.36.0 · `Cleap/Tests/REP216Search0.lean` to `REP216Search5.lean`, `REP216Fours.lean` · Program `scripts/rep216/certificates.py` · Trace [REP216](../trace/REP216.md)

## 1. Answer

**No table has the absent lists of class E**, `01456 / 2346 / 2356 / 456`, whatever their orders and the names of the fields are (`no_table`, without a premise). So seven of the [note's](../NOTE-LEAN-1702-EIGHT.md) eight classes are left in the short corner (`split`, `exact`).

**The proof omits field 0, as the note proposes.** Three lists lack it. `never` says that no table for six fields lacks just three lists like these, and it needs nothing else of class E: no known faces, no order rules, and no line of fields. A ring of three fields is allowed.

This excludes 12 patterns in one class. The bounds for seven fields stay at 6,400 to 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The note's claims

| Claim | Result | Lean |
| --- | --- | --- |
| Two lists of four fields share three, the third list shares two with each, and one field is in all three | confirmed: `236`, `46`, `56` and `6` | `said` |
| `0123 / 0134 / 243` has the same intersections | confirmed | `said` |
| 444 representatives | confirmed, from 1,728 choices | `counted`, `all_covered` |
| None of them has a table | proved | `never` |
| `235` in place of `243` must fail | it does, and so do three other changes | `mismatched` |

The 1,728 choices are all orders of the second and the third list, if the first one is `0123`. They have 12 relative placements with 24 times 6 orders each. Nothing is fixed before the orders are varied. A choice stands for another one if the lists are taken in another order, if all tails are read backwards, or both. The program finds 444 classes this way. The kernel checks that the 444 certificates cover all 1,728 choices.

## 3. The proof

1. Step REP203's search refutes a table for six fields that lacks given lists. For each of the 444 choices a certificate names the demands that it goes through.
2. The kernel checks them in 49 proofs, with 508,567 steps together. Half of the certificates have fewer than 560 steps, and the longest one has 12,737.
3. `Three.never_of` (step REP203) joins them for any fields, names and orders.
4. **`face_never`** brings any such result to seven fields: no field is missing from just three lists of a shape without a table. Step REP203 has this argument inside a longer proof. Here it is a lemma of its own.
5. `no_table` takes the fields of each list from step REP213's `Is.fields`.

## 4. The size of the replay

The brief asks for a small replay. This one is not very small: 1.6 MB of text, where step REP203 has 4 MB. I tried to make it smaller:

* **Sets of orders in one search**, as in steps REP208 and REP222. I tried 31 sets of two or four neighbouring choices, for one relative placement. Seven had a certificate within 500 branches for each choice, and these had 4,300 to 7,300 steps. Larger sets had none within 60 branches for each choice.
* **A better choice of the demand**, trying up to six at each small branch. This saves at most 3%.
* **Six settings of the search**, with the shortest certificate for each choice. This saves 4%, and I kept it.

A much smaller proof may exist for class E alone. Fields `4`, `5` and `6` have known faces, and these give most of the words of the table without `0`. That needs step REP222's lessons for patterns with a list of three fields, which can stand in a ring. I didn't build it, since the result here is stronger and needs no new theory.

## 5. Controls

* **`mismatched`**: four other triples don't have the shape.
* **`one_less`**: without the first or the last certificate, some choice is left.
* **`other_lists`**: a certificate refutes neither of two other choices, nor its own lists with one step less.
* **`only_here`**: of the ten classes of step REP213, only class E has a field with such lists. So this says nothing of the other seven.
* Shapes with a real table for six fields, so that `Never` fails for them, are in step REP203 (`possible`, `not_never`).

## 6. What is proved and what isn't

* **Proved:** the theorems above, for any orders and names.
* **By program only:** that the 444 choices are the fewest that stand for all. Also that class E is the only one of the 308 classes left after step REP203 that has this shape.
* **Estimated:** once step REP222 (#1788) is in `main` too, 4,125 patterns in 306 classes are left.

## 7. First unmet obligation

**The other seven classes of the corner**: A to D, F, G and H. The next packages for them are REP214, REP215 and REP217 to REP219.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP216Fours`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI.

The kernel takes 9 to 14 minutes for the certificates on this machine, whose speed varies by a factor of two. That is 11 to 17 s for each proof, and up to 3.7 GB. The six modules make two chains, so that the build runs no more than two at once. I have not timed the second kernel.

    python3 scripts/rep216/certificates.py --lines > /tmp/lines
    rustc --edition 2021 -O -C target-cpu=native -o /tmp/search203 scripts/rep203/search.rs
    for h in 15 25 35 50 80 130; do /tmp/search203 $h < /tmp/lines > /tmp/out$h; done      # a minute each
    python3 scripts/rep216/certificates.py /tmp/out*                                      # writes the modules again
