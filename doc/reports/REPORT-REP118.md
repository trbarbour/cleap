# Report: step REP118 (restriction and order)

27 December 2026 · Claude for Timothy Barbour · Brief REP118 in `doc/TASK-LEAN-AFTER-1147.md` (PR 1201) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` (`main` with #1199) · Lean 4.36.0 · New module `Cleap/Bridge/REP118Faces.lean` · Tests `Cleap/Tests/REP118Order.lean` · Script `scripts/rep118/tables.py` · Trace [REP118](../trace/REP118.md)

## 1. Answer

**The review's argument is right, and it is proved.** Take a table with any surplus `rs` (step REP84), and keep only the whole tails over a set `S` of two fields or more.

* **Restriction** (`keep_tight`): this part is tight *exactly* if no list of `rs` lies in `S`.
* **Order** (`Surplus.line`, `common_order`): if each list of `rs` has four fields or more, the pairs of the whole table are a linear order of the fields, although the table isn't tight. Each tight part has the same order.
* **One renaming** (`normal_parts`): it brings all tight parts into the normal form of step REP61 at once. So their tables can be compared entry by entry where they overlap. No part needs names of its own.
* **Cross faces** (`cross_tight`): leave out one field that only `p` has and one that only `q` has. The part is tight, with two fields less.
* **There are no others** (`tight_covers`): each tight part lies in a part without a common field, or in a cross face.

`seven` puts this together for 1,959 tails for seven fields, if both extra lists have four fields or more. Whether such tails exist is still open. The bounds stay at 6,398 and 6,433 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The seven shapes

`cross_length` gives (|p| - c)(|q| - c) cross faces, and `cross_nodup` says that they differ.

| p | q | common fields c | tight parts with six fields | cross faces, with five |
| --- | --- | --- | --- | --- |
| 4 | 4 | 1 | 1 | **9** |
| 4 | 4 | 2 | 2 | 4 |
| 4 | 4 | 3 | 3 | 1 |
| 5 | 4 | 2 | 2 | 6 |
| 5 | 4 | 3 | 3 | 2 |
| 5 | 5 | 3 | 3 | 4 |
| 6 | 4 | 3 | 3 | 3 |

**The nine for (4, 4, 1)** are proved for any seven fields and any two such lists (`nine`): nine different sets of five fields, each tight, besides the one with six. `nine_parts` lists them for `0 1 2 3` and `3 4 5 6`.

By `tight_covers` these are all the tight parts there are, up to smaller ones. So step REP119 loses nothing if it joins only these.

## 3. When the hypothesis fails

**A whole list in the part.** Then the part isn't tight, by `keep_tight`. `others` is an example for (4, 4, 1): leave out two fields that only `p` has, and `q` is left.

**Lists with three fields.** The order needs four fields in *each* list:

* `three_cycle`: a table for three fields with one absent list `0 1 2`. Its pairs are `0 1`, `1 2`, `2 0`, a cycle.
* **`cycle`**: a table for five fields with the absent lists `0 1 2` and `0 1 3 4`. No tail can be left out. The pairs have the same cycle, and run along no listing of the fields. So it isn't enough that one of the two lists is long.

**A list with two fields** (`two_ways`): both orders of its pair are there.

For 1,959 tails nothing is lost by the four fields: a shorter list means the same three fields twice, or an empty list (step REP109). Steps REP110 and REP111 exclude these. This step keeps the lengths as a premise, since REP117 does that join.

## 4. Evidence

| Check | Written from | Result |
| --- | --- | --- |
| Lean, all of the above | REP61, REP84, REP109 | proved |
| `split_counted` | the check of step REP61, on a table with a cross face | each of the 26 parts is tight or not, as the theorem says |
| `scripts/rep118/tables.py` | the definitions, without Lean | the same tables, parts and numbers of orders; the seven shapes from all sets of fields; all tables for three fields with one list too many |

For three fields with one absent list of three, 6 of the 18 tables have a cycle.

## 5. What is left

* **Joining the parts** is step REP119. `normal_parts` is what it needs: tight tables in normal form, for the sets of fields above, with equal tails on overlaps by construction.
* The three proofs about listings (`Line.place_runs`, `Line.runs`, `Line.unique`) repeat those of step REP61, whose statements ask for a tight table. REP61 could follow from the new ones. I left it alone, since the brief asks for no changes to other studies.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP118Order            # ten seconds, after its imports
python3 scripts/rep118/tables.py              # a second
python3 scripts/rep118/tables.py --find       # finds two such tables again; needs python-sat
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
