# Report: step REP219 (agreement with a fifth face, class H)

2 January 2027 · Claude for Timothy Barbour · Brief REP219 of the work packages after #1702 (`TASK-LEAN-AFTER-1702.md`, #1763) · Base `ab819a023895d5cc5451345a831ba019b23b910b` (`main` with #1761), which has [REP194](REPORT-REP194.md) · Lean 4.36.0 · Module `Cleap/Bridge/REP219Listed.lean` · Tests `Cleap/Tests/REP219Join.lean` and `REP219Sides.lean`, with data in `REP219Lessons.lean`, `REP219Tables.lean`, `REP219Fifth.lean` · Programs `scripts/rep219/` · Trace [REP219](../trace/REP219.md)

## 1. Answer

**No table for seven fields is in class `H`.** This is proved, with nothing left open for this class. Four lists are absent there: `p` with three fields, two lists with these three and two others each, and a fourth one with these four others and one field of `p`.

```lean
theorem class_h_any (hn : xs.Nodup) (e : xs.Perm (p ++ (s ++ t))) (lp : p.length = 3) (ls : s.length = 2) (lt : t.length = 2)
    (hx : x ∈ p) (ha : a.Perm (p ++ s)) (hb : b.Perm (p ++ t)) (hd : d.Perm (x :: (s ++ t))) : ¬ Lacks ws [p, a, b, d] xs
```

The plan's numbers are right, and here they are theorems:

| | Number | Theorem |
| --- | --- | --- |
| Tables for one side | 40 | `listed`, `side`: there are no others |
| Pairs that agree | 72 | `all_pairs`, `numbers` |
| Quadruples that agree | 48 | `all_quads`, `numbers` |
| Quadruples with a fifth face | 0 | `no_fifth` |

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Another fifth face than the plan's

The plan adds the face without a field of `0, 1, 2` that the fourth list **doesn't** have. I add the face without the field `x` that it **does** have. All four lists have `x`, so this face lacks nothing.

* It doesn't depend on the order of the fourth list, and the same 144 certificates serve for all three common letters. With the plan's face one must deal with the 120 orders.
* The certificates are smaller: with a SAT solver at most 49 conflicts for a quadruple, and up to 393 with the plan's face.
* So the result is more general. `no_fifth` needs only that the faces without 3, 4, 5 and 6 lack the lists of class `H`, and that some field of `0, 1, 2` is in all absent lists.

The plan's face excludes the 48 too. I checked this with the solver for all three letters and both faces each, and not in Lean.

## 3. How it is proved

1. **All tables for four orders.** `REP219Listed` goes on with step REP194's search, whose soundness theorem I use unchanged. Where that step needs a refutation, a case may also end in one of some given tables. `ends_sound`: then each table has all words of one of them. `Lacks.same`: so it is this one. There are 4, 2, 2 and 2 tables for the lists `01234`, `12034`, `20134` and `21034`.
2. **All 40.** Step REP194 says which orders there are. The other twelve come from the four by reading backwards and by exchanging fields 3 and 4.
3. **Agreement.** `part ws o` is the table without field `o` under the names 0 to 5. `meets`: two parts agree on the words without either field, once the names are brought together. `four`: so the parts without 6, 5, 4 and 3 are one of the 48.
4. **The fifth face.** Each certificate takes 26 to 92 words from the four parts. A search of at most 213 steps then shows that no table that lacks nothing has them.

`four` doesn't ask for the fourth list as long as it has the fields 3 to 6. So it also holds for class `G`, and there it narrows the open premise of REP218 to the faces without 0, 1 and 2. I haven't taken this further.

## 4. Controls

| Theorem | What it shows |
| --- | --- |
| `accepted` | A quadruple of tables that is accepted. |
| `wrong_names` | With the other rotation of the names, or with no change of names, none of the 48 is accepted. |
| `spoiled` | A certificate without any one of its first ten digits is refused, and so is a certificate for another quadruple. |
| `all_pairs`, `all_quads` | The lists have all that agree and no others. |

## 5. Costs

| | |
| --- | --- |
| Lessons for the tables | 1,967, and four certificates that end in tables; 167,387 steps |
| Certificates for the fifth face | 144; 10,815 steps from 6,966 words |
| Size of the data | 0.6 MB |
| Search programs | 30 seconds and 20 seconds, one core |
| Kernel | about 2.5 minutes in all, one core; no theorem above 16 seconds |
| Memory | 3.7 GB at most for one module, mostly imports |

**Second kernel.** The weekly job's second kernel isn't installed here, so I haven't measured it. Each theorem is under the limit of 20 seconds in Lean's kernel.

**No cutoff counts as an answer.** The programs have no limit on their search, and nothing relies on them.

## 6. What is open

**First unmet obligation:** none for class `H` itself. For the count of patterns with seven fields, its exclusion has to be joined with those of the other classes.

I propose no change to the library, and there is no decision for Tim.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (4,578 jobs), `lake build --no-build --wfail`, `lake test` (125,008 declarations), coverage, inventory and the check scripts.

```sh
lake build Cleap.Tests.REP219Join
rustc --edition 2021 -O -C target-cpu=native -o /tmp/search219 scripts/rep219/search.rs
ulimit -s unlimited
/tmp/search219 1000 70 2 4 12 2 0 1 < scripts/rep219/lists.txt > lessons.txt
python3 scripts/rep219/write.py lessons.txt        # writes the three data modules
```

No command, setting, guide or CI file changed.
