# Report: step REP149 (the empty list and one absent list on six fields)

29 December 2026 · Claude for Timothy Barbour · Brief REP149 in `doc/TASK-LEAN-AFTER-1314.md` (PR 1379) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` (`main` with #1375) · Lean 4.36.0 · New modules `Cleap/Bridge/REP149{Open,Names,Seven}.lean` · Tests `Cleap/Tests/REP149{Data,Two1,Two2,TwoStarts,Four1,Four2,Four3,Four4,FourStarts,Six}.lean` · Scripts `scripts/rep149/` · Trace [REP149](../trace/REP149.md)

## 1. Answer

Take a table for six fields whose extra lists are the empty one and one absent list `p`. The empty tail stays in the table.

**In Lean, `p` has five fields or six** (`six`, and `six_tails` for a list of tails). Step REP111 had excluded one field and three. Two and four are new.

**A SAT solver excludes five and six too**, so it finds no such table at all. For these two lengths there is no certificate, and nothing here relies on the solver.

**For seven fields** let the extra lists be the empty one and two absent lists `p` and `q`:

* **`With₀.same_letters`**: if no table with one field less has the empty list and one absent list as its extra lists, `p` and `q` have the same fields. This is the brief's local hypothesis, and it holds for any number of fields.
* **`seven`**, without a hypothesis: `p` and `q` have the same three fields, or they have five fields each with three in common.
* **`seven_same`**: they have the same three fields, if no table for six fields has the empty list and one of *five* fields as its extra lists.

The bounds of 6,399 and 6,427 orders don't move.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The search

Without the empty tail such a table is a bijective one with one word too many (`Exact`). Each demand that `p` serves has exactly two words, and each other demand has one.

The checker is that of step REP128, with a new proof that it is right for such tables (`refuted_sound`). A certificate only names steps. If the checker accepts it, no table is lost, whatever the certificate is.

**Three words at one demand.** Step REP128's rules don't know that a demand of `p` can't have three words. Without this the claim would be false: there is a table with 329 tails for six fields whose extra lists are the empty one and `0 1 2 3` *twice*. `scripts/rep149/tables.py --twice` finds it and checks it by the definition. So the certificates begin with all triples of words at one demand of `p` as known contradictions (`triples_bad`).

**Coverage.** `none_of` has four premises, and the kernel checks each:

1. The *parts*, sets of words cut from the searches, are refuted.
2. With them the *starts* are refuted. A start is an arrangement of the words of three fields.
3. An *arrangement* is a start under other names for the fields, perhaps read backwards. `images_void` proves that it is refuted then too. The names are checked one by one, and they must keep `p`.
4. A search from the single fields ends at arrangements only (`closed`). So none is missing.

| | `p` with two fields | `p` with four fields |
| --- | ---: | ---: |
| Triples at one demand | 4 | 36 |
| Arrangements | 332 | 415 |
| Starts | 14 | 123 |
| Parts | 119 | 479 |
| Numbers in the parts | 62,778 | 202,272 |

Step REP111's 90 arrangements for a table without an extra word don't apply here, because the extra word changes them. They are used for `common_three` of step REP141, which `seven` needs.

## 3. Controls

* `five`: with five fields there is such a table, step REP100's, and `Exact` holds for it. So the definition isn't empty, and the argument can't hold for any number of fields.
* `wrong_step`, `lost_step`: the last certificate with one step changed, or without its last step, is refused.
* A certificate with the triples in another order was refused as well, before the generator was corrected.
* `scripts/rep149/tables.py` finds no table for the lengths one to four either. It was written from the definition, and it doesn't use the certificates.

## 4. Cost

| Item | Value |
| --- | --- |
| Certificates in Lean source | 1.06 MB in eight modules |
| Finding them | about 25 minutes on four cores, beside other work |
| Checking them | 16 minutes for all eight, one after the other, beside other work |
| Memory | under 6 GB; the modules import each other in a row, so only one is built at a time |
| One theorem | about 15 s for the tables of the checker, and 1.8 s for 1,000 numbers |
| The solver, for the lengths five and six | 80 s and 9 minutes, with 0.56 and 2.2 million conflicts |

## 5. What is left

**The first unmet obligation is the list of five fields**, and then that of six. Its first search was made: 2,062 arrangements with 1,070 starts, against 123 starts for four fields. So a certificate of this kind would be about nine times as large: some 9 MB of source, and two hours for the kernel. That is too much for the build of the project, so it wasn't made. A shorter argument is wanted, such as one that treats several starts together. The solver's proof has 560,000 conflicts, against 61,000 for four fields, so the factor is about the same there. Only the first of the two matters for seven fields: `seven_same` has just this premise.

After it, seven fields with an empty list leave one shape: two absent lists with the same three fields.
