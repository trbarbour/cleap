# Step CA38E: add the evidence about one block (1 January)

Source: `doc/TASK-AGDA-CA38.md`, CA38E (PR 1701). Starting commit `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`. Report `doc/reports/REPORT-CA38E.md`. New files only, under `agda/clients/CA38E/`, `agda/test/refused/CA38E/` and `agda/ca38e/`, with their lines in `agda/caf3/inventory/CA38E.tsv`. All older files are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The pivot bound, from CA37E's correction | `Right.pivot-below`, `best-below`, on `CA37E.Rows.missed` and `excess` | Proof; planted faults |
| Exact counts or sound lower bounds, distinct fives | `Right.Certified`, `Good` | Proof; `Blocks.found-certified` for CA37F's search |
| Best single, best pivot and the actual correction | `Blocks.in-order` | Proof; `Controls.one-tuple`, `two-tuples`; `recorded.txt` |
| The six equal singletons, refused without a pivot | `Controls.one-tuple` | `EveryFive`, `TwoPivots` are refused |
| The full-information table, independently | `ca38e/run.py`, from rows | `recorded.txt`, the review's seven numbers |
| Zero to four blocks | `Blocks.too-few`, `Controls.up-to-four`, `nothing-known` | Proof |
| Repeated images | `Controls.six`; the theorems speak of places, not of images | Closed proof |
| Fives in other orders | `Subsets.any-order`, `Controls.turned`, `one-entry` | Proof; `AnotherOrder` is refused; random orders in `run.py` |
| A theorem for a partial stream | `Right.take-in-good`, `so-far`, `by-the-difference` | Proof |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA38E/{Subsets,Evidence,Right,Blocks,Controls}` | Verified core | None |
| `test/refused/CA38E/*` | Refused | None |

## Decisions, and what was rejected

**A five is a set of places, as bits.** A sorted list of five would need a proof that it is sorted, and a proof that sorting keeps the members. As bits, equal sets are equal values, and the counting is an induction on the number of blocks. Blocks with equal images are different places.

**The largest number for a repeated five.** To refuse a second entry would be simpler. Then a better number that comes later would be lost.

**A certificate names something that shows the tuples.** A plain inequality about the joint block would fix how the five are joined, and so their order.

**No greedy choice of several pivots.** The brief asks for one. Two pivots can share fives, as `TwoPivots` shows.

## Left open

Reads, time and the lower limit in a client are CA38S's questions.
