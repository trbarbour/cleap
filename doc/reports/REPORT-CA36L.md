# Report: step CA36L (one entry for each unordered triple)

30 December 2026 · Claude for Timothy Barbour · Brief: CA36L in `doc/TASK-AGDA-CA36.md` (PR 1571) · Builds on [CA35K](REPORT-CA35K.md) and [CA34S](REPORT-CA34S.md) · Trace [`doc/trace/CA36L.md`](../trace/CA36L.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36L/`](../../agda/clients/CA36L), [`agda/test/refused/CA36L/`](../../agda/test/refused/CA36L), [`agda/ca36l/`](../../agda/ca36l)

## 1. Answer

**One entry for each triple does exactly what CA35K's six do.** The client and its queue pay the same questions in the same order, keep the same limits, and give the same solves back. This is proved for all turns, and 9,698 families agree line by line.

**It isn't worth adopting for its own sake: it is slower.** The runs take 1.4 to 3 times as long as with CA35K's rule, and up to ten times the live memory. The entries fall to a sixth, but each look at the limits makes the other five again.

**The client's own triples can be kept the same way.** CA35K keeps the queue's answers under six orders, but the client's own under one. Here there is one rule for both. In 9,698 families this changed no limit and no payment.

**An older ledger with entries under single orders can be imported.** Entries for one triple under several orders become one. If two of them have different counts, the import is refused, and it names the triple and both counts. A ledger that is right is never refused.

**The import can find an answer that was lost.** CA35K has a family where the client ended at 6 to 8, because the queue's answers were stored in an order that the limits don't read. When that ledger is imported, the limits are 7 at once, without a further solve.

## 2. How it works

| Part | What it does |
| --- | --- |
| Writing | The members are put in CA34K's order, and one entry goes to the front of a list. Pairs stay where they are |
| Reading | CA30R's readers want cells, and look for a triple under any of six orders. They get a ledger that is made while they read, and is never stored |
| Import | All entries of the older ledger go through the same door, one after the other. A triple that is there already with the same count is skipped |
| `write` | One answer from outside. It says `written`, or `against` with the triple and both counts |

An entry holds the members, their numbers, a proof that these are the right numbers, and the count.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **After one entry the readers see exactly the ledger that CA35K's `store` gives for all six orders,** cell by cell and in the same order | `one-entry`, `triple-seen` |
| The order in which the members are named doesn't matter | `order-is-free` |
| The quick way of reading gives the same ledger | `read-same` |
| That rule is CA35K's own function for what the queue pays | `queue-rule` |
| **Client and queue pay the same, keep the same limits and give the same back,** for all turns | `same-run`, `same-payments`, `same-limits`, `same-returned` |
| **At any time there is one entry for each triple,** and nothing is paid twice | `one-each`, `no-repeat` |
| **An import has the older ledger's pairs, and exactly its triples, each once and now under all orders.** It is refused only for a triple with two different counts | `import-right` |
| A consistent ledger is never refused, and each right ledger is consistent | `never-refused`, `right-consistent` |
| A triple that isn't answered yet can always be written, and then the readers see CA35K's rule | `write-new` |
| **The number of the union is always between the limits,** also from an imported ledger on | `around-from`, `import-sound`, `union-around` |

The first six and the import hold for any members. The last one is for members that each show finitely many things, and `union-around` for CA27F's blocks. *Six orders* means here: for the client's own triples too. Against CA35K's own rule, with one order for those, `run.py` compares the results (section 5).

## 4. Controls

All hold by `refl`.

| Case | Result | Name |
| --- | --- | --- |
| **CA35K's hidden answer** | 7, with 4 entries. Six orders would keep 24 | `hidden-answer` |
| **One triple, asked for in all six orders** | One is paid, five solves come back, one entry | `six-orders` |
| **The same block four times,** triples with other indices | One entry for each set of indices, with the same count | `same-block` |
| Import: two triples, each under one order | Two entries | `one-order-each` |
| Import: one triple under six orders | One entry | `six-into-one` |
| **Import: one triple under two orders, with counts 2 and 1** | Refused, with the triple, 2 and 1 | `two-counts` |
| One answer again, in another order | Nothing changes | `written-again` |
| The same with another count | Refused | `another-count` |
| **CA35K's client under one order, then an import of its ledger** | 6 to 8 before, 7 after | `found-after-import` |

**Refused:** an import with two counts (`TwoCounts`), another count written over an entry (`OverwrittenCount`), and six entries for one triple (`SixEntries`). Each has a passing neighbour.

**Thirty-two faults were planted in the code that computes,** one at a time in a copy. All were refused by proofs.

## 5. Compared with CA35K, and with an account from the rows

[`run.py`](../../agda/ca36l/run.py) runs 9,698 families of up to seven blocks. All groups of four are offered to the queue, with their members in any order and many repetitions. CA35K's account follows each turn from the rows of the blocks. The number of entries must be what the payments say.

| Turns | Paid | Entries: one for each | CA35K's rule | Six for each |
| --- | --- | --- | --- | --- |
| The client alone | 46,006 | 7,067 | 7,067 | 42,402 |
| The queue first | 74,580 | 35,688 | 214,118 | 214,128 |
| The client's pairs, then the queue | 46,447 | 7,508 | 30,193 | 45,048 |
| One solve each in turn | 62,122 | 23,789 | 142,424 | 142,734 |
| Two to eight turns by chance | 49,372 | 10,463 | 33,773 | 62,778 |

- **With one entry and with six each line is the same,** also when the client looks at its limits after each solve, and also when a credit is split.
- **CA35K's own rule gives the same limits and the same payments** in all these families. So it does no harm there that the client's own triples have one order.

## 6. Counted and measured

Four requests of CA35K's, in its four ways to take turns. The three numbers in each group are for one entry, for CA35K's rule, and for six entries.

| Request | Turns | Entries: one | CA35K's | Six | Passed over, millions | ms: one | CA35K's | Six | Live MB: one | CA35K's | Six |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 14 + 13 + 13 planes | Client alone | 2,366 | 2,366 | 14,196 | 33.2 | 2,681 | 888 | 1,426 | 9.62 | 0.99 | 1.98 |
| 14 + 13 + 13 planes | Queue first | 2,366 | 4,541 | 14,196 | 34.7 | 3,522 | 1,489 | 1,859 | 11.89 | 1.52 | 2.40 |
| 14 + 13 + 13 planes | Pairs, then queue | 2,366 | 4,271 | 14,196 | 62.2 | 8,010 | 3,956 | 4,620 | 10.19 | 1.66 | 2.47 |
| 14 + 13 + 13 planes | In turn | 2,366 | 4,541 | 14,196 | 48.2 | 6,045 | 3,111 | 3,461 | 13.39 | 4.46 | 6.18 |
| 40 lines in five directions | Client alone | 1,993 | 1,993 | 11,958 | 18.0 | 1,318 | 478 | 583 | 3.18 | 0.57 | 1.10 |
| 40 lines in five directions | Queue first | 2,855 | 10,190 | 17,130 | 35.6 | 4,488 | 2,088 | 2,179 | 5.67 | 1.85 | 2.22 |
| 40 lines in five directions | Pairs, then queue | 1,942 | 4,712 | 11,652 | 45.0 | 6,933 | 3,476 | 3,535 | 4.41 | 1.23 | 1.62 |
| 40 lines in five directions | In turn | 2,156 | 5,996 | 12,936 | 65.7 | 7,698 | 3,438 | 3,464 | 6.56 | 5.22 | 6.06 |
| 40 blocks with two images | Client alone | 0 | 0 | 0 | 0.0 | 18.8 | 13.6 | 13.8 | 1.27 | 0.61 | 0.61 |
| 40 blocks with two images | Queue first | 390 | 2,340 | 2,340 | 0.8 | 648 | 429 | 438 | 1.86 | 1.28 | 1.28 |
| 40 blocks with two images | Pairs, then queue | 0 | 0 | 0 | 0.0 | 22.6 | 16.7 | 16.3 | 1.94 | 1.29 | 1.29 |
| 40 blocks with two images | In turn | 39 | 234 | 234 | 0.1 | 126 | 87.3 | 88.7 | 2.23 | 1.63 | 1.63 |
| 10 blocks with one bit each | Client alone | 120 | 120 | 720 | 0.2 | 29.0 | 16.8 | 19.9 | 0.21 | 0.12 | 0.15 |
| 10 blocks with one bit each | Queue first | 120 | 720 | 720 | 0.2 | 23.3 | 15.4 | 15.8 | 0.24 | 0.21 | 0.21 |
| 10 blocks with one bit each | Pairs, then queue | 120 | 720 | 720 | 0.4 | 48.3 | 29.0 | 29.3 | 0.32 | 0.23 | 0.23 |
| 10 blocks with one bit each | In turn | 120 | 535 | 720 | 0.4 | 42.0 | 24.6 | 25.2 | 0.40 | 0.34 | 0.36 |

*Passed over* counts the entries and row items that are looked at to make the cells. With entries under six orders it is always 0. The readers look up the same number of cells with one entry and with six, up to 6.9 million.

- **One entry takes 1.4 to 3 times as long as CA35K's rule** in all these requests, and 1.4 to 2.3 times as long as six entries. The ranges don't overlap. A fifth request, five blocks and a hub, takes about 2 ms in all ways.
- **It also needs more live memory, up to ten times as much,** although it never stores more entries. While the client looks at its limits, the ledger that is made for reading is alive. A census of the heap for the planes shows that half of it at the peak is work that is not done yet.
- **Six entries for the client's own triples too** cost up to 1.6 times CA35K's time where the client alone pays thousands of triples, and nearly nothing where the queue pays most of them. They bring nothing in return in the families of section 5.
- **Even without any triple the reading costs a third more** (two images, the client alone).

**Method.** The pinned Agda with its own GHC flags, no counting. One warm-up, then seven rounds, interleaved. Medians of the whole process, start and stop about 0.8 ms. The live memory comes from one further run with `+RTS -G1 -A64k -F0.1`, which collects all the time and so also near the end. Six of these runs with one entry passed the limit of 60 s. They were repeated by hand without a limit, three at once. No timed run was stopped. Ranges, allocation and the smallest request are in [`times.txt`](../../agda/ca36l/times.txt), raw samples in [`raw.csv`](../../agda/ca36l/raw.csv), counts in [`recorded.txt`](../../agda/ca36l/recorded.txt).

## 7. Limits

- **The list is read from front to back.** With m triples each new version of the ledger costs up to m steps for each row that is read. So the time grows with the square of m.
- **Each reader starts from the list again.** What is made for one look isn't stored, since that would be the six entries. But it is in memory during that look.
- **The import reads all cells once,** and looks for each triple among those already there. It is meant for one ledger at the start, and wasn't timed.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the nine modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca36l/run.py record'`, and `measure 7 agda/ca36l/raw.csv` | As in sections 5 and 6. By hand, not in CI. The parts of `record` were run one after the other with the same functions |
| `mypy --strict agda/ca36l/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca36l/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 001d8780…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Keep CA35K's rule inside the client:** six orders for the queue's answers, and one for the client's own. It is the fastest of the three and needs the least memory.
2. **Use the import for ledgers from elsewhere.** It brings single orders together, finds contradictions, and never loses an answer. Its result can be handed to CA35K's client too, as the ledger that `seen` shows.
3. **Build an index only if a ledger with very many triples is wanted.** The entries would need a time each, so that the readers get their cells in the old order.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
