# Report: step CA38E (add the evidence about one block)

1 January 2027 · Claude for Timothy Barbour · Brief: CA38E in [`doc/TASK-AGDA-CA38.md`](../TASK-AGDA-CA38.md) · Builds on [CA37E](REPORT-CA37E.md), [CA37F](REPORT-CA37F.md) and the [review's pivot bound](../REVIEW-AGDA-CA37.md#two-bounds-to-try-first) · Trace [`doc/trace/CA38E.md`](../trace/CA38E.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38E/`](../../agda/clients/CA38E), [`agda/test/refused/CA38E/`](../../agda/test/refused/CA38E), [`agda/ca38e/`](../../agda/ca38e)

## 1. Answer

**The pivot bound is proved.** Suppose it is known, for different sets of five blocks, that each five shares at least so many tuples. The numbers of the fives that have one block in common may be added. The sum is at most what singles − pairs + triples − fours misses. So it may be added to the sum with fours, which then is still at most the union.

**It holds for a partial stream.** The evidence may come in any order and may stop at any point. It may name a five twice, or with its blocks turned. The book keeps one entry for a set of five, with the largest number. A new number changes a pivot's total by the difference only.

**Adding everything is wrong.** One tuple in six equal blocks is missed five times, and six fives share it. Agda refuses the sum of all six.

**The review's table is right.** A new count, made from rows, gives the same seven numbers.

## 2. What is proved

For blocks with any columns, hidden names included, and for every family whose joins and counts are exact.

| Statement | Name |
| --- | --- |
| Different sets of k that lie in a set of m, all with one member in common, are at most C(m − 1, k − 1) | `Subsets.with-pivot` |
| A pivot's total is at most what the sum with fours misses | `Right.pivot-below` |
| So is the best pivot's, and each entry alone is at most the best pivot | `Blocks.in-order` |
| The sum with fours and the best pivot are at most the union | `Blocks.may-be-added` |
| The same after any part of a stream of right certificates | `Blocks.so-far` |
| A book stays right when a right certificate is noted, or when a stream goes on | `Right.note-good`, `take-in-good` |
| The new total of a pivot is the old one and what the new number has above the old number of that five | `Right.by-the-difference` |
| The same number again, or a smaller one, changes no total. No total ever falls | `Right.nothing-new`, `never-less` |
| Lists of the same five blocks in any order are one key | `Subsets.any-order` |
| What CA37F's search finds is a right certificate | `Blocks.found-certified` |
| Up to four blocks have no certificate, and the bound is 0 | `Blocks.too-few`, `Controls.up-to-four` |

**Why it holds.** Take one tuple, in m blocks. If the pivot is one of them, the tuple is in the C(m − 1, 4) fives that have the pivot and four of the others. CA37E proves that the sum misses it exactly C(m − 1, 4) times. If the pivot isn't one of them, the tuple is in none of its fives.

**What a certificate is.** Five different members, and something that shows at least so many things, all of them in the five. It may be an exact count, CA37F's lower bound, or 0 if nothing is known.

## 3. The closed cases

| Case | Best entry | Best pivot | Missed | All entries | Name |
| --- | --- | --- | --- | --- | --- |
| One tuple in six equal blocks | 1 | 5 | 5 | 6 | `Controls.one-tuple` |
| Two tuples, each in five other blocks | 1 | 1 | 2 | 2 | `Controls.two-tuples` |

The second case shows what a pivot can't see. No block is in both fives. Adding both would be right here, but nothing in the book says so.

**Refused,** each with a passing neighbour: all six entries added (`EveryFive`), the totals of two pivots added (`TwoPivots`), and the same five counted again in another order (`AnotherOrder`).

## 4. The families

[`run.py`](../../agda/ca38e/run.py) counts the rows of CA36R's 3,000 held-out families. For each five it takes the best bound from any two of its blocks: the three triples with these two, less twice the pair. This is the information that the review used.

| Families | Count |
| --- | --- |
| Every row is in some block | 1,274 |
| The sum with fours misses something | 1,541 |
| Some five has a positive bound | 1,395 |
| The best pivot is more than the best entry | 774 |
| The best entry is all that is missed | 568 |
| The best pivot is all that is missed | 1,055 |
| All entries added are more than what is missed | 233 |

Added up over all families:

| Evidence | Missed | Best entries | Best pivots | All entries |
| --- | --- | --- | --- | --- |
| Bounds from pairs | 7,843 | 1,813 | 6,198 | 7,033 |
| Exact numbers for each five | 7,843 | 2,016 | 7,780 | 9,255 |

**One pivot finds 79% of what is missed, and one entry 23%.** With exact numbers the best pivot finds all of it in 1,490 of the 1,541 families. So the numbers are the weak part, hardly the choice of one pivot.

Every pair and triple is known here. That is more than a client has after a small budget. What a client gets for its reads is CA38S's question.

**Agda's book against this count.** For 40 of the families the evidence goes into an Agda file, 319 entries in random order, with repeated and smaller ones and the five blocks turned. Agda computes the same best entry, best pivot and sum. It refuses the file if one total is changed.

## 5. Limits

- The bound is a lower limit for the union. It says nothing about an upper one.
- It chooses one pivot. A set of fives that don't meet, as in the second case, could give more.
- No timing and nothing compiled. The book is a list, so noting takes as many steps as it has entries. That is meant for a bounded stream.
- The theorems take a list of the union's tuples. That list is in the statement only.
- `run.py` is run by hand. CI checks the modules and the refused files.

**For CA38S:** `Right.best-below` and `with-best` have the form that `CA37R.Excess.with-excess-right` asks for, with the best pivot as the excess. To go on after a stop, pass the old book to `take-in`.

## 6. Commands

| Command, in `agda/` | Result |
| --- | --- |
| `bash caf2/run.sh roots $(cat ca38e/roots.txt)` | Accepted |
| `python3 -B caf3/gate.py inventory --base ee6f58ca…` | Accepted |
| `nix-shell toolchain.nix --run 'python3 ca38e/run.py check'` | The recorded text, in 30 s |
| `mypy --strict ca38e/run.py` | No issues |

Six planted faults, each in a copy, are refused by Agda: a repeated five added, a second entry for it, a smaller number that replaces a larger one, entries without the pivot, pivots added, and a key with four of the five blocks.

No assumption is left open. The whole `agda/scripts/check.sh` runs in CI only.
