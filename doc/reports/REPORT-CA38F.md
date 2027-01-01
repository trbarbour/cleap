# Report: step CA38F (certificates from the anchor scan)

1 January 2027 · Claude for Timothy Barbour · Brief: CA38F in [`doc/TASK-AGDA-CA38.md`](../TASK-AGDA-CA38.md) · Builds on [CA37F](REPORT-CA37F.md) · Trace [`doc/trace/CA38F.md`](../trace/CA38F.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38F/`](../../agda/clients/CA38F), [`agda/test/refused/CA38F/`](../../agda/test/refused/CA38F), [`agda/ca38f/`](../../agda/ca38f)

## 1. Answer

**CA37F's anchors now give all their certificates, not only the largest.** A certificate names five blocks and a number of tuples that they share at least. The book has one entry for five blocks, with the greatest number that was found.

**It costs few further reads.** On 1,114 open held-out families the whole book names 3,667 fives, where CA37F names 773. Both read the same 29,956 anchors and 138,386 further members. For 200 of the families the process takes 498 ms, with 457 ms for CA37F's largest five and 441 ms without a look.

**CA37F's choice for an anchor is the largest there is.** That is proved now, for the numbers that are read.

**For blocks a positive excess with exact numbers is no estimate.** It is exactly the number of tuples in all five. This is new and is proved. The reason is that a block has 2^k tuples or none.

## 2. Correction to CA37F

[REPORT-CA37F](REPORT-CA37F.md), section 2, and the opening comment of [`Anchor.agda`](../../agda/clients/CA37F/Anchor.agda) have the inequality the wrong way round. The old files stay as they are. Read them so:

| Place | It says | Correct |
| --- | --- | --- |
| Report, section 2 | What is above that is at least the number of tuples in all five | What is above that is **at most** the number of tuples in all five |
| `Anchor.agda`, opening comment | The excess is at least how many such tuples there are | The excess is **at most** how many such tuples there are |

Let P be the anchor and take m further members. One tuple of P that is in c of them adds c to the sum of their shares, and m − 1 is taken off for it. So it adds 1 to the excess if it is in all m, 0 if one member lacks it, and less than 0 otherwise. The excess is a lower bound for the tuples in all of them.

The theorem `General.anchor` was right, and so are `anchor-right` and CA37R's use of them. They add the excess to a lower limit.

## 3. What is proved

For all blocks, and all sound ledgers and answers.

| Statement | Name |
| --- | --- |
| The excess is at most what the anchor and all further members share | `Right.General.lower-bound` |
| A case with an excess of 1 and two things in all | `Strict.strict` |
| For blocks with exact numbers, a positive excess is the number that all share | `Exact.Of.exact-if-positive` |
| No choice of up to m further members has a greater sum than the m that CA37F takes | `Largest.largest-best` |
| Each certificate of the stream is right: five different members that share at least so much | `Right.General.stream-right` |
| So is each entry of the book after any number of certificates | `evidence-right` |
| And when the stream goes on, also with a ledger that knows more | `later-right` |
| For each anchor with an upper number, each choice of the others with a positive excess is in the stream | `Right.none-left-out` |
| The book of the whole stream has at least that number for these five | `Right.kept-for` |
| For one size of anchor, the first certificate is what CA37F's scan finds first | `Right.first-hit` |
| The same members in any order have one key, and different members have different keys | `Keys.same-key`, `one-key` |
| A book has each key once, and at most as many entries as certificates were looked at | `Keys.collect-apart`, `within` |
| A stream taken in two parts gives the same book | `Keys.in-parts` |

**Missing numbers.** What isn't known of a further member is read as what the ledger has at least, or 0. An anchor without an upper number is left out. All certificates stay right. Completeness is only about the numbers that were read: a five that exact numbers would show can be missing, or its entry can be too small. An empty book doesn't say that nothing is shared. CA37F's chain is the example with all numbers known (`Controls.not-seen`).

**The strict case can't be made of blocks.** Its members are sets of three things: all three, and then all three, two, two. That is 7 against 6, and two things are in all. For blocks each further member has all of the anchor or at most half of it. A positive excess then needs all but one of them to have all of it. What the last one has is the excess.

## 4. The stream

`Stream.evidence b sizes` takes a ledger, answers for fours, a bound b and the sizes of the anchors. Nothing is solved.

1. The largest choice of each anchor comes first, so the beginning is CA37F's scan.
2. Then all choices of each anchor with a positive excess follow.
3. Only the first b certificates are looked at. Anchors after that aren't read.
4. A certificate gets the key of its five members, in the order of their places. The book keeps the greatest number for a key.

To find all choices, each further member is kept with the largest entries from it on. So a part without a positive excess is never entered. This test uses the theorem about the largest choice.

To go on, `collect` takes the old book and the rest of the stream.

## 5. Compared

[`run.py`](../../agda/ca38f/run.py) asks the compiled program about CA36R's 3,000 held-out families. 1,114 aren't settled by pairs and triples. The account counts rows for each five and each two of its blocks.

| Way, anchors of two | Families with a five | Fives | Greatest numbers added up | Anchors read | Further members read | Groups judged |
| --- | --- | --- | --- | --- | --- | --- |
| CA37F, the first | 773 | 773 | 973 | 13,511 | 56,949 | 9,986 |
| CA37F, the largest | 773 | 773 | 1,065 | 29,956 | 138,386 | 22,856 |
| 1 certificate | 773 | 773 | 973 | 13,511 | 56,949 | 9,986 |
| 4 certificates | 773 | 1,461 | 1,050 | 23,880 | 107,304 | 18,948 |
| 16 certificates | 773 | 2,562 | 1,065 | 29,904 | 138,053 | 29,455 |
| 64 certificates | 773 | 3,522 | 1,065 | 29,956 | 138,386 | 36,957 |
| All | 773 | 3,667 | 1,065 | 29,956 | 138,386 | 39,074 |

- **The whole book is the account's for each family,** entry by entry. Each number is exactly what the five share, as `exact-if-positive` says.
- **The first certificate is CA37F's first five, and the greatest number is CA37F's largest,** for each family.
- 5,471 fives share a row. The anchors of two show 3,667 of them.
- Anchors of one as well find nothing more, and need 57,528 further reads.
- A stream has up to 212 certificates and a book up to 55 entries.
- With small budgets for pairs and triples, 987 of 2,400 books aren't empty. None of their 2,937 entries claims too much.

## 6. Cost

Medians of seven rounds after a warm-up, on an idle machine with normal optimisation. The times are for a whole process with CA36R's client before the look. Starting and stopping takes 0.9 ms. [`times.txt`](../../agda/ca38f/times.txt) has all twelve requests and [`raw.csv`](../../agda/ca38f/raw.csv) the samples.

| Requests | No look | CA37F, the first | CA37F, the largest | 16 certificates | All |
| --- | --- | --- | --- | --- | --- |
| 200 open families, ms | 441 (402–550) | 441 (422–449) | 457 (427–571) | 467 (430–594) | 498 (450–599) |
| The same, MB allocated | 615 | 630 | 644 | 664 | 681 |
| 9 blocks of 4 kinds, five times, ms | 33 (31–40) | 32 (30–42) | 37 (35–47) | 35 (30–42) | 47 (43–54) |
| The same, MB allocated | 31 | 31 | 32 | 33 | 54 |
| 12 blocks of 6 kinds, five times, ms | 138 (127–172) | 168 (133–185) | 157 (125–189) | 152 (133–168) | 168 (159–205) |
| The same, MB allocated | 147 | 147 | 150 | 150 | 221 |
| 12 rings, nothing to find, five times, ms | 196 (177–205) | 246 (236–276) | 248 (242–360) | 252 (223–362) | 248 (228–299) |

- The ranges overlap in most rows. The allocation is steady, and is the better guide for small differences.
- Where many blocks are equal, the whole stream is long: 9 blocks give 66 entries and 12 blocks give 120. A bound of 16 avoids that cost, but 16 certificates name only 6 and 10 different fives there.
- **Live data** is at most 0.5 MB where a five is found. It is at most 0.3 MB more than without a look. It is the most that a collection saw in one more run with `-G1 -A64k`.
- No run was stopped by a time limit.

## 7. Refused and broken copies

| Refused file | Claim | Passing neighbour |
| --- | --- | --- |
| `UpperBound` | The excess of the strict case is no less than what all share | The smaller of both is the excess |
| `EmptyIsNone` | The chain's book is empty, so its five share nothing | The book is empty |
| `TwoEntries` | The same five in two orders have two entries | They have one |

Eight planted faults, each in a copy, are refused by Agda: a part entered too late, a part judged by too few members, a wrong limit, a forgotten certificate, the first number kept instead of the greatest, members left in the order found, an anchor that hides the next, and a further member read from its anchor.

## 8. Limits

- The whole stream can be long: with n blocks there can be a certificate for each anchor and each three others. The bound b is for that.
- The order after the first part is that of the anchors, not of the numbers. A small bound sees some fives several times.
- The number of reads is counted by the compiler's coverage tool, not proved.
- `first-hit` is for one size of anchor. CA37F's search goes to the next size only if nothing was found, and this stream takes all sizes.
- `run.py` is run by hand. CI checks the modules and the refused files. The whole `agda/scripts/check.sh` runs in CI only.
- No assumption is left open.

**For CA38S:** an entry with the key k comes with five different members (`Right-entry`), so it can go into a bound that adds entries with a common block. Since positive excesses are exact when the numbers are, a second anchor can't improve an entry then. It can if the ledger has only an upper limit for the first anchor.

## 9. Commands

| Command, in `agda/` | Result |
| --- | --- |
| `bash caf2/run.sh roots $(cat ca38f/roots.txt)` | Accepted |
| `python3 -B caf3/gate.py inventory --base ee6f58ca…` | Accepted |
| `nix-shell toolchain.nix --run 'python3 ca38f/run.py check'` | The recorded text |
| `nix-shell toolchain.nix --run 'python3 ca38f/run.py measure 7 ca38f/raw.csv'` | `times.txt` |
| `mypy --strict ca38f/run.py` | No issues |
