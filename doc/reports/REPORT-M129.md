# Report: step M129 (a proof for inputs that are pairs of written numbers)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1017.md`, M129 (PR 1033) · base: 6e98e1c3dd945540de99df884d82dddcf21c889b (#1021), Lean 4.36.0 · module: `Cleap/Bridge/M129Pairs.lean` · tests: `Cleap/Tests/M129Tests.lean` · trace: `doc/trace/M129.md` · the rules were written down before the measurements, in `scripts/m129/PROTOCOL.md`

**Step M103's proof extends to pairs with one more lemma, and costs the kernel no more than before.** With a pair such as `(0, 10^30)`, whose second number no guard reads, `#logic_neg_show` would answer in 0.06 s. Today it gives up.

**The six client requests with a pair gain nothing.** Their numbers are small. Five get the proof, and the sixth has an unknown and keeps the test.

A study: no table and no command changes.

## 1. What is proved

M103 replaces the test that all inputs are total by a proof, if every input is written as a number. An input that is a pair isn't recognised, so the test stays. Now an input may be a pair, a pair of pairs, and so on, if every leaf is written as a number.

- **The reply is the same** by M103's own theorem, `settled_eq`. It asks only for a proof that the input is total, wherever that comes from.
- **All or nothing.** There is no proof if one leaf is an unknown, is written in another way (`succ …`, a bit), or isn't known yet. Then the whole test stays. This differs from step M115, which mixes the two.

Two forms of the proof:

- **`steps`**: `Total.pair` for each pair, `total_cons` for each input.
- **`tree`**: a tree of numbers says what the input is, and one theorem holds for all trees (`Trees.total`). The type `Tree` has no place for anything but numbers and pairs.

## 2. Size and work

The kernel's work in thousands of heartbeats, and the size of the proof with equal parts counted once:

| Inputs | M103 | `steps` | `tree` | the test |
| --- | ---: | ---: | ---: | ---: |
| 8 numbers | 1.7 (122) | 2.0 (148) | 9.6 (97) | 18.4 |
| 64 numbers | 38.4 (906) | 41.1 (1,100) | 72.6 (657) | 222.3 |
| 8 uneven pairs | no proof | 2.1 (172) | 10.0 (117) | 20.5 |
| 64 uneven pairs | no proof | 31.2 (1,180) | 66.9 (733) | 226.1 |
| … with 10^30 at each leaf | no proof | 31.2 (1,180) | 66.9 (733) | not run |
| 64 pairs, each with one part twice | no proof | 29.6 (796) | 80.1 (413) | 182.2 |

- **`steps` is the better form.** It takes 7 to 12% more than M103 on M103's own inputs, within the limit of 20%. For pairs the work is about the same as for as many numbers.
- **`tree` is a third smaller, but the kernel does two to five times the work.** It must compute the tree's value and compare it with the input. So it misses the limit.
- **The size of a number doesn't matter** in either form.
- **Equal parts must be shared.** Written out as a tree, the proof for 64 pairs with one part twice would have 10^23 nodes. The program looks at each part once, and the kernel checks it once.
- **Uneven pairs:** written out, `steps` grows with nearly the square of the depth, because each lemma names both parts. With equal parts counted once it grows evenly.

All of this takes milliseconds: 6 ms for finding and checking the proof for 64 pairs.

## 3. Requests

Medians of five runs, in ms, with thousands of heartbeats:

| Request | Today | `steps` | Proof |
| --- | ---: | ---: | --- |
| `qa` at (0, 7), is (0, 7) a result? | 45 (464) | 49 (433) | yes |
| `qa` at (2, 7), (2, 8)? | 56 (526) | 55 (520) | yes |
| `qa` at (⊥, 7), (0, 7)? | 20 (200) | 20 (199) | no: an unknown |
| `qt6` at (0, 7), (0, 7)? | 53 (490) | 55 (484) | yes |
| `qt6` at (2, 7), (2, 8)? | 64 (535) | 62 (534) | yes |
| `qt7` at (2, 7), (2, 8)? | 56 (498) | 55 (493) | yes |
| `qa` at (0, 3,000), any result? | 596 (6,876) | 66 (490) | yes |
| `qa` at (0, 10^30), any result? | gives up | 62 (513) | yes |
| `qa` at (2, 10^30), any result? | gives up | 78 (594) | yes |
| `qa` at (0, `succ` 10^30), any result? | gives up | gives up | no: a successor |

All messages are the same where the command answers today. No request is more than 100 ms slower.

## 4. If it is wanted

**P1.** `writtenTotal?` in `NegShow.lean` gets a case for pairs, with `Total.pair`, and `written` becomes `total_cons`. That is about ten lines, one way for numbers and pairs. It is small, and more uniform than today. But only the tutorial and one test file have such inputs.

## 5. Checks

**Commands:** `scripts/m129/run.sh DIR`, one minute. **Raw data:** `requests.tsv`, `shapes.tsv`, `summary.txt` there.

**Axioms:** `Trees.total` and `total_cons` depend on none, `settled_eq` on `propext`. **Assumptions:** none beyond the theorems' own.

**Failures of the rules fixed before:** the form `tree` misses the limit of 20%. A pilot run used up the memory, because the kernel was asked to count 10^30, so the test isn't run there.

**First unmet obligation:** no generated query takes a pair of pairs (`#logic_pair_source` refuses it), and none returns only one part of its pair. So deeper pairs are tested without a query.
