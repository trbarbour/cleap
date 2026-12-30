# Report: step M189 (a second search inside `(changing := x)`)

30 December 2026 · brief: `doc/TASK-LEAN-AFTER-1440.md`, M189 (PR 1508) · base: main 9af8c3685, Lean 4.36.0 · search and theorems: `Cleap/Bridge/M189Retry.lean` · query: `M189Client.lean` · tests: `Cleap/Tests/M189Tests.lean` · measurement: `scripts/m189` · trace: `doc/trace/M189.md`

**With step M182's second search, `#logic_neg_find (changing := x)` would answer more, and lose nothing.** For a query with choices the command looks for the nearest number with many single searches, and each of them is a first search alone. A private copy adds the second one. Of 820 lines about an input, 93 get better. **None is worse and none is wrong**,
compared with a program without Lean.

- **On step M180's 336 requests every open answer is settled**: the 21 changed lines are all in the queries that were built to stop a search, the six of step M182A among them.
- **On 56 new desks** 72 of 448 lines change. Here the gain is not only a proof: 37 times the reply names a nearer number, or a number where it had none.
- **It takes 121 s instead of 135 s** for 385 lines, since an open alternative takes many searches. 17 lines, all of the new desks, take 0.1 to 0.43 s longer, and 7 of these say more.
- No command, message, rule or default changes. Whether the command gets this is Tim's to decide.

## 1. A better number, or a proof that the number is the best

The brief asks to keep these apart. Counted by direction, more and less:

| What is new | Step M180's requests | Traps | Drawn | Long |
| --- | ---: | ---: | ---: | ---: |
| The same number, newly proved the nearest | 18 | 18 | 2 | 2 |
| Newly proved that no number helps | 9 | 11 | 1 | 1 |
| A nearer number, and proved the nearest | 0 | 0 | 23 | 0 |
| A first number, and proved the nearest | 0 | 0 | 14 | 0 |
| Weaker than before | 0 | 0 | 0 | 0 |
| As before | 717 | 163 | 344 | 317 |

- **Where the guards that stop the search can't hold** (step M180's queries, the traps), the number was right already. What is new is the proof: "2 less is enough (3) ... whether a smaller change is enough is undecided" becomes "exactly 2 less is enough (3)".
- **Where they can hold** (most of the drawn ones), the old reply missed a nearer number. From 8 it says "5 less is enough (3)", and with the second search "exactly 3 less is enough (5)".

The six lines of step M182A, section 2, are `late`, `lateLast` and `alone` at 4 and 5. All six are exact now, with the numbers that they had.

## 2. Requests

| | Requests | Lines about an input | with a "no" | Changed |
| --- | ---: | ---: | ---: | ---: |
| Step M180, recorded | 336 | 596 | 372 | 21 |
| New desks: `trap`, step M175's trap with new numbers | 48 | 96 | 96 | 29 |
| `drawn`: by lot from the searches that missed a division in step M182 | 96 | 192 | 192 | 40 |
| `long`: step M186's slow ones | 80 | 160 | 160 | 3 |

- **The command's own lines are as recorded**: 366 of the 372 with the same number of searches too. The other six are the ones above. They have no record, since the plain reply was open before step M182A. Step M180's record is unchanged.
- **The copy is the command** where it has the command's search: by theorem for one alternative (`one_plain`), and in all 820 lines.
- **Can the judge fail?** It noticed all 2,506 wrong answers that were made from right ones.

**A first search that uses up its steps** has no second one, by step M182's rule. That is so for `long_open`, `long_held15` and `long_held16`, and for the test query `parts`. Their lines stay as they are, with the open alternative named. 57 directions of the new desks are still open with the second search,
since neither search has an answer there.

**All that the plain reply uses** (`whole`, with step M174's division before the first search) gave the same answers as `retry` in every line. So the small change is enough.

## 3. What is proved

| Statement | What it says |
| --- | --- |
| `retry_keeps` | An answer of a single search is never lost or changed |
| `one_plain` | With the command's finder the copy's search is the command's |
| `one_keeps` | Where the command settles an alternative and its first question was answered, the retry changes nothing in it |

**What isn't proved**: if the first question of an alternative stopped, a second search may bring a number that is far away, and then the next ranges are others. In principle a later search could stop there where it didn't before. This was counted, and it didn't happen.

Nothing new is trusted. What a finder brings goes through the command's check (`M180Seek.claim`). The tests give it two wrong finders. The kernel refuses what they bring, and the line says that this is undecided.

## 4. Times

One process, nothing beside it, three repeats with the sides in turn, medians. Each number is for one line about one input, with both directions.

| | Lines | Before, s | With the second search, s | Searches | Million heartbeats |
| --- | ---: | ---: | ---: | ---: | ---: |
| `stops` | 29 | 17.6 | 9.1 | 350 to 231 | 137 to 58 |
| `ride`, `boxes`, `pairUp`, `eight`: nothing stops | 132 | 21.5 | 21.6 | 1,715, the same | 46, the same |
| New desks: `trap` | 48 | 11.1 | 7.7 | 412 to 355 | 62 to 32 |
| `drawn` | 96 | 30.9 | 32.7 | 821 to 754 | 155 to 166 |
| `long` | 80 | 53.8 | 50.4 | 634 to 627 | 319 to 299 |

44 lines are more than 100 ms faster. **17 are more than 100 ms slower**, all at the point (8, 4) and about `need`, in ms:

- They say more than before: `drawn7` 254 to 400, `drawn9` 301 to 429, `drawn10` 345 to 538, `drawn12` 214 to 326, `drawn17` 567 to 722, `drawn18` 251 to 436, `drawn21` 221 to 331.
- They say the same, since the second search stops too: `drawn3` 1,661 to 1,862, `drawn4` 2,605 to 2,733, `drawn5` 2,319 to 2,531, `drawn6` 2,129 to 2,502, `drawn11` 442 to 630, `drawn19` 460 to 665, `trap1` 397 to 600, `long_held12` 2,480 to 2,617, `long_held14` 1,162 to 1,590.
- `long_open` 5,840 to 6,183. It has no second search in the question that stops it, so this may be noise.

## 5. If Tim wants it

The change is one place: `M167Seek.Question.ask` takes the search of the plain reply. That covers queries with and without choices. **Only those with choices were measured here.** The others use the same question, so they would need their own count first.

Again: `lake build` in `scripts/m189`, then `python3 scripts/m189/measure.py tables scripts/m189/data`.
