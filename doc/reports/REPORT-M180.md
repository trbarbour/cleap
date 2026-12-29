# Report: step M180 (the nearest change of an input over all alternatives)

29 December 2026 · brief: `doc/TASK-LEAN-AFTER-1379.md`, M180 (PR 1440) · base: main 792233c3, Lean 4.36.0 · theory: `Cleap/Bridge/M180Nearest.lean` · search: `M180Seek.lean` · queries and private command: `M180Client.lean` · tests: `Cleap/Tests/M180Tests.lean` · measurement: `scripts/m180` · trace: `doc/trace/M180.md`

**`#logic_neg_find (changing := x)` could also answer for a query with choices.** Today it says that this isn't read. A private version asked 336 requests of 61 such queries, 212 of them with a "no", for every input in both directions. It settled 717 directions (274 with the nearest number, 443 with "no number helps") and left 15 open. **None is wrong**, compared with trying every case without Lean.

- **A number is called exact only if every alternative rules out something nearer.** The kernel checks one exclusion for each alternative.
- **If one alternative is open, the reply says so.** A number that is enough is still given, with the alternative that takes it, but without "exactly". All 15 open answers are in the queries that were built to stop a search.
- **Each alternative costs about 40 to 50 ms**, nearly all of it for reading the query and for the kernel. The searches of one alternative take under 3 ms in one direction, or up to 0.7 s where they stop at a limit.
- No command, message, rule or default changes. Whether the command gets this is Tim's to decide.

## 1. What it says

Boxes of 6, at most three, or boxes of 10, at most two, for a size of 8:

```
size: exactly 2 more is enough (10), by alternative 2 of 2; exactly 2 less is enough (6), by alternative 1 of 2
```

And where the search of one alternative stops:

```
need: 3 less is enough (3), by alternative 2 of 2; at least 1 less is needed (5), and whether a smaller change is enough is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits)
```

The rest of the reply is the command's.

## 2. Why it is right

| Statement | What it says |
| --- | --- |
| `works_iff` | A number of the input has a result exactly where it has one in some alternative (from step M178) |
| `Low.meet_holds` | What is excluded for two alternatives together is the nearer of the two bounds. With an open one it is nothing |
| `nearest_ok` | Each answer holds about the query's own term and inputs. For "exactly" that is step M167's statement about the whole query, and that the named alternative has a result there |
| `open_inexact` | Without an exclusion for one alternative there is never "exactly", "at least" or "never", whatever the others say |

The search is trusted in nothing. `M180Tests` gives the kernel wrong proposals, and it refuses them: a plan under another alternative's number, for another number, for today's or in the other direction; evidence for one alternative only, one piece too many, two pieces exchanged, and evidence that doesn't reach as far as it says.

**Two choices in the search.**

- *Every alternative's own nearest number, or one distance for all?* One for all. Once an alternative has a result at some distance, the next ones are only asked about nearer numbers. That takes 3,714 searches in the count instead of 4,405, and at most 29 in one direction instead of 61.
- *An early alternative whose search stopped.* It is asked once more when a later one has a plan, and then only about nearer numbers. So an alternative that is open behind the nearest number doesn't take the "exactly" away (`behind`).

Where several alternatives are equally near, the first is named. This wasn't wrong in any of the 73 ties. It is not proved, and with an open alternative before the named one it needn't be the first.

## 3. The cases of the brief

| Case | Query | Answer |
| --- | --- | --- |
| Tie | `ride`, 9 people, at most 2 vehicles | exactly 1 more (3), by alternative 1 of 2. Alternative 2 takes 3 as well |
| One feasible alternative | `ride`, people | exactly 1 less (8), by alternative 2 of 2 |
| Numbers that help here and there | `boxes` at 8, 13, 30 | 10 or 6; 18 or 12; 20 |
| A stopped alternative | `late`, `lateLast`, `alone` | enough, or at least, with the open alternative named |
| A stopped alternative that doesn't matter | `behind` | exactly 3 less (3) |
| No alternative helps | `odd` | no number helps while the other inputs stay as they are |
| The ordinary answer stays | `nine` (nine alternatives), a requested value, a request with a result | the command's reply and words |

## 4. The count

The questions and rules were committed before the run (`PROTOCOL.md`). A program without Lean tries all values of the unknowns in each alternative, for every number of the input from 0 to 120.

| Requests | Asked | "No" | Exact number | No number in this direction | Open |
| --- | ---: | ---: | ---: | ---: | ---: |
| `ride`, `boxes`, `odd`: two alternatives | 91 | 50 | 77 | 63 | 0 |
| `pairUp`: four | 48 | 30 | 60 | 60 | 0 |
| `eight`: eight | 9 | 5 | 5 | 5 | 0 |
| 40 random queries, two to four | 120 | 80 | 88 | 232 | 0 |
| 12 queries with gaps, two or three | 36 | 24 | 33 | 63 | 0 |
| Searches that may stop | 32 | 23 | 11 | 20 | 15 |

- **Without a choice**: step M171's desk and crates, 62 requests, 109 lines about an input. Each reply is the command's, letter by letter.
- **Can the judge fail?** It noticed all 1,737 wrong answers that were made from the right ones: a number one further or nearer, another alternative, and "never" and a number exchanged.
- **Changed after the run**: at 6 of the 32 points in the last row the trap already stops the plain search, so the table is asked and nothing is said about a change. The judge first called these wrong. They are counted as asked, and no rule or question was changed.

**The open answers are right but not always as sharp as they could be.** `lateLast` at 7 says that at least 1 less is needed, while the evidence could show 2. After a stop the search doesn't try a smaller range again, as in step M167. Each stop costs about 0.33 s here.

## 5. Time

One process with nothing beside it, five rounds in turn, the median of each input, in ms. "One input" is both directions, on top of the plain reply.

| Query | Alternatives | Plain reply: middle | One input: middle, 95%, slowest | Of that, outside the searches: middle | One search part: middle, slowest |
| --- | ---: | ---: | --- | ---: | --- |
| `ride` | 2 | 26 | 60, 65, 66 | 59 | 0.3, 1.1 |
| `boxes` | 2 | 28 | 63, 86, 87 | 61 | 0.5, 2.7 |
| `pairUp` | 4 | 73 | 160, 178, 202 | 158 | 0.2, 2.7 |
| `eight` | 8 | 178 | 394, 397, 397 | 389 | 0.1, 1.3 |
| Searches that may stop | 2 | 37 | 414, 738, 739 | 78 | 0.5, 660 |

"One search part" is one alternative in one direction.

- **Nothing gets slower where no change is asked for.** An answer that is asked for takes more than 100 ms for 88 of 155 inputs: all 60 of `pairUp`, all 5 of `eight` and all 23 of the last row. `summary.txt` names each. None takes a second.
- The slowest is `late` at 8, 739 ms. Two searches stop there, 0.33 s each.

## 6. What isn't shown

- **First unmet obligation: a requested value** of a query with a choice. The plain reply doesn't read it either. That is step M179.
- More than eight alternatives aren't searched, as in step M178.
- The first division of step M174 isn't used here, as in step M171. It could close some open alternatives.
- Whether the alternatives of a real desk are as cheap isn't known. The generated queries are small, so that every case could be tried.

## 7. How to check it

`lake build Cleap.Tests.M180Tests` computes the replies again and stops if one changes. For the count: `lake build Cleap.Bridge.M180Client Cleap.Bridge.M171Client`, then `lake build` in `scripts/m180`, and `python3 scripts/m180/run.py ask DIR`, about 1.5 minutes with four processes. `python3 scripts/m180/run.py tables scripts/m180/runs.jsonl scripts/m180/times.jsonl` judges the recorded answers again in some seconds and prints `summary.txt`.
