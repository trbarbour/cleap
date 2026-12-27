# Report on step M141: long evidence in real applications

Brief: `doc/TASK-LEAN-AFTER-1033.md`, M141. Base: b19ded70933e805712f383c5b68402905aaaf960. Theory: `Cleap/Bridge/M141Pick.lean`. Tests: `M141Tests.lean`. Measurement: `scripts/m141`. **No command, limit or default changes, and no command uses this.**

## 1. Result

**On step M121's bakery and exams, no other way to look lines up is worth having.** Step M112 made the check of made derivations two to thirteen times faster at 200 lines and more. On these real ones, with 45 to 86 lines, reading and checking together get at most 5% faster by a check that takes the same evidence. The protocol
asked for 10%.

- **The time is elsewhere.** The lookups are a small part. Most of the check is adding up rows as wide as the request, 42 to 91 numbers each. Reading the evidence as source takes longer than checking it, up to 2.5 times as long.
- **Choosing a way costs short derivations 3%.** So a dispatch fails the protocol's 2% as well.
- **The first wrong line is the same by every way**, early and late. That is proved for all derivations, and the kernel confirmed it on every request here.
- **The public graph can express the plan for 56 days, but not at Lean's usual limits.** With 400,000 heartbeats and a depth of 1,000 for `#logic_graph` and `#logic_neg_table`, `#logic_neg_confirm` accepts the 57 lines (section 5). At the usual limits 40 days work, with 41 lines.

**Recommendation: keep today's check.** If long derivations of narrow rows ever turn up, `checkNear` is the one to take: it costs short ones nothing and needs no choice.

## 2. What was compared

| | How an earlier line is found |
| --- | --- |
| `list` | walking from the first line, today's check (step M23) |
| `tree` | in a balanced tree that the kernel makes from the list |
| `given` | in a tree that is written in the evidence |
| `near` | walking back from the latest line |
| `length` | from 16 lines on `near`, below `list` |
| `shape` | from 16 lines on `tree` if some sum has 16 parts or more, otherwise `near`. Below, `list` |

The first four are step M112's. The two choices are `checkPick` with a function that looks at the derivation, so the kernel pays for looking. `checkPick_eq` says that **for any such function the answer is today's answer**, with the same first wrong line and the same reason. A bad choice can only cost time.

The long requests are seven of M121's recorded derivations with no line to spare. The bakery's end in one sum that names every line. The exams' lines name the line before.

## 3. Long derivations

Medians of three on an idle machine, in ms. `scripts/m141/PROTOCOL.md` was fixed before.

| Request | Lines | Parse | Elaborate | Kernel, `list` | `tree` | `given` | `near` | `length` | `shape` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 days | 6 | 1 | 26 | 30 | 28 | 31 | 28 | 28 | 29 |
| 28 days | 20 | 3 | 181 | 196 | 188 | 192 | 201 | 182 | 187 |
| 56 days | 45 | 18 | 1,337 | 826 | 815 | 797 | 791 | 782 | 780 |
| 84 days | 74 | 37 | 4,689 | 2,095 | 2,058 | 2,002 | 2,060 | 1,970 | 1,765 |
| 91 days | 86 | 49 | 6,006 | 2,436 | 2,611 | 2,347 | 2,529 | 2,500 | 2,423 |
| 5 exams | 24 | 5 | 235 | 236 | 212 | 224 | 221 | 220 | 225 |
| 7 exams | 60 | 18 | 1,627 | 1,406 | 1,311 | 1,245 | 1,277 | 1,409 | 1,238 |

Reading and checking together, as a ratio to `list`:

| Request | Lines | `tree` | `given` | `near` | `length` | `shape` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 56 days | 45 | 1.00 | 0.97 | 0.98 | 0.98 | 0.98 |
| 84 days | 74 | 1.00 | 0.84 | 1.00 | 0.98 | 0.95 |
| 91 days | 86 | 1.02 | 0.86 | 1.01 | 1.01 | 1.00 |
| 7 exams | 60 | 0.97 | 1.01 | 0.96 | 1.00 | 0.95 |

- **Making the tree is cheap**: 12 to 29 ms from 45 lines on, about 1 to 2% of the check. Getting the derivation into the kernel takes 6 to 17 ms.
- **`given` gains 14 to 16% on the two longest plans, and nothing on the exams.** The gain is in elaborating the text: a tree of lines is read faster than a list of 74. It needs another form of evidence, and it fails the protocol on the exams.
- `length` and `near` do the same work on all these but the first, and differ by up to 10% on one request. So differences below a tenth on a single request mean little.

**One line wrong.** With line 0 wrong each way answers in 3 to 56 ms, and with the last line wrong in about the time of the whole check. The kernel confirmed the same refusal each time. These were timed once each.

**100 ms slower than today**, at the median: `tree` on 91 days, +174 ms. In the single runs with the last line wrong: `tree` +105 and `given` +124 on 56 days, `near` +161 on 84 days.

## 4. Short derivations pay for a choice

1,970 recorded derivations with 1 to 15 lines: all 1,469 of step M23's search, and every third of step M30's finder. The kernel's time, summed over the medians of three, as a ratio to `list`:

| Lines | Derivations | `list`, ms | `tree` | `near` | `length` | `shape` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 489 | 3,151 | 1.06 | 1.01 | 1.03 | 1.03 |
| 2 to 5 | 1,019 | 8,962 | 1.08 | 1.00 | 1.04 | 1.04 |
| 6 to 10 | 436 | 7,793 | 1.05 | 0.98 | 1.03 | 1.03 |
| 11 to 15 | 26 | 919 | 1.00 | 0.95 | 1.01 | 1.02 |
| **all** | 1,970 | 20,825 | **1.06** | **0.99** | **1.03** | **1.03** |

That is 0.3 ms for a choice on a check of 10.6 ms. By derivation the 99th percentile is 1.45 for `tree`, 1.24 for `near` and `length`, and 1.27 for `shape`. The largest single losses are 33, 15, 8 and 11 ms.

## 5. The public graph and the plan for 56 days

`plan.py` writes the bakery's plan as a `@[logic]` query with any number of days, and gives M121's derivation to `#logic_neg_confirm` as a function. Each is a module of its own.

| Plan | Limits | Result | Whole module |
| --- | --- | --- | ---: |
| 40 days | usual | **41 lines accepted** | 26 s |
| 44, 48 and 52 days | usual | `#logic_graph` stops at the recursion depth | |
| 56 days | usual | `#logic_graph` stops at the recursion depth | 28 s |
| 56 days | 400,000 heartbeats and depth 1,000 for the graph and the table | **57 lines accepted** | 53 s |

- The usual limits are 200,000 heartbeats and depth 512. At depth 2,000 with the usual heartbeats the graph stops at the heartbeats. With the graph's limits raised and the table's not, the table stops at the depth. The confirmation needs no other limit.
- So the graph can express the plan, and the limits stop it, not the form of the query. Users can raise both for a command with `set_option … in`. I changed no default.
- This answers M121's open obligation, "a plan of 56 days through `#logic_graph`". M121 had raised the heartbeats alone.

## 6. Limits of this

- Both applications are M121's own, and no user has sent one. The exams' derivations were written by a program, and the public graph wasn't tried on them.
- The proposal's threshold is about time. The kernel's memory wasn't measured.
- That row arithmetic takes most of the check follows from what is left when the tree costs 2% and all ways to look up cost the same. It wasn't timed by itself.

**First unmet obligation:** a cheaper sum of wide rows that are mostly zeros. In the bakery's divisions 1 number of 56 to 91 isn't zero. That, and evidence that needn't be read, is where the time of these derivations is.

## 7. Checks

On the base, all exit 0: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py`, `mypy --strict` for `summary.py` and `plan.py`, and `scripts/m141/run.sh`. The theorems use at most `propext` and `Quot.sound`. Left to CI:
`scripts/test-checks.sh`. Every single time is in `scripts/m141/long.tsv` and `short.tsv`, and `summary.py` prints these tables from them.
