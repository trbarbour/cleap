# Report: step M33 (which finder should a client ask first?)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-588.md`, M33 (PR 625) · base: main b5119ef4, Lean 4.36.0 · module: `Cleap/Bridge/M33First.lean` · tests: `M33Tests.lean` · measurement: `scripts/m33`, with the protocol that was fixed first in `PROTOCOL.md` · trace: `doc/trace/M33.md`

**Ask the finder of step M30 first. This advice is provisional, because the repository has no record of what users ask.** It is for Tim to decide, and this step changes no command.

- **The order can't change an answer.** That is proved for any finders whose replies are checked (`inTurn_perm`). It changes only the evidence and the cost.
- **The elimination of step M27 answered nothing that the finder of step M30 left open**, on all 10,378 requests. M30 answered 4,755 of them that the elimination left open. So asking the elimination second gained nothing here.
- **Time doesn't separate the two orders.** The kernel's check of the evidence takes 10 to 40 ms at the median, and both searches take far less. Neither order was better by the fifth that the protocol asks for.
- **Neither finder replaces today's command.** It answers 48 of the 216 checked-in client requests that both finders leave open, all outside their grammar. Inside it M30 answers all 148. The finder of step M30 answers 25 of the 37 that the command leaves open.
- **A command that finds nothing is slow today.** The kernel then repeats the whole search: at least 16 s at the median on such requests of the sample, and up to 10 GB.
- **I wrote step M27's finder, and the comparison favours the other one.** Requests, limits and the rule for the advice were committed before anything ran.

## 1. What is proved

`M33First` puts today's command and both finders into one type. A `Reply` is "no" or "yes" with evidence that was checked on the original term, or a miss with its reasons.

`table` in that module stands for the command. **The kernel confirms that it answers as the generated command does** on all 299 request lines of the client set, with each query's own hints or
checker (`m33_command` in `scripts/m33`). Answers that a file supplies itself are left aside: three requests have one.

| Statement | Meaning |
| --- | --- |
| `Reply.says`, `Reply.agree` | An answer says what the term does, so two answers to one request agree |
| `inTurn_answer`, `inTurn_perm` | Finders in turn answer exactly what one of them answers, in any order |
| `inTurn_mono` | One more finder loses nothing |
| `elim_never_yes` | The elimination never says "yes" |
| `elimAny_ended` | Where the elimination of the guards says "no sum", no multipliers at all pass the rule `freeN` |

**The last one is all that this miss may say.** It is proved for the guards, not for the rows with a value's equation. `ended_twice` has it for `2a = 3` and for `2a = 4`. The miss is the same, and the first request has no result while the second has one.

**Where the claims stop:**

- "M30 finds every sum that the elimination finds" is an observation, not a theorem. With one simplex step instead of 1,000 it fails (`fewer_steps`).
- Two misses say nothing. `both_miss` has a request that both leave open and that has a solution.

## 2. What was compared

| Way | Limits, each in its own units |
| --- | --- |
| Today's command, with the table of the request | none |
| The elimination of step M27 | 500 rows, 500 combinations, numbers to 10^9; for a value once more, with its equation |
| The finder of step M30 | 8 rounds, 1,000 simplex steps, 60 facts |
| M27 then M30, and M30 then M27 | those of each |

The units can't be converted: a combination makes one row, and a simplex step changes them all. **Both finders read the same rows** on all but two requests, whose input is undefined. There the elimination keeps a guard whose constant it can't read, and M30 leaves it out.

| Set | Requests | What it is |
| --- | ---: | --- |
| Client | 216 | every closed request that the files under `Cleap/` make of a generated table; 148 are inside the finders' grammar |
| Narrow | 3,000 | 1,000 systems with 2 to 4 unknowns: any result, 0, 3 |
| Wide | 1,000 | 500 systems with 5 to 8 unknowns and 6 to 12 guards: any result, 3 |
| Equalities | 2,000 | 1,000 systems with 2 to 4 equations that share unknowns: any result, 0 |
| Neighbours | 1,800 | the same kinds, moved until a drawn point is a solution |
| Permuted | 1,800 | 600 of the systems, with guards reversed, rotated, or unknowns reversed |
| E | 562 | regression only, no part in the advice |

**Representative requests are missing.** The client requests are examples and tests, which their authors chose. Of the 25 inside the grammar that the command leaves open, 9 come from files of the steps M13 to M25, which built such searches. 34 more request lines stand under a quantifier or use a local name, and were left out.

## 3. Answers

"No" and "yes" for each way alone, and what is left:

| Set | Today: no, yes, open | M27: no, open | M30: no, yes, open | Open for all three |
| --- | ---: | ---: | ---: | ---: |
| Client | 104, 75, 37 | 88, 128 | 99, 57, 60 | 12 |
| Narrow | 986, 1,976, 38 | 1,013, 1,987 | 1,020, 1,825, 155 | 4 |
| Wide | 358, 257, 385 | 507, 493 | 670, 100, 230 | 61 |
| Equalities | 1,661, 142, 197 | 1,721, 279 | 1,831, 128, 41 | 17 |
| Neighbours | 0, 1,700, 100 | 0, 1,800 | 0, 1,541, 259 | 17 |
| Permuted | 820, 680, 300 | 919, 881 | 1,050, 550, 200 | 54 |
| E | 0, 0, 562 | 403, 159 | 452, 83, 27 | 27 |

No two answers contradict each other, and all "neighbours" that are answered say "yes".

**Evidence.** M27's is multipliers for the guards, for which the command's library has the rule `freeN`, or multipliers with the value's equation. M30's is a derivation or a point. **The library has no rule for a derivation**, so the command can't show one yet.

**Misses of M27.** Mostly it says "no sum" and met no limit. The request is often settled all the same, by another way:

| Set | "No sum" | In fact "yes" | In fact "no" | Unknown here |
| --- | ---: | ---: | ---: | ---: |
| Client | 72 | 54 | 14 | 4 |
| Narrow | 1,987 | 1,976 | 7 | 4 |
| Wide | 261 | 218 | 3 | 40 |
| Equalities | 239 | 150 | 73 | 16 |

Of the wide requests 232 more met a limit, nearly always that of 500 combinations. 56 client requests ask for a value whose equation isn't read.

**Misses of M30.** Inside the grammar almost all are "no new fact"; 16 met the limit of 60 facts and 2 that of 8 rounds. Outside the grammar, on 60 client requests, it found numbers that don't check on the term, and so gave no answer.

**On the requests where the first finder stops:** M30 second adds 68 client answers, 1,832 narrow, 263 wide and 238 with equalities. M27 second adds none in any set.

**Permutations.** M30's exclusions didn't depend on the order of guards or unknowns: only its points did, 41 times. The elimination gained or lost an exclusion 5 times, when the unknowns were reversed. Today's command changed 50 times.

## 4. Cost

**Compiled search**, in microseconds: median and 99th percentile over the requests, each the median of 5 runs in changing order.

| Set | Today | M27 | M30 | M27 then M30 | M30 then M27 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Client | 3, 3,930 | 8, 299 | 3, 26 | 10, 308 | 3, 52 |
| Narrow | 3, 4,890 | 33, 298 | 4, 72 | 39, 344 | 4, 277 |
| Wide | 10,100, 152,000 | 2,870, 15,800 | 92, 3,770 | 3,120, 16,900 | 81, 14,400 |
| Equalities | 10, 49,900 | 79, 1,040 | 9, 179 | 84, 1,060 | 8, 375 |

M30 is the faster search by a factor of 3 to 31 at the median. In the order M30 then M27 the 99th percentile is mostly the elimination, which then runs only where it finds nothing.

**The kernel's check of the evidence**, in milliseconds, on the requests that both answer:

| Set | Requests | M27: median, 99% | M30: median, 99% |
| --- | ---: | ---: | ---: |
| Client | 88 | 14, 137 | 15, 120 |
| Narrow | 1,013 | 11, 32 | 13, 35 |
| Wide | 507 | 31, 69 | 39, 77 |
| Equalities | 1,721 | 14, 36 | 17, 40 |

M27's evidence is a little cheaper, by 1 to 8 ms at the median. The faster search doesn't make up for that, nor does it matter much.

**Search and check together**, which the rule compares:

| Set | M27 then M30: median, 99% | M30 then M27: median, 99% |
| --- | ---: | ---: |
| Client | 11.9, 51 ms | 12.4, 51 ms |
| Narrow | 15.2, 33 ms | 15.8, 33 ms |
| Wide | 35.1, 92 ms | 38.7, 85 ms |
| Equalities | 14.7, 53 ms | 18.0, 51 ms |

**Whole commands from a cold start**, on a sample of 171 requests that the protocol picks: the first two for each pair of replies in each set. Each is a new Lean process, three times per way. A process that only reads a request takes 1.2 s. Today's command has the kernel repeat its search, and the finders hand over evidence. It does so too where it finds nothing, as `#logic_neg_show` does. **For today's command these numbers are lower bounds.** They are for the search and its answer alone, since the generated systems have no generated command to run. A finder that stops claims nothing, so nothing is checked.

| Way | Whole process, s: median, most | Kernel, ms: median, most | Search in the interpreter, ms: median, most | Memory beyond the empty process, MB: median, most |
| --- | ---: | ---: | ---: | ---: |
| Today | 1.60, over 60 | 297, over 60,000 | 7, 2,050 | 36, 10,200 |
| M27 | 1.23, 1.8 | 0, 63 | 15, 180 | 2, 18 |
| M30 | 1.23, 1.7 | 29, 84 | 2, 50 | 7, 19 |
| M27 then M30 | 1.27, 2.0 | 28, 90 | 18, 210 | 7, 19 |
| M30 then M27 | 1.24, 1.6 | 28, 90 | 2, 235 | 7, 19 |

These are medians of the three runs. The kernel's 0 for M27 is a request without an answer. **Today's command is slowest where it finds nothing**: for the 60 such requests the whole process takes 18.5 s at the median, and 4 passed 60 s. On 48 of the 60 M30 has an answer, in 1.3 s at the median and 1.7 s at most.

**The real command takes about twice as long as this.** `#logic_neg_show` itself, on the 20 client requests of the sample, in seconds beyond an empty process, against the row "Today" on the same requests. It also reads the status and its reasons, confirms the full status and prints a text:

| Today's answer | Requests | `#logic_neg_show`: median, most | As measured above: median, most |
| --- | ---: | ---: | ---: |
| No | 8 | 0.34, 0.55 | 0.18, 0.45 |
| Yes | 7 | 0.45, 1.6 | 0.28, 0.70 |
| None | 5 | 0.96, 7.7 | 0.33, 3.5 |

A command built on a finder would have such work too, and it isn't in the finders' rows either.

**The start of Lean hides every difference between the finders.** Single runs varied by up to a few seconds, so I draw nothing from the tails of the whole process.

**Size of the proof** in the `.olean` file, beyond the request: a derivation has 7.9 KB at the median and 15.3 KB at most, a point 3.5 and 4.4, multipliers for the guards 4.9 and 6.1, multipliers with the equation 4.3 and 5.0. A repeated search has 4.6 at most.

**The evidence is worth handing over.** If the kernel repeats the finders' searches instead, M30's takes up to 31 s and 3.8 GB, and M27's up to 11 s and 1.4 GB.

**Memory of the compiled search:** 75 to 133 MB for a whole set in one process, and the ways differ by about 25 MB at most.

## 5. The rule, and what I suggest

The protocol's rule, step by step:

1. No contradiction.
2. The finders answer 563 client and new generated requests that the command leaves open, so keeping only the command loses answers.
3. Neither order is better by a fifth, in any of the eight comparisons.
4. So the finder that answers more alone goes first: M30 with 5,730, against 3,329 for M27.
5. Only 25 client requests are inside the grammar and open today, fewer than the 50 that the protocol asks for. **So the advice is provisional.**

For Tim to decide, if a finder goes into the command:

- **P1. Take M30's finder, and leave the elimination out** until a request turns up that only the elimination answers. As a second stage it cost up to 25 ms on wide requests and gave nothing. This goes further than the rule, which only orders the two.
- **P2. It needs a rule for derivations in the library first.** Until then only M27's guards fit the command as it is. If that rule isn't wanted, M27's finder is the one that can be used today.
- **P3. Keep the command's own checker and its sources of results.** They answer what is outside the grammar. But its repeated search is dear. On the 70 requests of the sample that both it and M30 answer it costs the kernel 132 ms at the median and 5.8 s at most, against 32 and 81 ms for M30's evidence. So whether a finder should come *before* the command's checker is worth its own step. Where the command finds nothing, a finder that answers saves the seconds that the kernel spends on confirming that.
- **P4. Collect requests from users before making this final.** The comparison can be run again on them with the same script.

## 6. Checks, trusted inputs, and what is open

| What the brief asks | Evidence |
| --- | --- |
| Corpus and limits frozen before timing | `PROTOCOL.md`, `corpus.sha256` and `Client.lean`, in the first commit of this step |
| The command compared is today's | `m33_command`; `M33Tests` `with_hints`, `with_choices`, `undefined_input` |
| Equal inputs | `sameRows` in `Measure.lean`, on each request |
| Successes by evidence, stops by reason, overlaps and losses | section 3; `summary.txt` |
| Exclusions checked on original terms, points checked | the type of `Reply`; 32,852 pieces of evidence once more in `summary.py`, without Lean; 14,057 theorems in Lean's kernel, with one spoiled piece of evidence of each kind refused in each set |
| Both orders where the first stops | section 3; `inTurn_cons` |
| Search, kernel, proof bytes, memory and latency apart | section 4 |

**Commands:** `scripts/m33/run.sh DIR`, about three hours. **Raw data:** `scripts/m33/summary.txt`, `cold.tsv`, `cold-table.tsv` and `show.tsv`; the rest is made again by the script.

**Corrected after two reviews:** the way `table` wasn't quite the command, and its times are lower bounds. `PROTOCOL.md` says what was wrong and what was measured again. The advice didn't change.

**Machine:** a cloud container with 4 processors, Intel Xeon at 2.30 GHz, 15 GB, doing nothing else. No other thread shares it.

**Run locally**, all with exit code 0, on Lean 4.36.0 with main 4f7a4414 merged: `lake build --wfail` (2,248 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the scripts. The finders were measured on b5119ef4 and the command again on 084b652c. All answers of the finders were the same both times. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m33/lakefile.toml` and in each cold command.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M33Tests` and required for each theorem of the measurement. No hole, choice or audit exception.

**Trusted:** Lean's kernel for every theorem. For counts and times, also the compiler and the scripts.

**Open:** requests from users; whether M30 finds every sum that exists within its limits; systems larger than 8 unknowns.
