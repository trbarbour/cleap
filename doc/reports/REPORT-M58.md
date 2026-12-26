# Report: step M58 (sums of three unknowns in the finder)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-692.md`, M58 (PR 726) · base: main da85c381, Lean 4.36.0 · finder: `Cleap/Bridge/M58Triple.lean` · tests: `M58Tests.lean` · measurement: `scripts/m58` · trace: `doc/trace/M58.md`

**Up to 16 well-chosen sums of three unknowns a round are worth their cost. All of them are not.** With the same budget, the chosen ones lose no exclusion, find 51 more solutions and lose 5, and take 2% less time.

- **On ordinary systems the gain is in solutions, not in exclusions.** On 5,944 unseen requests that step M30 leaves open, pairs and triples exclude the same 39.
- **Step M40's search for numbers finds 50 of the 51 solutions as well.** So a client that runs it after the finder gains next to nothing on ordinary systems.
- **On systems made for triples the gain in exclusions is large**: 183 exclusions instead of 65, in a fifth of the time. This shows what triples can do, and not how often users need them.
- **Shorter evidence:** where both exclude, 307 lines instead of 429.
- **All signed triples cost more than they give.** They use up the budget from five unknowns on, and lose 105 solutions and one exclusion for 49 solutions gained.
- **Where to look matters more than how much.** The active facts alone suggested the wrong sums. The sums of two guards suggest the right ones.

The rule that `PROTOCOL.md` fixed is met, so I recommend 16 chosen triples and 300 sums, if step M51's finder is used. No rule, table, command or default is changed.

## 1. What is asked

Step M41 asks in each round how large the sums `±y ± z` of two unknowns can be, and `-y` for each one, and rounds the answers. For n unknowns that is `2n(n-1) + n` sums. All signed triples are `8` times the number of threes:

| Unknowns | Pairs and lower bounds | All triples |
| ---: | ---: | ---: |
| 3 | 15 | 8 |
| 4 | 28 | 32 |
| 5 | 45 | 80 |
| 7 | 91 | 280 |

The chosen triples get votes. **A row with three or four unknowns votes for its unknowns with their signs**, three at a time: `2a + 2b - 3c + k ≤ 0` votes for `a + b - c`. The voters are the active facts, and the sums of
two guards that leave just three unknowns. The first 16 by votes are asked for, after all pairs, and the earlier one of two with as many.

| Design choice | Instead of | Why |
| --- | --- | --- |
| Pairs first in each round | triples first | a triple can then only take room from a later round |
| One budget of sums for pairs and triples | one for each | the brief. The comparison is fair, and a way that asks more pays for it |
| Sums of two guards vote as well | active facts alone | in the training 149 instead of 91 exclusions on the systems made for triples (all triples: 152) |
| Only rows with three or four unknowns vote | all rows | a row with many unknowns would vote for too many threes |
| A stop for want of sums has its own name | `closed` | something was left out, so the search isn't through |
| Step M51's `bounds`, `sums` and `State.add` as they are | a copy with triples | its theorems hold for any list of sums, and only the rounds are new |

## 2. What is proved

| Theorem | Says |
| --- | --- |
| `rounds_keeps` | what step M51's operations keep, this search keeps, whatever it asks for |
| `rounds_good` | at the end step M23's check accepts the whole archive, and each active fact is there with its row |
| `rounds_sums` | the budget of sums only goes down |
| `find_pairs` | with pairs alone, and room for them, this is step M51's finder: the same reply, evidence, work and state |
| `find_keeps` | step M30's answers stay |
| `seek_excl`, `seekValue_excl`, `seek_result` | the replies hold for the original term |

And by example, in the kernel:

- **A hidden bound** (`three_way`): four guards over four unknowns say `b - a - d ≤ 9.5` and `b - a - d ≥ 9.5`, two together for each. With triples the exclusion has 3 lines. With pairs alone the rounds are used up, 3 of them in the kernel and all 8 in the measurement.
- **Its neighbour** (`neighbour`): with one guard looser by 1 there is a solution, and the finder gives it. The old derivation is refused there.
- **A bound rounded too far** is refused (`over_rounded`).
- **A pair without room** (`displaced`): with 45 sums pairs find an exclusion of `uN:3970`. With triples, all or chosen, the sums are used up before. With 60 the chosen ones find it too.

## 3. The measurement

`PROTOCOL.md` was fixed before the unseen requests were drawn, and the selection came from other seeds. The 5,944 requests of the four ordinary sets that step M30 leaves open, with 300 sums:

| Way | Exclusions | Solutions | Solutions gained, lost | Stops | Sums paid for | Steps | Time | Lines |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| step M51, no limit on sums | 39 | 5,825 | 6, 0 | 80 | | 685,148 | 12.5 s | 429 |
| pairs | 39 | 5,819 | | 86 | 345,877 | 678,519 | 12.7 s | 429 |
| all, up to 4 unknowns | 39 | 5,825 | 10, 4 | 80 | 455,343 | 725,032 | 12.8 s | 355 |
| all | 38 | 5,763 | 49, 105 | 143 | 711,464 | 885,558 | 13.0 s | 292 of 392 |
| 8 chosen | 39 | 5,849 | 37, 7 | 56 | 388,577 | 686,521 | 12.7 s | 330 |
| **16 chosen** | 39 | 5,865 | 51, 5 | 40 | 413,598 | 687,082 | 12.5 s | 307 |

"Gained" and "lost" are against pairs with the same budget, and so are the lines, where both exclude.

**A round pays for its whole list of sums before it asks the first one.** Where a solution turns up on the way, the rest was paid for and not asked. So the column is more than the work done, and the more so the longer the lists are. The steps and the time are what was really used.

- **The five lost solutions** of the 16 chosen triples: `uN:5429`, `uK:1215`, `uK:1604`, `uK:4923`, `uT:126`. Against step M51 without a limit on sums it is 49 gained and 9 lost, with the same exclusions.
- **By set**, gained and lost: `coupled` 5 and 0, `coupled5` 10 and 1, `wider` 26 and 3, `crowded` 10 and 1.
- **The tail** gets longer: the slowest request takes 105 ms instead of 70. The 99% point stays, 18.8 ms against 19.2.
- **23 requests** get no answer in any way.

`threeway`, made for triples, 283 open requests, with 300 sums:

| Way | Exclusions | Solutions | Sums paid for | Time |
| --- | ---: | ---: | ---: | ---: |
| pairs | 65 | 99 | 46,464 | 1.23 s |
| all, up to 4 unknowns | 90 | 99 | 42,900 | 1.12 s |
| all | 183 | 99 | 31,270 | 0.37 s |
| 8 chosen | 149 | 99 | 24,215 | 0.53 s |
| **16 chosen** | 183 | 99 | 15,135 | 0.27 s |

8 chosen triples lose the exclusion of `uD:641` there, which pairs have.

## 4. Which resource is scarce

**With 100 sums instead of 300, triples cost more than they bring** on the ordinary sets:

| Way, 100 sums | Exclusions | Solutions | Gained, lost |
| --- | ---: | ---: | ---: |
| pairs | 38 | 5,595 | |
| all | 36 | 4,712 | 50, 933 |
| 16 chosen | 38 | 5,553 | 51, 93 |

- **The sums are the scarce resource**, and not the simplex steps: 9 requests stop at the steps with 300 sums, and none with 100.
- **For exclusions neither is.** Of the 40 requests that stay open with the 16 triples, 8 stop as `closed`: pairs, triples and rounding have nothing new to say there. The other stops are 23 at the sums and 9 at the steps, most of them in `crowded`.
- **The gained solutions come from corners.** After each bound the finder tries the corner of the table, so more sums mean more points. Step M40's boxes find a solution for 50 of the 51 gained requests too, and `dive` for 47 (`m40 replay`).

## 5. What this suggests

- **P1. Ask for 16 chosen triples, with 300 sums**, wherever step M51's finder is considered. The reasons are the hidden bounds and the shorter evidence. The time is the same on average.
- **P2. Never ask for all triples** beyond four unknowns.
- **P3. Don't lower the budget below 300 sums** together with triples. With fewer, pairs alone are better.

All systems are generated. How often users' requests hide a bound on three unknowns isn't known.

## 6. Checks, trusted inputs, and what is open

**Commands:** `scripts/m58/run.sh DIR` (about 9 minutes, after `lake build`), and `scripts/m58/run.sh DIR training` for the training sets. `scripts/m58/recorded.txt` is the output behind this report.

| What | By |
| --- | --- |
| Each derivation and each point, on the rows of the original term | the type of the reply, in every run |
| All of them again from the text, no contradiction between two ways, and the limits | `summary.py`, without Lean |
| Pairs with room for all sums, against step M51's finder | `find_pairs`, and `summary.py` on each request that uses fewer than 300 |
| The archive and the active facts at the end of every search | `rounds_good`, and step M23's check in every run |
| The finder itself, on small examples | Lean's kernel (`M58Tests`) |

**Timing:** one container with 4 cores and nothing else running, compiled Lean. For each request the median of three runs, the second in the reverse order of ways.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base da85c381: `lake build --wfail` (2,361 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m58/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M58Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code.

**Open:** no theorem says when the finder succeeds. The figures of the training in `PROTOCOL.md` and in section 1 aren't reproduced by one command: the version in which only the active facts vote is not in the tree.
