# Report: step M63 (one search with limits for divisors, active facts and evidence)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-692.md`, M63 (PR 726) · base: main da85c381, which has the steps M46 (PR 716) and M51 (PR 719), Lean 4.36.0 · finder: `Cleap/Bridge/M63Joined.lean` · tests: `M63Tests.lean` · measurement: `scripts/m63` · trace: `doc/trace/M63.md`

**The two limits work together, if each half of the search has divisors of its own and the early stop is used only where nothing can change.** With 60 facts, dominance and 500 divisors for each half, 3 of 41,922 requests lose the answer that they have without a limit for divisors, and 3 others gain one.

- **Step M46's early stop can't be copied.** The search reaches full lists in which the next divisor still replaces a fact (`displaced`). The copied test loses answers there.
- **The right test is proved.** Where it holds, a divisor changes no fact and no line, and stopping loses no answer (`stuck_add`, `find_early`).
- **An early stop can still lose an answer by saving work.** With one small allowance for both halves, what the first saves goes to the second, whose new facts can take the places of better ones. With an allowance for each half this can't happen, for any allowance.
- **Separate allowances matter more than the early stop.** On the largest set, 100 divisors for both halves lose 192 solutions, and 50 for each lose 4.
- **The early stop saves nothing on ordinary requests**, and 16 to 19% of the time where coefficients are large.

No rule, table, command or default is changed, and no limit is proposed for production.

## 1. The search

The first half is step M30's search with step M46's allowance. If it stops, the second half is step M51's search.

| Design choice | Instead of | Why |
| --- | --- | --- |
| The walk through the divisors takes a test for stopping | two walks | one set of lemmas serves both halves |
| `stuck`: no room for a line, or a full list that no fact ever leaves | "the list is full" | with dominance a full list still changes |
| A stop names what was left out first, and why: **exhausted** or **skipped**. Beside it stands the outer reason | one more reason in step M30's list | "closed" and "full" stay for a search that tried everything |
| An allowance for both halves, or one for each | one only | found in a trial run (section 5) |
| Steps M30, M46 and M51 as they are | copies | their theorems hold, and only the rounds are new |

What is proved, for all requests and limits:

| Theorem | Says |
| --- | --- |
| `walk_paid` | counting the cuts changes nothing, and with what is left they are the allowance |
| `stuck_add` | where the search is stuck, a cut changes no fact, line or count. It can only note that something was left out |
| `rounds_early` | in the second half the early stop gives the same answer with the same evidence, or both stop, after equal work, **with any allowance** |
| `find_early` | so does the whole search, if the allowance is enough or if each half has its own |
| `find_whole` | if no divisor was left out, this is step M51's finder: reply, evidence, work and state |
| `rounds_good` | the evidence is whole at the end, retired facts included |
| `rounds_live`, `rounds_archive`, `find_divisors` | each limit holds by itself. More guards than the limit are the one exception for facts |
| `find_keeps` | an answer of the first half stays |

## 2. A full list that still changes

`P:15159` with room for 5 facts, in the first round (`displaced`, by the kernel):

| After | Active facts | Lines | What happened |
| --- | ---: | ---: | --- |
| 2 divisors | 5, the limit | 0 | |
| 3 divisors | 5 | 2 | `a + 2b + 2 ≤ 2c` came, and the guard `2b ≤ 5a + 2c`, which follows from it, left |

So the invariant "full means finished" is false, and no proof can rule this state out. The copied test ends the search there. The right one, and none at all, find the solution (0, 0, 1) (`copied_loses`). With an append-only list and the same limits there is no answer either (`policies`).

## 3. Replies

| Reply | Example (`M63Tests`) |
| --- | --- |
| closed | `quieted`, with all 57 divisors. With 56 it isn't closed |
| full | `nested` with 4 facts and 18 divisors, which are all |
| exhausted | the same with 17 |
| skipped | `nested` with an append-only list of 5: no divisor is tried in place of 36 |
| limit of the archive | with 5 lines. Without room for any line it is "skipped" |

A coefficient of 2,000,000 costs no more than the allowance (`large`).

## 4. Policies and allowances

`scripts/m63/PROTOCOL.md` was fixed before the first run, with the changes listed at its end. All ways have 8 rounds, 2,000 simplex steps and 1,000 lines. This is with 60 facts and the early stop. "Lost" and "gained" are answers against the same policy without a limit for divisors.

| Set, requests | Policy, divisors | Exclusions | Solutions | Lost, gained | Divisors tried | Time |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `open`, 14,666 | append, 1,000 | 108 | 14,332 | 0, 0 | 1,238,392 | 13.5 s |
| | dominance, 100 | 146 | 14,208 | 192, 6 | 937,339 | 11.2 s |
| | dominance, 50 + 50 | 146 | 14,390 | 4, 0 | 822,075 | 11.3 s |
| | dominance, 1,000 | 146 | 14,394 | 0, 0 | 1,254,470 | 13.3 s |
| | **dominance, 500 + 500** | 146 | 14,394 | 0, 0 | 1,252,454 | 13.4 s |
| `tens`, 2,000 | append, 1,000 | 997 | 936 | 9, 3 | 322,385 | 1.7 s |
| | dominance, 100 | 997 | 906 | 80, 5 | 82,781 | 0.6 s |
| | dominance, 50 + 50 | 997 | 935 | 51, 5 | 72,150 | 0.6 s |
| | dominance, 1,000 | 997 | 972 | 9, 0 | 361,279 | 2.0 s |
| | **dominance, 500 + 500** | 997 | 981 | 0, 0 | 317,282 | 1.8 s |
| `scaled`, 300 | append, 1,000 | 255 | 35 | 0, 0 | 10,012 | 0.2 s |
| | **dominance, 500 + 500** | 258 | 39 | 1, 0 | 19,285 | 0.5 s |
| `thousands`, 1,000 | append, 1,000 | 572 | 291 | 0, 2 | 70,677 | 1.6 s |
| | dominance, 100 | 574 | 358 | 3, 9 | 37,386 | 2.1 s |
| | **dominance, 500 + 500** | 574 | 353 | 2, 3 | 204,786 | 3.8 s |

- **On step M46's three controls** (23,956 requests) 500 + 500 loses nothing, and neither does 50 + 50. A common 100 loses 15 solutions.
- **Dominance is the better policy** by the rule: at least as many exclusions on every set, and 38 more on `open`. Against append at the same limits it gains 66 solutions there and loses the four of section 6.
- **1,000 is the better allowance** by the rule, since a common 100 loses 192 answers on `open`.
- **More divisors aren't always better.** On `thousands` an append-only list finds 362 solutions with 100 divisors and no early stop, and 289 without a limit. The cuts fill the list.
- **Without a limit `thousands` takes 310 s** with dominance. Part of that is a fault of the program (section 7).
- **Eviction** (`both`) loses 5 solutions on `open` at 60 facts. On `thousands` it gains 28 and loses 2. With 30 facts it loses 17 exclusions on `open`.

## 5. The early stop

Dominance, `sound` against `never`:

| Facts, divisors | Set | Lost, gained | Divisors tried | Time |
| --- | --- | ---: | ---: | ---: |
| 60, 500 + 500 | `open` | 0, 0 | 0.4% fewer | 13.4 instead of 13.2 s |
| | `tens` | 0, 0 | 25% fewer | 1.8 instead of 2.2 s |
| | `thousands` | 0, 0 | 45% fewer | 3.8 instead of 4.5 s |
| 60, 1,000 | `tens` | 2, 5 | 28% fewer | 2.0 instead of 2.7 s |
| | `thousands` | 10, 7 | 7% fewer | 4.9 instead of 2.7 s |
| 30, 500 + 500 | `open` | 0, 0 | 11% fewer | 11.2 instead of 11.5 s |
| 30, 100 | `open` | 11, 85 | 4% fewer | 10.9 instead of 10.3 s |

- **With an allowance for each half nothing is lost or gained**, as the theorem says. The rule for the early stop is met there, and not with a common allowance.
- **How saving loses an answer** (`saved`): `few` with 6 facts and 5 divisors. Without an early stop the first half uses up all five, and the second finds (2, 2) without any. With it, the second half has some left, and what it derives fills the list.
- **It can go the other way too.** With 30 facts and a common 100, the early stop gains 85 solutions on `open`.
- **The saving is in the first half**, whose list only grows. With dominance the second half is stuck only when the archive is full, and that never happened with 60 facts.
- **The copied test** loses 4 solutions on `open`, 5 on `tens` and 2 on `m33`, with 30 facts and 1,000 divisors. With 60 facts it loses none that the right test keeps, because full lists are rarer: 69 on `open` instead of 1,313.

## 6. The four reported points

Step M51 reported four solutions that dominance loses. I gave both policies the same limits, from 0 to 1,000 divisors and 250 to 4,000 simplex steps:

| Request | Append finds it from | Dominance |
| --- | --- | --- |
| `T:52` | 300 divisors, 250 steps | **with 300 divisors**, and not with 1,000 |
| `T:231` | 300 divisors, 2,000 steps | never |
| `T:603` | 0 divisors, 1,000 steps | never |
| `T:923` | 300 divisors, 250 steps | never |

**No limit is the reason.** With 1,000 divisors and 2,000 steps dominance ends in "closed" on all four, with at most 43 facts and nothing left out. It has other facts, so it visits other corners. More work doesn't help, and a search for numbers after the finder (step M49) is the place to look.

## 7. A fault that costs time in step M51's finder

The first full run was thrown away, since two ways with equal work differed by 70% in time. My compiled program ran the first half again whenever the second asked for one of its numbers. **Step M51's finder does the same once**, and step M58's is written in the same way. On `open` it takes 17.7 s for the work that this one does in 13.6 s. No reply is wrong. Handing the first half over as a value repairs it (`later`).

## 8. What this suggests

- **P1. Use dominance with 60 facts, an allowance of 500 divisors for each half, and the `stuck` test**, wherever step M51's finder is considered. This isn't a proposal for production.
- **P2. Never use "the list is full" as a reason to stop** in a search where facts can leave.
- **P3. Give each part of a search its own allowance.** Then what one part saves can't change what the next one finds.
- **P4. Repair the double work** when the steps M51 and M58 are next revised.
- **P5. A limit on the length of numbers** (step M57) is a separate limit, and it isn't in here. `doc/REVIEW-LEAN-AFTER-726.md` asks for 128 binary digits beside an allowance for divisors. That can be tried once step M57 is in main.

All systems are generated. How often users' queries come to this finder isn't known.

## 9. Checks, trusted inputs, and what is open

**Commands:** `scripts/m63/run.sh DIR` (about an hour, after `lake build`). `scripts/m63/recorded.txt` is the output behind this report.

| What | By |
| --- | --- |
| Each derivation and each point, on the rows of the original term | the type of the reply, in every run |
| All of them again from the text, no contradiction between two ways, all limits, and the status of each stop | `summary.py`, without Lean |
| `find_whole` and `find_early` on the compiled program | `summary.py`, on 453,675 runs and 478,634 pairs where a run shows the premise |
| The archive and the active facts at the end of every search | `rounds_good`, and step M23's check in every run |
| The finder itself, on small examples | Lean's kernel (`M63Tests`) |

**Timing:** one container with 4 cores and nothing else running but short looks at finished files, compiled Lean. For each request the median of three runs, the second in the reverse order of ways. `thousands` without a limit ran once. **Runs of the same way differed by up to 20%**, so I rely on differences in time only where the count of divisors shows them too.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base da85c381: `lake build --wfail` (2,361 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m63/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M63Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code.

**Open:** no theorem says when the finder succeeds. With a common allowance that isn't enough, nothing is proved about the early stop of the whole search, and `saved` shows why.
