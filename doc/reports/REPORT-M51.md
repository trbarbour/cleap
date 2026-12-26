# Report: step M51 (retiring search facts without breaking proofs)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-654.md`, M51 (PR 692) · base: main 790d90cb, Lean 4.36.0 · finder: `Cleap/Bridge/M51Retire.lean` · tests: `M51Tests.lean` · measurement: `scripts/m51` · trace: `doc/trace/M51.md`

**With 60 active facts, dropping the facts that a new one implies finds everything that step M41 needed 100 facts for.** That includes the ten exclusions that only a tree had at 60. No exclusion is lost, and the time is the same.

- **Dominance is enough.** At 60 facts it gives 177 exclusions instead of 139, and 14,564 solutions instead of 14,502. It loses 4 solutions, all in the set drawn to be hard.
- **Eviction isn't worth adding at 60.** It finds the same 177 exclusions and fewer solutions than dominance alone. With 30 facts it helps in total, but it loses 6 exclusions and 168 solutions that the search without it finds.
- **Retired facts must keep their evidence.** 69 of the 177 derivations use a fact that was no longer active at the end.
- **Proved for every request:** step M23's check accepts the whole archive at the end of the search, and every active fact is there with its row.

I recommend dominance alone, with 60 facts, if step M41's finder is used. No rule, table, command or default is changed.

## 1. Two lists instead of one

Step M41's state has the lines of the derivation and the facts. Here a fact can leave the second list, and the first only grows.

| Design choice | Instead of | Why |
| --- | --- | --- |
| The archive keeps every line under its number | lines that are deleted or renumbered during the search | an earlier reference can't break, and nothing has to be proved about renumbering. Step M30's `pruned` drops unused lines once, at the end |
| Dominance: a new fact pushes out those that follow from it alone | a comparison of all pairs | step M30 has the test already (`implied`), in the other direction |
| Guards can be pushed out by dominance | guards that always stay | a stronger row stands for them, and every point is tried on the original rows anyway |
| Eviction at the limit: the derived fact that no bound has named for the longest time, the first of several. Never a guard | the oldest, the largest coefficients | a fact with a multiplier in a bound has shown its use. I chose this before the first run and tried no other |
| A stop after an eviction says `facts`, never `closed` | "nothing new" | something was left out, so the search isn't through |
| The archive has its own limit and its own stop (`Found.archive`) | one limit for both | with eviction the archive can grow while the active facts don't |

What is proved, for all requests and all limits:

| Theorem | Says |
| --- | --- |
| `rounds_good` | at the end step M23's check accepts the archive, retired lines included, and each active fact is the row of its source there |
| `rounds_grows` | a line keeps its number and its text |
| `Good.holds` | every line and every active fact holds at every solution of the rows |
| `dominated_iff` | dominance doesn't change the solutions of the active facts |
| `evicted_weaker` | an eviction only makes them weaker. The other direction fails (`weaker`) |
| `rounds_live`, `rounds_archive` | both limits hold at every moment. More guards than the limit are the one exception |
| `find_off` | with both ways off this is step M41's finder: the same reply, evidence and work |
| `find_keeps` | step M30's answers stay, in every way |
| `seek_excl`, `seekValue_excl`, `seek_result` | the replies hold for the original term |

**Coverage is not among them.** Dominance keeps the solutions of the facts, but the simplex method then goes to other corners and other facts come. So answers can be lost too.

## 2. Results

161,261 requests: step M41's fourteen files, 54 neighbours of the five new requests among the ten, and 1,000 new systems with 5 to 7 unknowns (`crowded`). The counts are over the 14,666 requests that step M30 leaves open with 60 facts, and the 201 that it leaves open only with another limit. Everything was fixed before the first run (`scripts/m51/PROTOCOL.md`).

| Way | Active facts | Exclusions | Lost, gained | Solutions | Lost, gained | Time, all | Slowest |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| step M41 | 60 | 139 | | 14,502 | | 19.7 s | 88 ms |
| **dominance** | 60 | **177** | 0, 38 | **14,564** | 4, 66 | 19.6 s | 129 ms |
| eviction | 60 | 177 | 0, 38 | 14,555 | 4, 57 | 22.0 s | 139 ms |
| both | 60 | 177 | 0, 38 | 14,559 | 4, 61 | 19.3 s | 132 ms |
| step M41 | 100 | 176 | | 14,561 | | 19.7 s | 111 ms |
| dominance | 100 | 177 | 0, 1 | 14,567 | 4, 10 | 19.2 s | 115 ms |
| both | 100 | 177 | 0, 1 | 14,567 | 4, 10 | 19.8 s | 128 ms |
| step M41 | 30 | 87 | | 14,027 | | 14.8 s | 41 ms |
| both | 30 | 150 | 6, 69 | 14,290 | 168, 431 | 26.2 s | 124 ms |

"Lost" and "gained" are against step M41's finder with the same limit.

- **Many of the 38 gained exclusions are alike**: they are the ten, 26 other neighbours of the same few requests, and 2 of the `crowded` set (`T:21`, `T:592`).
- **The rule fixed before the run picks "both" at 60**, by its time. The difference to dominance is 2%. At 100 facts, where eviction hardly ever happens, the same two ways differ by 3% the other way round, so this is noise. So I recommend the simpler one, which also finds 5 solutions more.
- **The 4 solutions that dominance loses** (`T:52`, `T:231`, `T:603`, `T:923`) are lost at 100 facts as well.
- **At 60 facts nearly no search stops for want of facts any more**: 1 request with dominance against 136 without. The other stops are now at the rounds (17) and the simplex steps (13).

## 3. The ten

All ten are excluded with 60 facts, by each of the three ways.

| Request | Step M41 at 100: lines, most facts | Dominance at 60: lines, most facts | Pushed out | Archive |
| --- | ---: | ---: | ---: | ---: |
| `G:1596@1-1` | 15, 68 | 13, 40 | 28 | 119 |
| `G:1596@3-1` | 15, 70 | 15, 42 | 28 | 119 |
| `G:1596@3-3` | 21, 87 | 17, 42 | 46 | 153 |
| `J:3658@2-1` | 29, 89 | 29, 35 | 54 | 150 |
| `J:4467@3-1` | 27, 85 | 27, 42 | 43 | 146 |
| `Q:6443` | 19, 70 | 25, 33 | 37 | 113 |
| `Q:23542` | 25, 86 | 25, 28 | 58 | 153 |
| `S:4669` | 21, 100 | 25, 49 | 51 | 183 |
| `S:5561` | 17, 93 | 11, 60 | 38 | 171 |
| `S:9715` | 21, 74 | 21, 44 | 31 | 131 |

So about half of the facts were implied by others, and that is why 60 were too few. Of the 168 neighbours, those with a solution keep it: 35 are found, one more than before, and none is lost.

## 4. Evidence and archive

- **Derivations don't grow.** Over the 139 requests that both exclude, dominance gives 1,386 lines and names 3,696 rows, and step M41's finder 1,377 and 3,678.
- **69 of the 177 derivations need a retired fact**, each by way of another fact. With eviction alone it is 22. Without the archive these would be lost, or the search would have to do without dominance.
- **The archive stays small with dominance**: 410 lines at most at 60 facts, and 110 without. With eviction at 60 it reached 876, and at 30 facts the limit of 1,000.
- **An archive of only 100 lines costs answers**: with both ways at 60 facts it gives 145 exclusions instead of 177, and eight of the ten are missing. The stop then says "archive" (135 times).
- **Many archived lines are copies.** An evicted fact is often derived again. In the small example of `evicted_ancestor` the line `4b ≤ 4a + 7` is there four times.

## 5. What is refused, and what is lost

| Case | Reply |
| --- | --- |
| **An evicted ancestor, used by way of another fact** (`P:14649`, 6 facts) | the exclusion is accepted, with the retired line in it (`evicted_ancestor`) |
| The same derivation without that line, with an empty line in its place, or with the name of a line that isn't there | refused at the line that needs it (`deleted_refused`) |
| **Eviction loses an exclusion**: `drifting` with 12 facts | found without eviction. With it the facts push each other out until the rounds are used up (`eviction_loses`) |
| Eviction loses a solution: `A:4745` with 4 facts | the same |
| 5 lines of archive, 20 simplex steps, one round, or 4 facts for `nested` | stopped, each with its own reason (`limits`) |
| More than 100 facts that come, with 12 active or 50 lines | both limits hold (`kept`) |

**The first failure:** `nested` needs 5 facts with dominance and 8 without.

## 6. What this suggests

- **P1. Use dominance with 60 facts** wherever step M41's finder is considered. It replaces proposal P3 of `REPORT-M41` (100 facts).
- **P2. Leave eviction out.** It costs coverage where facts are scarce, and has nothing to add where they aren't. This is one policy. Another could do better, and at 60 facts there is little left to gain.
- **P3. Sums of three unknowns can now be tried.** The limit of facts no longer hides what they would add. The next limits are the rounds and the simplex steps.
- **P4. If eviction is ever wanted, look for an equal line in the archive before a new one is written.** That would bound the copies.

All systems are generated. How often users' queries come to this finder isn't known.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m51/run.sh DIR` (about 16 minutes, after `lake build`). The counts of retired facts in evidence: `m51 FILE dominance 60 1000 retired`.

| What | By |
| --- | --- |
| Each derivation and each point, on the rows of the original term | the type of the reply, in every run |
| All of them again from the text, no contradiction between two ways, both limits, and that the facts add up | `summary.py`, without Lean |
| With both ways off, step M41's finder: the same reply, evidence, rounds and steps | `find_off`, and `summary.py` on all requests |
| The archive and the active facts at the end of every search | `rounds_good`, and step M23's check in every run |
| The finder itself, on small examples | Lean's kernel (`M51Tests`) |

**Timing:** one container with 4 cores (Xeon, 2.1 GHz) and nothing else running, compiled Lean. For each request the median of three runs, the second in the reverse order of ways.

**Run locally**, all with exit code 0, on Lean 4.36.0, after merging main 33310d4: `lake build --wfail` (2,317 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m51/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M51Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code.

**Open:** no theorem says when the finder succeeds, with or without retiring. That `pruned` keeps a good archive good is checked in each run and not proved: a failure would give the stop `refused`, and none occurred. Step M30's list of divisors is used as it is, so large coefficients are as costly as there (step M46).
