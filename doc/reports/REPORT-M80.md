# Report: step M80 (a fact retires because of several others, and its proof stays)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-754.md`, M80 (PR 811) · base: main ebae4568, Lean 4.36.0 · certificates and proofs: `Cleap/Bridge/M80Support.lean` · finder: `Cleap/Bridge/M80Search.lean` · tests: `M80Tests.lean` · measurement: `scripts/m80` · trace: `doc/trace/M80.md`

**A search fact can now retire because several others imply it together, and nothing is lost: every fact that was ever active can be proved again from the original rows, also after its own line was dropped. But with room for 60 facts it isn't worth using.** It finds no exclusion more than step M51's dominance and takes 1.6 times as long, although a third fewer facts are active at the end.

- **It helps only where the room is tight.** With 15 facts it finds 28 exclusions more, with 30 facts 5 or 6, and loses none. Step M51's finder with 60 facts finds the same 807, and faster.
- **Fewer active facts don't mean a smaller archive.** The archive grows by 7%. Only after a compaction does it have 35% fewer lines.
- **A circular reason can't be written down.** A reason from outside may name any fact. It is refused if, after all retired facts are replaced, it needs the fact itself.

**Recommendation:** keep dominance with 60 facts, as step M51 proposed. No rule, table, command or default is changed by this step.

## 1. The discipline

Two things can get lost when a fact retires. Each has its own evidence.

| Question | Evidence | Kept in |
| --- | --- | --- |
| Why does the fact hold? | its line, and the lines before it | the archive, as in step M51 |
| Why isn't it needed any more? | a certificate: a positive multiple of it is covered by a sum of other facts, with natural multipliers | the trail |

**The rule: a certificate names only facts that are active after its fact has retired.** So each certificate leads to facts that retire later or not at all, and following them comes to an end. The type `Trail` has no other way to record a retirement.

| Design choice | Instead of | Why |
| --- | --- | --- |
| The order is that of retirement | numbers of lines | a fact often retires because of a newer one, so earlier lines are no guide |
| A reason from outside may name retired facts. They are replaced first | refusing every retired name | a reason that was right when it was found stays usable, and only real circles are refused |
| A name is a line number **and its row** | the number alone | after a compaction a number can belong to another fact |
| Exact certificates only | step M54's rounding as well | with rounding, two certificates can't be put into one another |
| Multipliers of the same fact are added up | writing each path out | a shared fact would be repeated for each way that leads to it |

**What is proved**, for all systems:

| Theorem | Says |
| --- | --- |
| `Trail.expand` | each fact that was ever active has a certificate over the active facts. The recursion follows the trail, so it ends |
| `Trail.same`, `retire_same` | the active facts have the same solutions as all the facts there ever were |
| `Store.saved` (in the type) | every such fact has its line in an archive that step M23's check accepts. So none can retire before it is saved |
| `rebuild_ok` | **two lines, a sum and a division, prove a retired fact from its certificate alone**, with the same coefficients and at least as strong a constant |
| `Compacted.same`, `Compacted.proof` | a compaction keeps the solutions, and each earlier fact can still be proved, also without its line |
| `proved_sound` | what such a derivation proves holds at every solution of the original rows |
| `ofDrop` | step M54's exact certificates are certificates here |
| `Logged` (in the type), `Run.after_all` | **each fact that comes in a round is on the trail, also one that goes again in the same round**, and one fact that is there at the end implies it. So those retirements are recorded without a search |
| `round_same` | listing the facts changes nothing: the round is step M51's |
| `plain_same` | the baseline for times is step M51's finder |
| `loop_pairs` | without the new retirements the rounds are step M51's: the same reply, work and state |
| `find_keeps`, `seek_excl`, `seekValue_excl`, `seek_result` | step M30's answers stay, and the replies hold for the original term |

## 2. Controls

| Case | Reply | In `M80Tests` |
| --- | --- | --- |
| `x ≤ z` because of `x ≤ y` and `y ≤ z` | retires. Neither alone implies it | `two_reasons` |
| **Circles** of two and of three facts | the last step is refused as circular. Without all three facts 4 would be a solution of `x ≤ 3` | `two_circle`, `three_circle`, `circle_loses` |
| A fact that turns up in its own reason but isn't needed there | retires | `no_circle` |
| **A premise whose line isn't saved yet** | refused. The same reason is accepted once the line is there | `unsaved_premise` |
| **Old names after a compaction** | refused: the number is gone, or its line says another row | `stale_names` |
| A fact that came and went within one round | on the trail. The number of facts is the one that step M51 counts | `all_named` |
| A line that was never a fact | refused, since no record says what stands for it | `never_fact` |
| A wrong multiplier, the multiplier 0, a fact that isn't active | refused, each with its own reason | `refusals` |
| Rounding: `x ≤ 0` from `2x ≤ 1` | step M54 accepts it with rounding, and here it is refused | `rounded_out` |
| **A diamond with shared facts, three layers** | written out, the reason has 64 parts. The certificate has 2 | `shared`, `diamond_again` |
| A retired fact without its line | proved again on the original rows | `proved_again`, `ended_again` |

**The first obstruction** is rounding. A certificate with rounding says only that the row can't be 1 or more. Its multiple in another certificate then has no bound that can be added up.

## 3. What the finder gains and loses

After each round of step M51 the new finder asks the simplex method, fact by fact, whether the other active facts imply it. `joint` asks for all facts, and `later` only for those that were there before the round. The 162,261 requests are step M51's sixteen files and 1,000 held out. `scripts/m80/PROTOCOL.md` was fixed before the run.

The first table is over the 17,597 requests of step M51's files that step M30 leaves open with some limit. Lost and gained are against dominance with the same limit.

| Facts | Way | Exclusions | Lost, gained | Solutions | Lost, gained | Time, all | Slowest |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 15 | dominance | 755 | | 16,084 | | 10.1 s | 26 ms |
| | `joint` | 783 | 0, 28 | 16,316 | 8, 240 | 13.7 s | 27 ms |
| | `later` | 783 | 0, 28 | 16,299 | 6, 221 | 13.3 s | 27 ms |
| 30 | dominance | 801 | | 16,626 | | 10.9 s | 33 ms |
| | `joint` | 806 | 0, 5 | 16,648 | 3, 25 | 16.3 s | 43 ms |
| | `later` | 807 | 0, 6 | 16,642 | 2, 18 | 14.2 s | 50 ms |
| 60 | **dominance** | **807** | | 16,664 | | **12.1 s** | 74 ms |
| | `joint` | 807 | 0, 0 | 16,662 | 3, 1 | 19.0 s | 136 ms |
| | `later` | 807 | 0, 0 | 16,663 | 2, 1 | 15.7 s | 104 ms |

- **By the rule fixed before the run, neither policy is recommended for 60 facts.** For 15 and 30 both qualify. But more room is the cheaper way to the same answers: dominance with 60 facts is faster than either policy with 30.
- **Why so little is gained at 60:** a fact that the others imply, in fractions, doesn't change what the simplex method can find. It matters only for the room and for the divisions in the next round.
- **Why solutions are lost:** those divisions. `P:28647` with 6 facts is a small example. `joint` loses it and `later`, which waits one round, has it (`point_lost`).
- **A full round stays a full round.** The facts are looked at after the round, so new ones that found no room are gone by then. Of the 418 requests that `joint` still leaves for want of 15 facts, 415 end with free places.
- **The trail itself costs little.** At 60 facts step M51's finder with only the trail added takes 12.4 s, 2% more. The rest is the search for certificates.
- **Step M51's finder can be made faster.** As it is, it takes 16.3 s, because its compiled code runs step M30's search again before its own rounds. `plain` runs it once, with the same replies (`plain_same`), and is the baseline here.

**Held out** (381 of 1,000 requests reach the rounds):

| Facts | Solutions: dominance, `joint`, `later` | Exclusions, all three | Time |
| ---: | --- | ---: | --- |
| 15 | 223, 256, 254 | 7 | 1.4 s, 1.6 s, 1.8 s |
| 30 | 330, 335, 333 | 8 | 1.8 s, 2.3 s, 2.3 s |
| 60 | 346, 346, 346 | 8 | 2.3 s, 3.6 s, 2.9 s |

The picture is the same.

## 4. Sizes, with all evidence counted

With 60 facts, over the 14,666 requests that step M30 leaves open there:

| | Dominance | `joint` | `later` |
| --- | ---: | ---: | ---: |
| Active facts at the end | 239,265 | 163,142 | 220,132 |
| Lines of the archive | 368,236 | 395,795 | 377,227 |
| Lines after a compaction | 285,084 | 185,887 | 274,468 |
| Simplex steps in the rounds | 1,127,970 | 1,099,265 | 1,111,069 |
| Simplex steps for certificates | 0 | 924,368 | 459,384 |
| Exclusions of all three: lines of the derivations | 1,863 | 1,881 | 1,873 |
| One check of such a derivation, on average | 6.5 µs | 6.5 µs | 6.6 µs |

The last two rows are over the 146 exclusions that the rounds find in all three ways.

- **Counting active facts alone would mislead.** `joint` has 32% fewer of them, and yet the archive, the derivations and the time of the check don't shrink.
- **The gain in the archive needs a compaction**, and the finder does none. Its archive never came near the limit of 1,000 lines at 60 facts: the most is 705.

**The certificates** of `joint`, 143,499 retired facts:

- 22% of them came and went within one round. With dominance alone it is 55% of 52,915.
- 67% need several facts, at most 14. 10% need none, since `0 ≤ y` is enough. The multipliers have 18 digits at most.
- **Shared facts matter now and then.** Written out, the reasons would have 37% more parts in all, and 538 instead of at most 14 in the worst case.
- **The own line is the shorter proof.** Proofs by certificate have 3.2 times as many lines: 921,485 against 285,014. So a certificate is the way out for a fact whose line is gone, and no replacement for the line.

## 5. What this suggests

- **P1. Keep step M51's dominance with 60 facts.**
- **P2. If the room for facts must be small, use `later`**, for example where a client limits the memory. With 30 facts the rule picks it. With 15 the two are alike: 3% apart in time, and `joint` has 17 solutions more. A next version should then ask when a new fact finds no room, and not after the round.
- **P3. If the archive has to be small, compact it.** That works with dominance too (23% fewer lines), and the refusal of old names makes it safe.
- **P4. Use the trail where a client wants to know why a fact went.** The search doesn't need it for its answers.
- **P5. If step M51's finder is adopted, take `plain`.** It is the same function and needs a quarter less time on these requests.

All systems are generated. How often users' queries come to this finder isn't known.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M80Tests` and `scripts/m80/run.sh DIR` (about 20 minutes, after `lake build`).

| What | By |
| --- | --- |
| Each derivation and each point, on the rows of the original term | the type of the reply, in every run |
| All of them again from the text, no contradiction between two ways, the limits, and that `pairs` is step M51's finder | `summary.py`, without Lean |
| Each of the certificates of the retired facts, added up from the text | the type `Cert`, and `summary.py` |
| For each retired fact, its proof by its own line and by its certificate from the compacted archive | step M23's check, in `m80 evidence` |
| The refusals, the diamond and the small runs of the finder | Lean's kernel (`M80Tests`) |

**The measurement was run three times, and this is the third.** The review of PR 848 found two faults. The first version worked out each round twice, and the baseline had repeated work too. The second version's
trail left out facts that came and went within one round, so it had too few retired facts. All replies, active facts and archives were the same in the three runs.

**Timing:** one container with 4 cores, compiled Lean, no other work of this step beside it. For each request the median of three runs, the second in the reverse order of ways.

**Run locally**, all with exit code 0, on Lean 4.36.0 and main ebae4568 with this step: `lake build --wfail` (2,469 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a` to `d`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m80/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M80Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code. **Not trusted:** the simplex method that finds the certificates.

**Open:**

- Nothing proves that a compaction succeeds. It checks its result and gives no archive if that fails. The same goes for step M30's `pruned`. Neither failed in any run.
- Nothing says that the simplex method finds every certificate there is, or when the finder succeeds.
- The order in which facts are looked at, the oldest first, was fixed at the beginning, and no other was tried.
