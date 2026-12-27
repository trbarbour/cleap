# Report: step M130 (a bounded search that starts with one more fact)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1017.md`, M130 · base: main 6e98e1c3dd945540de99df884d82dddcf21c889b, Lean 4.36.0 · theory: `Cleap/Bridge/M130Seed.lean` · tests: `Cleap/Tests/M130Tests.lean` · measurement: `scripts/m130` · trace: `doc/trace/M130.md`

**One more true fact at the start can cost step M51's search the answer, but only where slots are short.** With the 60 active facts that step M51 advises, none of 10,468 seeded searches lost an answer.

- **The smallest case has one guard and one unknown**: `3a ≥ 1`, room for one more fact, and the seed `2a ≥ 1`. The seed is true, new and stronger than the guard. But the search needs the place for `a ≥ 1`.
- **Mostly it is the place, not the fact.** Without eviction 178 of 183 losses come back with one slot more, and a slot less without a seed loses them as well.
- **Eviction makes seeds nearly harmless**, since a seed can be evicted: 13 losses against 119 gains, with few slots.
- **There are losses by another eviction alone**, where neither the slot nor the seed does harm by itself. The smallest have two unknowns (`turn_lost`, `beside_lost`).
- **A seeded search never says the opposite.** Every answer comes with evidence that the check accepts.

No rule, table, command or default is changed.

## 1. What is proved

A row `(cs, k)` says `cs · x + k ≤ 0`. The search has the guards as its active facts, and adds sums and rounded divisions of them up to a limit.

| | |
| --- | --- |
| `Seed`, `Seed.make` | one more fact with its evidence: lines that step M23's check accepts. A row that doesn't follow, and a guard, can't be a seed |
| `seeded_good`, `seeded_replays`, `seeded_grows` | the evidence is in order at the start and at the end of the search, and the seed's lines stay, also when the seed is evicted |
| `seeded_iff` | the active facts have the same solutions with and without the seed |
| `compare`, `compare_iff` | two replies are the same, have other evidence, or an answer is lost or gained. **"No solution" against a solution needs no case**: the proofs in the replies contradict each other |
| `slots_seeded` | a seed costs one slot, whatever it says. With a limit one higher it costs none |
| `one_round`, `seed_in_last_slot` | **without a free slot the search is one round**, if nothing is retired: no fact comes, no line, and what the first simplex problem doesn't settle stays open |

| Design choice | Instead of | Why |
| --- | --- | --- |
| The seed is an active fact, last in the list, beside all guards | step M51's `add`, which can retire a guard for it | the guards are the same in both searches, and only the seed differs |
| Four runs, with and without seed and slot | the two that the brief names | only so a lost slot can be told from another eviction |

## 2. The smallest examples

`search130` went through all systems up to a weight, which is the sum of their numbers without signs, with every seed of one step: 274,161 systems and 26,517,024 pairs of a seed and a limit. "Smallest" means the fewest unknowns, then guards, then weight, among those. The kernel runs each example (`M130Tests`).

| Example | Retiring | Guards | Seed | Limit | Fresh | Seeded | A slot less, no seed | Seed and a slot more |
| --- | --- | --- | --- | ---: | --- | --- | --- | --- |
| `slot_lost` | none | `3a ≥ 1` | `2a ≥ 1` | 2 | `a = 1` | **stops** | stops | `a = 1` |
| `no_solution_lost` | none | `2a = 1` | `0 ≤ 0` | 3 | no solution | **stops** | stops | no solution |
| `chase_lost` | both | `b ≤ 2a`, `2b ≥ 1` | `b ≥ 1` | 3 | `1, 1` | **stops** | stops | `1, 1` |
| `turn_lost` | both | `3b ≤ 1`, `3a ≥ b + 1` | `4b ≤ 3a` | 3 | `1, 0` | **stops** | `1, 0` | `1, 0` |
| `beside_lost` | both | `2b ≥ 1`, `2a = 1` | `b ≥ 1` | 4 | no solution | **stops** | no solution | no solution |
| `gained` | both | `2a ≥ 1`, `4a ≤ 2` | `a ≥ 1` | 3 | stops | **no solution** | stops | no solution |

- **A seed that says nothing costs as much as any other.** `0 ≤ 0` isn't seen as superfluous, because no guard implies it by step M51's comparison.
- **In `beside_lost` the seed is about an unknown that has nothing to do with the contradiction.** It is the seed in the last slot that does it: a fact is evicted, and the next round finds nothing new.
- **With both ways to retire no answer was lost with one unknown**, up to four guards and these weights.
- **`evidence` is the case that is no loss**: another derivation of 7 lines instead of 4, which uses the seed.
- With 60 facts, all six have the same answer with and without the seed (`roomy`).
- **A wrong seed** is refused with its line (`no_seed`). Put in past the check, it would cost the answer and not give a wrong one (`wrong_seed`).

## 3. Larger requests

3,368 requests of earlier steps and a held-out set (`later`), 8 rounds and 2,000 simplex steps in all runs. Seeds are one guard divided (`cut`), a sum of two (`sum`), a fact that the fresh search had at its end (`own`), and a fact weaker than a guard (`idle`). "Few" is the guards and 4 more.

| Retiring, limit | Fresh answers | One slot less: lost | `cut`: lost, gained | `sum` | `own` | `idle` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| both, few | 2,993 | 47 | 1, 11 | 3, 19 | 1, 21 | 2, 7 |
| both, 15 | 3,139 | 30 | 0, 4 | 4, 13 | 1, 41 | 1, 3 |
| **both, 60** | 3,357 | 0 | **0, 0** | **0, 2** | **0, 1** | **0, 0** |
| dominance, few | 3,199 | 64 | 33, 17 | 58, 3 | 4, 8 | 54, 2 |
| dominance, 15 | 3,309 | 14 | 6, 2 | 12, 1 | 2, 5 | 14, 0 |
| dominance, 60 | 3,358 | 0 | 0, 0 | 0, 2 | 0, 1 | 0, 0 |

Not every request has a seed of each kind: 2,821 for `cut`, 3,314, 965 and 3,368.

**What the losses are put down to:**

| Retiring | Lost | The slot | Slot or seed, each alone | The seed | Both together |
| --- | ---: | ---: | ---: | ---: | ---: |
| both | 13 | 8 | 4 | 0 | 1 |
| dominance | 183 | 178 | 3 | 2 | 0 |

- **Changed evidence is common and no loss**: with 60 facts, 195 of 954 answers with `own` had other evidence, and none was lost.
- **The rules fixed before:** "worth it" is met by `own` alone, with few slots and with 15. "Harmless" is met by all with 60 facts, and by 4 of 8 otherwise. The four failures are one answer each of about 150 in `crowded`. A second try by the fresh search is not advised: it would bring back less than 1%.
- **`own` isn't a free gain.** The fresh search has spent its limits before the seed is known, so this is a second search. I checked afterwards what the fresh one finds with twice the rounds and steps: 15 of the 21 gained answers, and 34 of the 41. So most of the gain is the larger budget.
- **Replay:** the check accepted the archive after every run, and `seeds.py` worked out each of 2,760 derivations and 1,787 solutions again without Lean. No two runs had opposite answers.

## 4. What this says for carrying facts over

- **Keep step M51's 60 facts, and a carried fact does no harm** in these requests.
- **With few slots, let a carried fact be evicted.** Without eviction it takes its slot for good.
- **Compare a carried fact against `0 ≤ 0` as well**, before it gets a slot. This is a proposal and not measured.

## 5. Limits, and the first unmet obligation

- These are generated requests. "Smallest" is by search and not by proof, up to the weights in `recorded.txt`, with seeds of one step.
- One seed at a time, and always last in the list. A place further in front can change the simplex method's choices.
- **First unmet obligation:** a condition on the fresh search under which a seed can't lose its answer. `one_round` says when a search has no chance. That 60 facts are enough here is a measurement.

**Commands:** `lake build Cleap.Tests.M130Tests`; `scripts/m130/run.sh DIR` (4 minutes after `lake build`). There are no times, and each run gives the same. `PROTOCOL.md` was committed before the first run, and the search for small examples came before it. Afterwards I added the runs with twice the rounds and steps, and the causes in `search130`.
