# Report: step M160 (a derivation for every "no solution" that is kept through edits)

28 December 2026 · brief: `doc/TASK-LEAN-AFTER-1201.md`, M160 (PR 1258) · base: main c0e7d49f9158c8249a417565d5e62a1fa2ca18a7, Lean 4.36.0 · theory: `Cleap/Bridge/M160Fewer.lean`, `Cleap/Bridge/M160Replay.lean` · tests: `Cleap/Tests/M160Tests.lean` · measurement: `scripts/m160` · trace: `doc/trace/M160.md`

**Every "no solution" that is kept can be replayed, after any supported edit.** This is proved, for both ways that the brief asks about: keep a derivation from the first question on, or keep only the named old rows and find it again.

- **None of the 343 moments of step M151 is left without a derivation**, if "no solution" is known. In 210 a new search stops beside a condition on remainders and has no derivation of its own either. In 101 a new search shows nothing. In 32
  it has one that step M151 doesn't look for, because it searches among the named rows only.
- **Keep it rather than find it again.** If someone always asks, finding it again takes 1.47 times as long as step M151's `shared`, keeping it 1.02 times. At 10% it is 1.02 and 1.01.
- **The names are enough, in principle.** The search on the named rows alone shows the contradiction again, with the same limit and order (`named_show`). So nothing else has to be stored for a later derivation.
- **By the letter of the protocol neither way is recommended.** `kept` is up to 5% slower than `shared` in single sets, and doesn't know 121 contradictions that `shared` knows. The other way round there are 784.
- **Guards that only get stronger, never asked:** to wait with the names saves at most 4.4%, and costs 4 to 9% where rows are changed. The names should be worked out at once here too.

No rule, table, command or default is changed. No command keeps anything through edits today.

## 1. Where the derivations were missing

Step M151 has two reasons for "no solution" without a derivation. Both were gaps in our theory, not in the evidence.

| Reason | Why there was none | What closes it |
| --- | --- | --- |
| the search ends **beside a condition on remainders** | step M142's `ofOutcome` turned only a last row that can't hold into a derivation | the last link has one too: step M88 writes it down (`beside`, `evidence`) |
| **the names outlive the search**: the rows of the moment say as much as the old ones, but in other numbers, and the search with this order finds nothing | the derivation was looked for on the rows of the moment | look for it on the old rows, and derive these from the rows of the moment (`bring`, `graft`) |

`a + b ≥ 4` becomes `6a + 3b ≥ 24`, beside `a + b ≤ 0`. The search takes out only `b`, and `a ≥ 8` with `a ≤ 0` shows it nothing. Now four lines are written: the row divided by 3, twice that with `2b ≥ 0` added, half of that, which is the old row, and the old sum (`back`).

| Theorem | |
| --- | --- |
| `evidence` | **every contradiction that step M53 shows has a derivation** that step M23's check accepts |
| `bring_ok` | a row that serves in step M125's comparison derives the old one, or a tighter one, in at most three lines |
| `graft_check` | a derivation about the old rows goes on after these lines |
| `named_show` | **the search on the named rows alone, in their order, shows a contradiction again**, with the same limit. Its rows are the old ones up to positive factors, since fewer rows have smaller common multiples |
| **`always`** | **after every edit, whoever asks gets a derivation exactly if "no solution" is known** |
| `stays` | the derivation stays wherever its names would |
| `asks_nothing`, `State.sound`, `State.finds`, `State.excl_term` | as in step M151 |

| Design choice | Instead of | Why |
| --- | --- | --- |
| **Two states, names or a derivation**, and both can be replayed | step M151's names, derivation, or both, and a reply without one | the 343 moments are now impossible by type |
| A derivation is about old rows, and is written for the rows of the moment on demand | working it out again at each edit | an edit that only makes a row say more costs one comparison |
| The names hold the proof that the search finds the contradiction | running the search to see | `named_show` gives it without a run |
| Rows have a checked width | a run-time error in the check | step M23's check refuses other rows, so `always` would be false for them |

**Supported edits** are step M125's: put a row in a place, add one, take one away. Rows about another number of unknowns are refused before (`EditWide`). What doesn't stay is dropped, and there is a new run: there is no state that is known to be out of date.

## 2. The cases of the brief

All of this is run by the kernel.

| Case | Test |
| --- | --- |
| a moment that step M151 loses, in both ways | `back` |
| a new search fails there, and the search on the old rows doesn't | `old_rows` |
| nobody asked before; the names are enough | `first_question` |
| beside a condition on remainders | `beside_one` |
| three rows, two of them in other numbers and with more unknowns, and one that isn't named goes | `recast` |
| a weaker row: the derivation holds although the names go | `mixed_rows` |
| a row that can't hold by itself | `alone` |
| **adverse:** the old derivation for the new rows | `old_refused` |
| **adverse:** too weak; a named row goes | `lost` |
| **adverse:** a row about fewer unknowns | `narrow` |
| **an importing client:** the original term has no value, from the replayed derivation alone | `client` |

## 3. The measurement

Step M151's streams unchanged, and new ones: the set `coarse` without a coefficient 1, the kind `adds` (16 more rows), and the kind `recast` (rows written with other numbers). 3,983 requests, nine ways, compiled code, median of five, replay by the
reader within the time. The program had been tried on 320 streams before the protocol was written, which says so.

### Time

`fresh` = 1, for `turns`, `seeds` and `edit` together, second run:

| Someone asks | `names` | `how` | `both` | `regain` | `shared` | `late` | **`kept`** | **`rebuilt`** |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| never, yes or no only | 0.65 | 0.73 | 0.64 | 0.64 | 0.64 | 0.65 | 0.64 | 0.64 |
| at 10% of the moments | 0.66 | 0.68 | 0.65 | 0.65 | 0.65 | 0.65 | 0.65 | 0.66 |
| always | 0.72 | 0.49 | 0.50 | 0.50 | 0.49 | 0.50 | **0.50** | **0.71** |

- **`kept` against `shared`:** 1.01 if nobody asks, 1.01 at 10%, 1.02 always. The largest in one set are 1.014, 1.027 and 1.050. If nobody asks both do nearly the same, so part of the first one is the place in the run.
- **In `recast` `kept` takes 1.02 to 1.09 of `shared`** if someone always asks. The derivations that `shared` doesn't have are part of that.
- **`rebuilt` against `shared`:** 1.00, 1.02 and 1.47. A search for each question costs more than anything that it saves.

### Answer, support and replay

The same three kinds, 219,065 moments:

| | `names` | `how` | `shared` | **`kept`** | **`rebuilt`** |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10%: known to have no solution | 75,682 | 75,599 | 75,756 | **75,776** | 75,682 |
| 10%: asked, without a derivation | 53 | 27 | 47 | **0** | **0** |
| always: known to have no solution | 75,682 | 75,599 | 75,856 | **75,885** | 75,682 |
| always: known, and replayed | 75,192 | 75,342 | 75,483 | **75,885** | **75,682** |
| always: without a derivation | 490 | 257 | 373 | **0** | **0** |

- The 373 are step M151's 343 and 30 in the new set. **For 342 of the 343 `kept` has a derivation, and `rebuilt` for 340.** In the others they no longer know that there is no solution.
- **In `recast` 2,423 of 29,514 have none with `shared`**, 8%. That is how often it happens if rows are rewritten a lot.
- **Support:** 2.2 rows on average, at most 6, for all ways.
- **Lines of a derivation**, always asked, `edit`: 2.22 for `shared`, 2.31 for `kept`, 2.71 for `rebuilt`. The most are 14, in `recast`. The lines that derive the old rows are written for each request and never kept, so they don't pile up.
- **Largest number:** 37 or 38 bits in step M151's kinds and the new set for all ways that keep something, 89 in `recast`, where the rows are multiplied. A new search needs up to 149 bits there.

### What one way knows and another doesn't

- `kept` knows 784 contradictions that `shared` doesn't, over all kinds and rates, and `shared` 121 that `kept` doesn't. The 121 are 39 places where the two part: 35 of them in `recast`, 3 in `edit` and 1 in `seeds`.
- The two have evidence about other rows, or about other versions of the same rows. A weaker row can take one and leave the other. Neither is always better, and a derivation from the start (`how`) knows still others. I had expected `kept` never to know less.
- `kept` knows less than the names alone in 19 moments, all in `recast`, and `regain` in 4. In step M151's streams this doesn't happen.

### Memory

KB for a contradiction, smallest to largest of the nine sets, second run:

| | start, nobody asked | start, asked | after 8 edits, not asked | after 8, asked | after 16, not asked | after 16, asked |
| --- | --- | --- | --- | --- | --- | --- |
| `shared` | 0.35 to 0.61 | 1.14 to 1.67 | 0.33 to 0.99 | 1.30 to 1.74 | 0.29 to 0.96 | 1.26 to 2.10 |
| `late` | 2.5 to 7.4 | 1.14 to 1.59 | 1.3 to 4.1 | 1.26 to 1.75 | 0.9 to 4.5 | 1.26 to 1.68 |
| **`kept`** | 0.30 to 0.56 | 0.87 to 1.34 | 0.32 to 0.99 | 0.87 to 1.63 | 0.29 to 0.96 | 0.91 to 1.44 |
| **`rebuilt`** | 0.30 to 0.56 | 0.30 to 0.56 | 0.32 to 0.99 | 0.31 to 0.82 | 0.29 to 0.96 | 0.30 to 0.72 |

`kept` has one kind of evidence instead of two, and so less than `shared` once someone has asked. Nothing grows with the edits.

### Stronger guards that nobody asks about

`late` against `shared`, smallest and largest of the nine sets, second run:

| | 0% | 10% | always |
| --- | --- | --- | --- |
| `adds`, 16 more rows | 0.96 to 0.99 | 1.00 to 1.08 | 1.01 to 1.02 |
| `grow`, a row more and a stronger one in turn | 0.98 to 1.00 | 1.02 to 1.08 | 1.01 to 1.04 |
| `rise`, 16 stronger rows | **1.04 to 1.09** | 1.02 to 1.08 | 1.01 to 1.03 |

Also where rows are only added and nobody ever asks, which is the best case for waiting, it saves 1 to 4%, and it keeps up to 7.4 KB instead of 0.6. **The exception isn't worth a way of its own.**

### Tails and losses

| Against `fresh`, all kinds and rates | largest loss in a stream | largest gain |
| --- | ---: | ---: |
| `shared` | 0.12 ms | 2.7 ms |
| `kept` | 0.24 ms | 2.7 ms |
| `rebuilt` | 0.57 ms | 2.6 ms |

The largest loss of `kept` against `shared` in one stream is 0.55 ms, and the largest gain 0.29 ms. No loss is near 100 ms.

## 4. The rules fixed before

27 ratios for each rule on time. Both runs have the same counts and objects.

| Rule | First run | Second run |
| --- | --- | --- |
| R1, `names` at most 0.90 of `fresh` at 0% | met, 0.84 | met, 0.83 |
| R2, `names` at most 0.95 of `how` at 0% | **not met** in 4, 0.961 | not met in 4, 0.963 |
| R3, `how` at most 0.90 of `names` at 100% | met, 0.77 | met, 0.78 |
| R4 at 0%, for each way | met, 1.005 | met, 1.005 |
| R4 at 10% | met by `both`, `regain`, `shared`. **`kept` not met** in 1, 1.0204. **`rebuilt` not met** in 5, 1.048 | `kept` met, 1.019. `rebuilt` not met in 5, 1.051 |
| R4 at 100%, at most 1.05 of `how` | `shared` met, 1.012. **Not met:** `both` in 1 (1.056), `regain` in 1 (1.055), `kept` in 3 (1.058), `rebuilt` in 27 (1.61) | `shared` met, 1.011. `both` in 1 (1.057), `regain` in 1 (1.054), `kept` in 2 (1.059), `rebuilt` in 27 (1.61) |
| R5, the 95th percentile at most 1.10 | met by `both`, `regain`, `shared`, `late` and `kept` (1.06). **Not met** by `names` (1.12), `how` (1.18), `rebuilt` (1.13) | the same, `kept` 1.06, `names` 1.13, `rebuilt` 1.14 |
| R6, at most 10 KB | met, 7.4 for `late`, 1.7 for the others | met |
| R7, no more requests without a derivation than `names` | met | met |
| **N1**, never less than `names` or `how` | **not met** by `regain` (4 and 1,328 moments), `kept` (19 and 1,227), `rebuilt` (0 and 2,457) | the same |
| N2, at most 1.02 of `both` | `regain` met, 1.012. **`kept` not met** in 1 at 10%, 1.023. **`rebuilt` not met** at 10% and 100% | `regain` met. `kept` not met in 1 at 100%, 1.021. `rebuilt` the same |
| N3, `shared` at most 1.00 of `regain` at 100%, and knows no less | met, 0.99 | met, 0.98 |
| K1, always a derivation, for `kept` and `rebuilt` | met | met |
| **K2**, `kept` never knows less than `shared` | **not met**, 121 moments | the same |
| **K3**, at most 1.02 of `shared` | `kept` met at 0%, **not met** at 10% (5 sets, 1.027) and 100% (12, 1.046). `rebuilt` met at 0%, not at 10% (11, 1.043) and 100% (27, 1.60) | `kept` 5 sets, 1.023, and 12, 1.050. `rebuilt` 12 and 27 |
| **K4**, `kept` against `rebuilt` | at 100% met, 0.81. **At 10% not met** in 1, 1.023 | met, 0.81. Not met in 2, 1.023 |
| K5, memory at most 1.10 of `shared` | **not met** in 1 of 36 for each: `kept` 1.12, `rebuilt` 1.10 | met, 1.01 |
| **K6**, at most 64 bits | **not met**, 89 in `recast`, by every way | the same |
| **K7**, `late` at most 0.95 of `shared` at 0% | **not met** in 27 of 27 | the same |
| R0, the same counts and objects, ratios within 0.03 | | met, 0.018 |

- **R4 and N1 for `regain` fail as in step M151.** The wording is the old one.
- **K2** was a wrong expectation of mine, see above. **K6** was a wrong limit for `recast`: rows with factors make large numbers for a new search too.
- **K5** in the first run is one set, `fresh` after 16 edits without questions, with 0.33 against 0.37 KB. Both ways do the same there.

## 5. What this suggests

- **P1. Keep a derivation from the first question on, and don't search again.** This answers the brief. Finding it again needs up to 1 KB less for a contradiction, and half as much time again if someone always asks.
- **P2. If something must be able to show every "no solution", take `kept`**, and pay 1.5% on the whole and up to 5% in a set, 9% where rows are rewritten a lot. **If a rare "known, but nothing to show" is allowed, stay with `shared`**: that is what the
  rules say. I would take `kept`: it has no such reply at all, one kind of evidence instead of two, and less to store. No command needs the choice now.
- **P3. Work the names out at once, without an exception.** This closes the question that the review of step M151 left open.
- **P4. `evidence` and `beside` are useful by themselves.** Whoever runs step M53 once can now always show a derivation. Without edits that was missing in 223 of 72,965 contradictions.

## 6. Checks, and what is open

**Commands:** `lake build Cleap.Tests.M160Tests`; `scripts/m160/run.sh DIR` (16 minutes after `lake build`); `scripts/m160/evidence.py scripts/m160/recorded` reads the recorded run again. That folder has the time and the objects of every stream, what
happened at every moment, and in `summary.txt` the rules of the second run. `PROTOCOL.md` was committed before the first run. Afterwards one thing was changed in `evidence.py`: the moments of `shared` where a new run finds something are counted in two
parts, 210 and 32. They had been one number, 242, under the title of the first.

**After the review** the kind `recast` was made and measured again, twice. In 734 of its 47,796 edits a row that should say more could no longer hold, and was made weaker instead. Now such a row gets the factor alone, and `cases.py` asserts
that the new row says at least as much. All other streams are the same, byte for byte, and their records are those of the two runs. The numbers here are the new ones. No rule changed its result.

- The requests and edits are generated.
- **First unmet obligation:** no way is proved to know the most. Which edits take one kind of evidence and leave the other is only counted.
- No bound on the number of lines is proved as one theorem. Each named row needs at most three.
- The order of the nine ways within a run is fixed, and can be worth about one hundredth.
