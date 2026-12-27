# Report: step M151 (names read off a derivation that survives an edit)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1147.md`, M151 (PR 1201) · base: main 087b1f369ed54d39dcb70968ec6951830119a4de, Lean 4.36.0 · theory: `Cleap/Bridge/M151Names.lean` · tests: `Cleap/Tests/M151Tests.lean` · measurement: `scripts/m151` · trace: `doc/trace/M151.md`

**Yes: whoever has a derivation should have its rows as names.** Then nothing is lost that step M142's `both` lost to names, and it costs nothing that can be measured.

- **All 16 lost moments of step M142 come back**, and the 6 others like them (2 at 10%, 4 with at most 20 rows). In 14 of the 16 there is no derivation, only the knowledge that there is no solution.
- **Proved:** the names read off a derivation have no solution by themselves, and the rows of the moment say as much as they do (`names`, `serves_tighter`). To ask for a derivation never changes what is known, whether there is one or
  not (`asks_nothing`).
- **The gain is small:** 38 of 67,945 contradictions if someone always asks, 11 at 10%, none if nobody asks.
- **Simpler and a little faster:** with a derivation at the first moment, its rows can be the names from the start (`shared`). This way knows exactly as much, makes 2% fewer objects if someone always asks, and is the only one that meets step M142's
  rules R4 and R5 in both runs.
- **For guards that only get stronger, work the names out at once.** Keeping the outcome instead was 1 to 4% faster in one kind of stream, 4 to 8% slower in the other, and keeps up to 7.4 KB instead of 0.6. This speaks against the
  baseline that the review of PR 1201 keeps for now.
- **Three rules of the protocol failed**: R2 as in step M142, N1 as I had worded it, and N4, which is the result of the point above.

No rule, table, command or default is changed. No command keeps anything through edits today.

## 1. What is new

Step M142 keeps names and a derivation. A weaker row can take the names and leave the derivation, which is worked out again. The next edit may take the derivation, although names would have stayed.

| Theorem | |
| --- | --- |
| `serves_tighter` | a row with the same coefficients and a constant that isn't smaller serves in step M125's comparison, also after the division by the common divisor |
| `names` | **the rows about which the derivation was checked last, with their places, are names.** That is their type: no solution, and served by the rows of the moment |
| `names_stay` | where another row leaves the derivation as it is, these names stay too |
| `both_stays` | names and derivation stay as long as one of them does, and **after that there are names again** |
| `asks_nothing` | with or without a question the same moments are known to have no solution after an edit |
| `turn_forced` | as long as nobody asks for a derivation, late and at once know the same, with the same names |
| `State.sound`, `State.finds`, `State.excl_term` | as in step M142 |

| Design choice | Instead of | Why |
| --- | --- | --- |
| **The state has no case for a derivation without names** | step M142's `how` inside `both` | the lost moments are such states. Now they can't be written down |
| The names are the rows of the last check, not those of the moment | the rows of the moment | they say less, so more edits leave them (`old_rows`) |
| "No solution" and the derivation are two parts of the reply | one reply | a true answer stays when nothing can be replayed (`lost`) |

## 2. The cases of the brief

All of this is run by the kernel.

| Case | What happens | Test |
| --- | --- | --- |
| **a lost moment, with two rows** | `a + b ≥ 5` gets weaker, then becomes `6a + 3b ≥ 24`. Step M142 has nothing left. Here the names stay, and the derivation comes back with the row | `lost` |
| **a new search on the names fails** | step M53 finds nothing there, on all rows and on the named ones | `search_fails` |
| and the answer is true | proved from the state | `still_none`, `client` |
| too weak; a named row goes | nothing is kept | `too_weak`, `gone` |
| nobody asked before | nothing to read from | `nobody_asked` |
| only stronger rows | the outcome stays until someone asks or a row gets weaker | `outcome_kept`, `outcome_weaker` |

## 3. The measurement

Step M142's streams, unchanged, and new ones: the set `drawn` with larger coefficients, and the kind `rise`, 16 edits that each make a row stronger. 3,483 requests, seven ways, compiled code, median of five. A derivation is replayed by its reader within
the time.

**Time, `fresh` = 1**, for `turns`, `seeds` and `edit` together:

| Someone asks | `names` | `how` | `both` | `regain` | **`shared`** | `late` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| never, yes or no only | 0.64 | 0.72 | 0.63 | 0.63 | **0.63** | 0.64 |
| at 10% of the moments | 0.65 | 0.68 | 0.64 | 0.64 | **0.64** | 0.65 |
| always | 0.71 | 0.48 | 0.49 | 0.49 | **0.48** | 0.49 |

`regain` takes 0.99 to 1.01 of the time of `both` in every set. `shared` takes 0.96 to 0.99 of `regain` if someone always asks. About one hundredth of that is the order of the ways within a run: it is also there at 0%, where both
do exactly the same.

**What is known** in the same three kinds, 191,565 moments:

| | `names` | `how` | `both` | `regain`, `shared` |
| --- | ---: | ---: | ---: | ---: |
| 10%: known to have no solution | 67,802 | 67,718 | 67,858 | **67,869** |
| always: known to have no solution | 67,802 | 67,718 | 67,900 | **67,938** |
| always: known, and replayed | 67,381 | 67,465 | 67,583 | **67,595** |
| always: known, without a derivation | 421 | 253 | 317 | 343 |

- **More moments without a derivation is no loss.** The 26 more are part of the 38 that `both` doesn't know at all.
- **What `how` knows and `regain` doesn't:** 394 moments in all kinds. In 383 of them nobody had asked, so there was no derivation. In the other 11 both had a derivation, but not the same one: in 7 `how` had lost its own earlier and found another by a new run, while `regain` still had names. In 4 `regain` had made its own only when someone asked.
- `shared` and `regain` know the same at every moment, though their first names needn't be the same.

**Growth of the evidence**, 19,122 derivations if someone always asks, 16,915 of them through an edit:

| Bits more in the largest number | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| derivations | 19,018 | 95 | 8 | 1 |

The largest number, in a row, a factor or a divisor, has 37 bits, and had them when it was made. The numbers in names have at most 7. The number of lines never changes.

**Rows that only get stronger: late against at once** (`late` against `regain`, smallest and largest of the eight sets):

| | 0% | 10% | always |
| --- | --- | --- | --- |
| `grow`, a row more and a stronger one in turn | 0.96 to 0.99 | 1.01 to 1.07 | 0.99 |
| `rise`, 16 stronger rows | **1.04 to 1.08** | 1.01 to 1.06 | 0.99 to 1.00 |

The late way saves working the names out once. But it doesn't know which rows matter, so it compares every row that is changed, and the other compares only named ones. After 8 edits of which 4 change a row this is less than what was saved, after 16 it is more.

**Memory** for a contradiction: 0.35 to 0.56 KB if nobody has asked, and 1.1 to 1.7 KB if someone has. `late` keeps 3.2 to 7.4 KB until someone asks.

**The tail.** The 95th percentile of `regain` and of `shared` against `fresh` is at most 1.05 in the first run. The largest loss in one stream is 0.10 ms for `regain` and 0.15 ms for `shared`, the largest gain 3.9 ms.

## 4. The rules fixed before

24 ratios for each rule, 16 for N4.

| Rule | First run | Second run |
| --- | --- | --- |
| R1, `names` at most 0.90 of `fresh` at 0% | met, 0.84 | met, 0.84 |
| R2, `names` at most 0.95 of `how` at 0% | **not met** in 2, 0.960 | not met in 3, 0.962 |
| R3, `how` at most 0.90 of `names` at 100% | met, 0.77 | met, 0.78 |
| R4 at 0% and 10%, for `both`, `regain`, `shared` | met, 1.01 | met, 1.01 |
| R4 at 100%, at most 1.05 of `how` | `both` 1.055 and `regain` 1.054, **not met** in 1. **`shared` met, 1.01** | 1.058 and 1.058, not met in the same one. `shared` met, 1.02 |
| R5, the 95th percentile at most 1.10 | met by `both`, `regain`, `shared`, `late`. **Not met** by `names` (1.12) and `how` (1.16) | the same, 1.12 and 1.17 |
| R6, at most 10 KB | met | met |
| R7, no more requests without a derivation than `names` | met | met |
| **N1**, `regain` never knows less than `names` or `how` | **not met.** Never less than `names`; less than `how` in 394 moments | the same |
| N2, `regain` at most 1.02 of `both` | met, 1.01 | met, 1.01 |
| N3, `shared` at most 1.00 of `regain` at 100%, and knows no less | met, 0.99 | met, 0.99 |
| **N4**, `late` at most 0.95 of `regain` at 0%, 1.02 else | **not met**: at 0% in 16 of 16, at 10% in 11 | not met in as many |
| N5, at most 64 bits | met, 37 | met |
| R0, the same counts and objects, ratios within 0.03 | | met |

**By the letter `regain` isn't recommended**, because of N1 and of R4.

- **N1 was worded too strongly.** Where nobody has asked there is no derivation to read from, and I should have seen that before. What the step was about, that nothing is lost against `names`, holds at every moment.
- **R4** is missed by what is worked out twice: the names of step M109 beside a derivation that has them. `shared` leaves that out, and meets R4 in both runs. I recommend `shared`, which N3 was to decide.

## 5. What this suggests

- **P1. If something keeps "no solution" through edits, take `shared`** in place of step M142's `both`: names at once, a derivation from the first question on, and names from the derivation wherever there is one.
- **P2. Work the names out at once, also for guards that only get stronger.** Only where edits mostly add rows and nobody asks does waiting save anything, 1 to 4%.
- **P3, not proposed:** to keep a derivation from the start only because of the 383 moments. It costs 4 to 25% of the time for yes or no.

## 6. Checks, and what is open

**Commands:** `lake build Cleap.Tests.M151Tests`; `scripts/m151/run.sh DIR` (8 minutes after `lake build`); `scripts/m151/evidence.py scripts/m151/recorded` reads the recorded run again. That folder has the time and the objects of every stream, what happened at every
moment, and in `summary.txt` the rules of the second run. `PROTOCOL.md` was committed before the first run. Afterwards only the types in `cases.py` were put right; it writes the same streams.

**After the review** three measures were put right. A derivation found on the names at once after an edit counted as the old one, so the growth had looked larger (up to 5 bits). Factors and divisors now count among its numbers; the largest is still 37 bits. N3 now compares `shared` with `regain` moment by moment; they never differ. For this the recorded trace was made again. Apart from these sizes it is the same as before, and no rule changed its result. The times are from the second run.

- The requests and edits are generated. Five of the streams were known to have lost moments when the protocol was written, and it says so.
- That `shared` and `regain` know the same is counted, not proved. Their first names can differ.
- **First unmet obligation:** nothing says when a derivation can be found again for names that are still there. In 343 moments there is a true "no solution" that nobody can replay.
