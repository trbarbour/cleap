# Report: step M99 (a contradiction kept while the guards change)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-867.md`, M99 (PR 928) · base: main a5558f9c, Lean 4.36.0 · theory: `Cleap/Bridge/M99Keep.lean` · tests: `M99Tests.lean` · measurement: `scripts/m99` · trace:
`doc/trace/M99.md`

**An accepted exclusion stays usable as long as each row that it names is still there, or a tighter one with the same coefficients is.** Where the rows went is an explicit map. This is proved for step M23's
derivations, and needs no new rule.

- **While guards only get stronger nothing is ever lost**: rows put in, doubled, reordered or tightened, in 21,700 steps out of 21,700. Using the last exclusion takes 17% of the time of searching and checking again.
  Comparing the map alone takes 4%.
- **Keep only the rows that the derivation names**, about 2 of 5. When a guard was deleted that was enough in 3,704 of 4,556 cases, and in 1,352 with all rows kept.
- **When guards get weaker as well**, the last exclusion still did in 32,921 of the 34,266 steps that the finder excludes (96%).
- **A failed search for an order can't be kept this way.** The type `Kept` asks for an accepted derivation, and such a search has none.

No rule, table, command or default is changed, and neither is step M94's cleaner.

## 1. What is proved

`Tighter r r'`: the same coefficients, and a constant that is no smaller. For `2 ≤ a`, the row of `3 ≤ a` is tighter.

| | |
| --- | --- |
| `replay` | the derivation with its rows renumbered by a map, and **what each line says worked out again** from the new rows |
| `replay_check` | it is accepted, if each row that the derivation names went to a tighter one |
| `Kept` | a system with an accepted derivation. The proof is part of it |
| `fits m rows gs` | the test of a map: one comparison for each kept row |
| `keeps` | **if the map fits, the new system has no solution.** This uses the old check and the comparison, and no derivation is checked again |
| `carry_check` | the same as a derivation for the new system, for who wants to show one or give it to `#logic_neg_confirm` |
| `Kept.narrow`, `narrow_fits` | the named rows only, once each. **Where the whole system fits, this one does** |
| `Edit`, `place`, `place_over` | a row put in, taken out, exchanged with another or changed, and where each row is afterwards |
| `step_fits`, `follow_fits` | a map that fits still fits after insertions, deletions and exchanges, and after a tighter change. So the test isn't needed for these |
| `places`, `places_best` | a map found by looking up the tightest row with the same coefficients. **If any map fits, this one does** |
| `Kept.reuse`, `reuse_check`, `reuse_fits` | looked up, replayed, checked. What it returns is accepted, and it finds every use that a map allows |
| `reuse_excl`, `reuse_value` | the statement about the term, for every value and for one |

**Two ways to look at a changed row.** `fits` asks that no named constant gets smaller. `reuse` doesn't: it works the lines out with the new numbers and looks at the end. If one constant gets larger and another
smaller, the sum may still be a contradiction (`input_changed`).

## 2. One change at a time

The first system is `2 ≤ a`, `b ≤ 9`, `a ≤ b`, `b ≤ 1`, and `b ≤ 9` isn't needed.

| Change | Result |
| --- | --- |
| A row put in | the map shifts the later rows (`inserted`). With the old numbers the derivation is refused (`inserted_old`) |
| Another order | the map follows (`reordered`) |
| `b ≤ 9` deleted | the small one stays, and the map of the whole one is lost (`unused_gone`). Looked up, `b ≤ 1` can stand in for it, as it is tighter (`unused_covered`) |
| `b ≤ 1` deleted | lost, and rightly: 2, 2 is a solution (`used_gone`) |
| `b ≤ 1` was there twice, and one is deleted | the map of the edit is lost, and looking up finds the other one (`double`) |
| `3 ≤ a` in the place of `2 ≤ a` | the lines are worked out again, and the end says 2 where it said 1. The old lines are refused (`tighter`) |
| `1 ≤ a` instead | lost, and rightly: 1, 1 is a solution (`looser`) |
| Public numbers changed, `p ≤ a` and `b ≤ q` | from 2, 1 to 6, 4: no map fits, and `reuse` succeeds. At 4, 4 it fails, rightly |
| Five edits in a row | the small one goes through with its map, the whole one is lost at the last (`stream`) |
| Another term | the evidence of step M88's diamond, found after eliminations, excludes the term with a guard more in front and the others backwards (`moved_excl`) |

**Contradictions and failed searches** (step M94): `t + 2s ≤ a` has no order at first, and has one when `s ≤ 0` is added. It has a solution, so nothing makes a `Kept` of it (`not_kept`, for every derivation). The other
way round, `a + 2t + 1 ≤ 0` has a contradiction although the search for an order fails there, and it stays when a row is added that gives the search an order (`never_stays`).

## 3. The measurement

`scripts/m99/PROTOCOL.md` was fixed before the first run, and says what was corrected afterwards. The numbers are those of the corrected streams. The streams start with the 5,425 requests of step M70's five sets that the finder excludes directly. **The classes of
changes are drawn equally often because I chose them so.** Real streams will differ.

**How often the last exclusion does**, in the streams with every kind of change:

| Change | Steps | Finder excludes | `whole` | `small` | Map carried | Rows looked up |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A new row | 5,425 | 5,017 | 4,839 | 4,839 | 3,776 | 3,779 |
| A row doubled | 5,425 | 4,884 | 4,884 | 4,884 | 3,783 | 3,783 |
| Another order | 5,425 | 4,959 | 4,959 | 4,959 | 3,885 | 3,885 |
| Tighter | 5,425 | 5,006 | 4,974 | 4,974 | 3,973 | 3,986 |
| Looser | 5,425 | 4,916 | 4,777 | 4,781 | 3,045 | 3,124 |
| Two public numbers | 5,425 | 4,928 | 4,781 | 4,780 | 3,010 | 3,132 |
| Deleted | 5,425 | 4,556 | 1,352 | 3,704 | 2,814 | 2,894 |

In the streams that only get stronger each number is 5,425 of 5,425.

**Compiled time**, in ms, with the searches after failures:

| | Search and check | `whole` | `small` | Map carried | Rows looked up |
| --- | ---: | ---: | ---: | ---: | ---: |
| Only stronger, 21,700 steps | 262 | 64 | 43 | 9 | 14 |
| All changes, 37,975 steps | 2,289 | 1,957 | 1,901 | 2,010 | 2,016 |
| the same without the set `thousands` | 375 | 261 | 225 | 232 | 238 |

- **The rule of the protocol, read strictly, isn't met for `small` against `whole`**: with two public numbers changed it succeeds once less often. By then the two came from different steps, as `whole` had been
  replaced after a deletion. From the same exclusion `small` can't do worse, and in all it succeeds 2,355 times more and is quicker in both kinds. So I recommend it all the same.
- **Reuse pays in both kinds.** With all changes the time that is left is nearly all in the searches after failures. 3,709 of the steps have no exclusion to find, and in `thousands` a single search is long.
- **The bare comparison loses more** once a constant got smaller, since the kept rows stay as they were. `reuse` works the lines out again and doesn't. One could keep the new rows after each success. I didn't try it.
- **Carrying the map against looking it up:** 0.4 and 0.6 µs where they succeed. With about 5 rows there is little to look up. So the choice hardly matters for systems of this size.

**The kernel**, on theorems with the rows as literals, 3,711 steps:

| | Only stronger | All changes |
| --- | ---: | ---: |
| The finder's new derivation, checked | 3.7 ms | 3.6 ms |
| The carried derivation, checked | 3.8 ms | 3.6 ms |
| The map compared | 1.5 ms | 1.4 ms |

So for the kernel a carried derivation is as good as a new one, and only the map saves something, about 60%. This is without the rows' way from the term, which costs the same for all three.

## 4. What this suggests

- **P1. If "no result" is asked again and again while guards are added**, keep the last exclusion with its named rows, and use `reuse` before a new search. For one question by itself it does nothing.
- **P2. Write down the carried derivation, not the map**, unless many theorems about the same stream are wanted. It is a proof by itself and `#logic_neg_confirm` takes it.
- **P3. Don't keep failed searches with the contradictions.** Step M94 says when a failure may be used again.

## 5. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M99Tests`; `scripts/m99/run.sh DIR` (about 3 minutes after `lake build`).

**Open:** the smallest set of rows, as another derivation may need fewer; rows with other coefficients that say more, such as `a + b ≤ 1` for `a ≤ 1`; several exclusions kept at once; how real streams look.

**Timing:** one container with 4 cores and nothing else running, compiled Lean 4.36.0, the kernel in the same process. Median of three runs, the second in the other order.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; the seven `scripts/check-*.sh`; `value_readers.py`; `import-bounds.py`;
`mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M99Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. The counts are compiled runs, not theorems.
