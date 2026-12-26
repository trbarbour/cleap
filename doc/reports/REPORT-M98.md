# Report: step M98 (negative evidence at the level of the source)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-867.md`, M98 (PR 928) · base: main a5558f9c, Lean 4.36.0 · theory: `Cleap/Bridge/M98Source.lean` · queries: `M98Client.lean` · tests: `M98Tests.lean` · measurement: `scripts/m98` · trace: `doc/trace/M98.md`

**A contradiction that is found after an elimination can be confirmed by `#logic_neg_confirm` as it is today, and each of its rows leads back to a guard of the query or to the requested value.** No new rule was needed.

- **There are requests for which this is the only way that answers.** For `boxes` the table's own search and both finders (steps M30 and M46) stop at their usual limits. After one elimination the contradiction is one line. Step M88 had found no such case in 2,293.
- **The kernel pays about 15% more for the carried derivation** than for the finder's own, where both exist. That is about 2 ms for a check of 14 ms.
- **The refusals hold**: a borrowed row, a table without the entry, a value that isn't total, and evidence about one value offered for all.
- **One fault in the command's message**: with a public number of some hundreds or more, a refusal can end in "maximum recursion depth" and not in its reason. Nothing false is proved. A one-line repair is in `scripts/m98/depth.patch`.

No rule, table, command or default is changed.

## 1. From the last rows to the command

`afterAny?` and `afterValue?` are a private search: step M53's chain, step M46's finder on its last rows, and step M88's translation. They return `Evidence`, the type that the command takes since step M48.

**All that they return passes the command's check**, if the table has the entry for the claim (`afterAny_confirmed`, `afterValue_confirmed`). The same holds for any derivation about the last rows of any chain, wherever it comes from (`carryGuards_confirmed`, `carryValue_confirmed`).

## 2. From a row to the term

| | |
| --- | --- |
| `origins` | for each row the guard behind it, or the side of the value's equation. An equation has two rows: `at most` and `at least` |
| `guard_row` | the row is made from that guard: the coefficients of the private unknowns, and the constant with this request's public numbers in it |
| `account` | the origins of the rows that a derivation names, each once |
| `guards_met` | **whatever numbers the private unknowns are, the named guards don't all hold** |
| `value_met` | the same for one value: these guards, and that what stands after the guards gives the value |
| `never_excludes` | what stands in an account excludes the value by itself, without the derivation |

So an account is more than a list of names. It is a statement about the term, in which the other guards don't occur. A guard outside it is not at fault for this contradiction. It may be in another one, and an account needn't be as small as possible.

**Another public input:** the same derivation is accepted wherever the rows that it names are the same (`same_rows`). In `boxes` the number `p` can change freely. `k` stands in a named row, and even so one derivation is right for all `k` from 1 to 2,000, because the bound is moved to the same integer.

## 3. The two requests, and the refusals

**About every value.** `boxes` asks for `a` with `p ≤ t`, `2000a + 2000b + k ≤ 2000t` and `2000t ≤ 2000a + 2000b + 1999`. It has results exactly at `k = 0`.

| At `p = 5`, `k = 1` | |
| --- | --- |
| The table's search | undecided, with 105 cases left open |
| Step M30's finder, default limits | stops: its list of 60 facts is full |
| Step M46's finder, default limits | stops at the divisor 1,002, with the list full as well |
| `t` taken out, then step M46's finder | excluded, by the row `1 ≤ 0` |
| Carried back | three lines: divide the second guard by 2,000, add the third, name the sum |
| The account | the second and the third guard |

**About one value.** `oddSame` asks for `w` with `w + 2u + 2v = 7`. For the value 2, `w` is taken out. The carried derivation has four lines, and names both sides of the guard and both sides of the value's equation.

| Offered | Reply of the command |
| --- | --- |
| The derivation about the last rows, not carried back | refused at line 0. Row 2 is another row there |
| The evidence for `k = 1`, at `k = 0` | refused at line 0 |
| The evidence for the value 2, at 3 (a result) | refused at line 0 |
| A row that no guard has | refused, with its number |
| Right evidence, table without `guardsClash` | refused: the entry is missing |
| Right evidence, the undefined value | the request can't be made, as the value isn't total. The check alone would pass (`undefined`) |
| Evidence with the value's equation, for every value | refused, and always so (`value_never_any`). Under the name `.guards` it names a row that isn't there |
| Evidence about one value that names guards only | is evidence about every value (`value_to_any`) |

## 4. Size and the kernel's effort

`scripts/m98/PROTOCOL.md` was fixed before the first run and says what was added afterwards. The first five sets are step M70's, and none was made for this step. `boxes` was made after what section 3 shows: sizes q from 2 to 10,000 in the place of 2,000, and one to three orders. A case is a request that is excluded after at least one elimination. Every request is a term, and the kernel builds the rows from it.

| Set | Cases | Lines, finder | Lines, carried | Finder's, ms | Carried, ms | Ratio | Carried is slower in |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `known`, 45 | 1 | 2 | 3 | 19 | 18 | 0.93 | 0 |
| `fresh`, 2,000 | 632 | 652 | 1,483 | 7,726 | 8,871 | 1.15 | 531 |
| `wide`, 2,000 | 270 | 278 | 659 | 3,544 | 4,154 | 1.17 | 226 |
| `m45`, 4,345 | 1,354 | 1,404 | 3,025 | 17,261 | 19,736 | 1.14 | 1,034 |
| `thousands`, 1,000 | 36 | 38 | 95 | 575 | 662 | 1.15 | 28 |
| `boxes`, 72 | 24 with both | 48 | 72 | 365 | 378 | 1.04 | 17 |

- **By the protocol's words this is "about the same"**, within 25% in each set, though the carried ones have more than twice the lines. Most of the time doesn't depend on the lines. The worst single case is 2.1 times.
- **Letting the kernel do the elimination and the translation as well** takes 2.1 to 2.7 times the carried check. So the written lines are worth keeping.
- **Letting the kernel run the finder** on the original rows takes 2.0 to 2.7 times the carried check for the first 100 cases of `fresh`, `wide` and `m45`. In `thousands` it takes 63 times, with one case 1,460 times. In `boxes` it takes about 6 seconds for q = 100 and one order, and didn't come back in minutes for a larger q in the first run.
- **Only after the elimination:** the 12 excluded requests of `boxes` with q of 1,000 or more. In the five sets that weren't made for this there is none.
- **The other way round:** the finder answers and the chain doesn't in 20 requests of these five sets, two of them exclusions. So the elimination comes second, as step M88 advised.
- `building`, a column added as a baseline, isn't one: looking at the rows costs the kernel as much as a short check. I draw nothing from it.

## 5. What this suggests

- **P1. Keep step M88's advice, with its exception known:** ask the finder about the original rows first. If it stops with a large coefficient, an elimination may answer. Its magnitude names the one divisor that matters, where the finder tries them from 2 upwards.
- **P2. A cheaper way to the same cases:** let the finder try the common divisors of rows first, before 2, 3, and so on. In `boxes` that is one division. This wasn't tried here, and it changes a finder.
- **P3. Apply `depth.patch`.** `#logic_neg_show` raises the depth limit for itself already. The command would do the same. In a trial copy the pinned refusal at `k = 2001` then has its reason, and the tests of steps M19 and M48 pass unchanged. It changes a public command, so Tim decides.
- **P4. An account would be a good last line of the command's message**: "guards 2 and 3 are at fault". This also is a change to the command.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M98Tests`; `scripts/m98/run.sh DIR` (about 15 minutes after `lake build`).

**Open:** accounts for guards that aren't linear atoms, which the rows leave out; the smallest account; whether users have requests like `boxes`.

**Timing:** one container with 4 cores and nothing else running, compiled Lean 4.36.0, the kernel in the same process. Median of three runs, the second in the other order. The runs were started in three parts, because of a limit on the length of one command.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m98/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M98Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. The search, the translation and the texts of refusals aren't. The two stops of the finders are compiled runs, not theorems.
