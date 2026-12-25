# Report: step REP20 (can four valid observations be mixed across sources?)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-526.md`, REP20 · Started from `996a0f864` · New modules `Cleap/Bridge/REP20Index.lean`, `REP20Table.lean` · Tests `Cleap/Tests/REP20Mix.lean` · Trace `doc/trace/REP20.md`

## 1. Answer

**Only when the replaced query asks exactly what the old one asked, and then the mixture is harmless.** `Queries e n` holds four generated queries and a proof for each that it follows its test of the one term `e`. A query of another term `e'` fits if and only if the two terms' tests are seen the same **by identities** (`Follows.iff_ids`, `Queries.exchange_iff`).

* **A mixture that fits can't mislead.** Every bundle for `e` is seen the same as every other (`Queries.any_same`), so REP11's theorem `queries_iff_clients` stays true of it, as a statement about `e`.
* **A mixture that doesn't fit has no proof, and without the proof it misleads.** Four observations, each valid for *some* source, can all match and the conclusion be false (`mixture_lies`, `ordered_crossed`).
* **The index names a term. It isn't evidence of the source that was written.** All four queries of `let x := coin; (x, x)` are a bundle for `(false, false) <|> (true, true)` (`allFour`), and a client that asks for the constructor alone tells these two pairs apart (`index_isnt_source`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Three things that must be kept apart

| | What fixes it | What it doesn't say |
| --- | --- | --- |
| **Observation, by identities** | the proof `Follows` in the bundle, exactly (`Follows.iff_sees`) | labels; the source beyond this one test |
| **Agreement of sources, by places** | a table of places that is right for each source | which identities were used |
| **Origin of the declaration** | nothing in the bundle | that a generator wrote it, for this term or any other; what it does at another supply or level |

**From identities to places.** If one table is right for both sources, a query that follows both shows that they agree (`Follows.both_agree`). This is the premise that an accepted mixture needs before it says anything of the *other* source. Without it, one query follows two terms that disagree (REP11's `exchange`).

**And back.** If that table also gives each identity a place of its own, fitting the index and agreeing in the test are the same thing (`sameIds_iff_agree`). With two identities at one place the index is stricter: the whole pair of `crossed` shows everything that `ordered` shows, and is refused (`refused_though_same`).

## 3. One projection of another pair

`both` is `let x := zz; (x, x)` and `second` is `(false, zz)`, with `zz := false <|> false`. Every value of either is `false`. They differ only in whether the first projection asks.

| | Whole pair | First | Second | Second bit first |
| --- | --- | --- | --- | --- |
| Queries of `second`, as queries of `both` | accepted | refused (`second_first_refused`) | accepted | accepted |
| First projection of `both`, as a query of `second` | | **refused** (`first_refused`) | | |

**So one substitution moves the bundle to the other source.** Take `second`'s four and put `both`'s first projection in: the result is a bundle for `both` (`moved`), and not one for `second`, at any two levels. Compared with `both`'s own queries, all four are the same. Reading that as a claim about `second`, from which three of the four came, is wrong (`mixture_lies`).

**At a wait and at an end** (`first_shows`): with no alternative, `both`'s first projection waits at the place 1, and `second`'s returns `false`. With one, `both` uses it and `second` leaves it. The value is `false` in each.

**Other sharing, same values and places** (`sharing_refused`). The second projections of `(coin, coin)` and of `let x := coin; (x, x)`, with one label, agree as sources. The generated query is refused, since the second coin has another identity. The whole pairs disagree.

## 4. A mixture that no source has

The whole pair of `ordered` and the reverse test of `crossed` (REP11's two coins at one place) **have no common term at all**, whatever its labels and levels (`no_term`). The reason is general: all terms that one query follows have the same value for each way to decide the choices (`Follows.value_eq`). So two sources whose queries share an index must have the same value there (`common_values`, `Queries.projection_values`). After `false` for the first coin and `true` for the second, `ordered` has `true` in its first field and `crossed` has `false`.

Yet the first three queries of `ordered` and the reverse test of `crossed`, each valid alone and read with right tables, are seen exactly as `crossed`'s four, and the two sources differ (`ordered_crossed`).

`common_values` is a necessary condition. Whether some condition of this kind is also sufficient for a common term isn't studied.

## 5. Places

**Which tables are right for a query** (`Follows.table_iff`): exactly those that have the source's place for every identity that the query asks for. REP11's `Origins` asks this of every place of the source, so it is right for all four queries at once.

**A wait and an end tell the same** (`Follows.table_ends_iff`). A table that is wrong at some wait is wrong at some finished run, and conversely.

| Table for `(coin 1, coin 2)` | First projection | Second projection | Whole pair |
| --- | --- | --- | --- |
| right | right at every list | right | right |
| `half`: the second coin at place 1 too | **right at every list** (`half_first`) | wrong at the first wait, and at the end (`half_second`) | right at the first wait, wrong at the second and at the end (`half_whole`) |

So a table checked with one query, or at the first wait only, isn't checked for the bundle. With `half` a false claim goes through: `(coin 1, coin 2)` is seen as `(coin 1, coin 1)` (`half_lies`). `Origins half p5` is false, so no transfer theorem takes it (`half_wrong`).

**A consistent relabelling is free.** The queries are the same (`Follows.relabel_iff`), the table changes with the source (`Origins.relabel`), and what two sources agree on is unchanged if no two labels become one (`relabel_agree`). If labels merge, agreement survives and disagreement may not (`relabel_agree_of`, `merged_labels`).

**An inconsistent one isn't.** With one side relabelled and one table for both, the four queries are the same programs and the sources disagree (`one_table_lies`). The premise that fails is `Origins` for the relabelled side.

## 6. The declaration

Four proofs at one level and the root supply say nothing of who wrote the program.

* `pinned outF.L` ignores its supply. It is accepted at every level (`handMade`), and two runs of it share a choice that two runs of the generated query don't (`pinned_shares`).
* `onlyAt n outF.L` is right at the level `n` and fails at the next (`one_level`).

REP11's theorems need neither, since they speak of the root supply and of one level for each bundle. A claim about a query used inside another program does need more. That is what the name and text readers of steps REP7, REP8 and REP15 check.

## 7. What follows for later work

* **Keep `Queries e n` as it is.** The shared term is the premise that makes four observations one. No repair is needed.
* **A fifth query for the constructor** needs a proof for the same term. It can't be had from the four, by `index_isnt_source`. The baseline of this step doesn't contain step REP17, which studies that test and has landed since, so nothing is joined here.
* **A client that accepts tables from outside** should ask for `Origins`, or check the identities that all four queries ask for.

**General theorems**: everything in the two bridge modules. **Finite controls**: agreement of the named sources, from their runs up to a length at which all end. **Trusted inputs**: the kernel, the hand-written terms and tables, C6's evaluator as the meaning of a source, and `see` as what a client may see. **Not covered**: unknowns, arguments, recursion, failure and constraints, as in REP11.

## 8. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `996a0f864` plus this step. The tests are compiled by `lake build`, with the project's options.

| Command | Outcome |
| --- | --- |
| `LEAN_ABORT_ON_PANIC=1 lake build --wfail` | passed, 2038 jobs |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 40,540 declarations, no violations |
| `lake exe coverage` | passed: 41,276 pairs in 853 modules, 639 pin files agree. This step adds no generated declaration and no pin |
| `lake exe inventory` | passed: 914 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check`, `python3 scripts/value_readers.py` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed |

The step adds no command, so it has no registration or rollback fixture. Left to CI: the self-tests of the integration scripts and `mypy`.

On 25 December the step was merged with `main` at `9fdf143`. Only lists that both sides extend had to be joined. On the combined sources both builds (2120 jobs), `lake test`, `coverage`, `inventory`, the seven text checks and the two Python checks passed again. The self-tests `a`, `b` and `c` were left to CI.
