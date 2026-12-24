# Report: step REP11 (which of REP5's four tests can a generated client observe?)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-476.md`, REP11 · Started from `c524fd6` · New modules `Cleap/Bridge/REP11See.lean`, `REP11Rounds.lean`, `REP11Four.lean` · Tests `Cleap/Tests/REP11Queries.lean`, `REP11Witnesses.lean` · Trace `doc/trace/REP11.md`

## 1. Answer

**All four, if the places of the written choices are supplied.** Each test can be written as a query. If a query is proved to follow its test, what a client sees of it at any list of alternatives is exactly the outcome of the source: value, events with places, unused alternatives, and the place at which it waits (`Follows.see_run`).

**The four queries of one pair and the four of another are seen the same if and only if every source client agrees on the two pairs** (`queries_iff_clients`). The finished answers of four complete rounds are enough to decide it (`rounds_iff_clients`).

Three limits:

* **The generated program has no places.** The translation doesn't read labels (`target_unlabel`), so one program follows two terms that disagree in all four tests (`exchange`). A map from identities to places has to come from elsewhere.
* **The theorem is about source clients.** A generated client can do more: `match p with | (_, _) => false` tells two pairs apart that pass all four tests (`constructor_tells`).
* **A cut round decides nothing** (`cut_round`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The four queries

For `(false, false) <|> (true, true)`. The same four are there for `let x := false <|> true; (x, x)`, and for eight more terms.

| Test | Query | Term | Proof, at every level |
| --- | --- | --- | --- |
| Whole pair | `outW` | `outside` | `outW.follows` |
| First projection, by `match` | `outF` | `.fst outside` | `outF.follows` |
| Second projection, by `match` | `outS` | `.snd outside` | `outS.follows` |
| Second bit first | `outR`: `let p := …; (p.2, p.1)` | `.letS outside backward` | `outR.follows` |

Each query is a program of its own with a request of its own to REP6's command. `Queries` has four proofs as fields, so nothing is inferred from the whole pair.

**The reverse test shares its scrutinee** (`outR_shares`). By computation, at every level and supply, its two fields are projections of one value, with the same identities. That value is the one `outW` returns.

**It can also be one `match`**, `match … with | (a, b) => (b, a)` (`outX`). REP6's command doesn't take this arm. The result has another shape than the reference, since the choice stays outside. `follows_swap` proves such a query for any scrutinee that is alike to its term.

**Negative control.** `outTwice` runs the pair twice, once for each field. It follows its own term, `twiceT`. It is refuted against the reverse test at every level (`twice_refused`). A client sees the difference in the values: `(false, true)` has a run, with two events at one place (`twice_mixes`).

## 3. The conditional transfer

For one query (`sees_iff_agree`): `t` and `t'` are seen the same `↔` `Agree e e'`. The premises are `Follows … t e n`, `Follows … t' e' n'`, `Origins P e` and `Origins P' e'`. The levels may differ.

| | From generated to source | From source to generated |
| --- | --- | --- |
| One query | agreement of that test | the same |
| All four, with their four proofs for each side | agreement under every source client, shared or run at each use | the same |
| The whole pair alone | agreement of the whole pair only. `ordered` and `crossed` fail the reverse test | |
| Seen by identities, without places | nothing about places (`exchange`) | not implied: two sources agree and the identities differ (`identities_more`) |

**What survives.** `see` answers the program's own requests with a list, and reports what is left of the list and the place of a request that finds none. Both are in the equation of `Follows.see_run`. A round doesn't list requests, but its finished answers determine them (`shows_iff_sees`).

**No congruence.** Only the four proofs are used, and the step from the four tests to all clients is REP5's theorem about sources. For a generated context that isn't one of the four, a proof that it follows a source client is needed first.

## 4. REP5's witnesses, generated

Each program has four queries with four proofs. "Same" and "differs" are theorems at every two levels.

| Programs | Whole | First | Second | Reverse | Theorem |
| --- | --- | --- | --- | --- | --- |
| `let x := zz; (x, x)` and `(false, zz)` | same | **differs** | same | same | `projections_tell` |
| `let x := zz; (x, x)` and `(zz, false)` | same | same | **differs** | same | `projections_tell` |
| `(x; false, x then y)` and `(x; false, y then x)` | **differs** | same | same | same | `whole_tells` |
| `(x then y, x; false)` and `(y then x, x; false)` | same | same | same | **differs** | `reverse_tells` |
| The diagonal pairs | same | same | same | same | `diagonal_same`. The constructor test differs |
| `(coin, coin)` with exchanged labels: one program | differs | differs | differs | differs | `exchange`: by places only |

So none of the four generated queries can be left out.

**Two coins at one place.** REP5's terms give one label to two written choices. In a written program the choices are at two places, and then the whole pair tells the two orders apart, and so does the first projection (`apart_places`). One place for two coins arises when **one** written choice runs twice, as named code (`toss`). The generated coins have the identities `[0, 0]` and `[0, 1]`. Nothing in the program says that they are one place, so the map `coinSites` is fixed by hand. With it, the four queries see what REP5 says. Without it, the identities already differ in the whole pair (`identities_tell`), which is more than a source client gets.

**No map serves every program**: the first choice of `(coin 1, coin 2)` and that of its relabelled copy have one identity and two places (`no_common_origins`). `Origins P e` can be checked by the finitely many numbers that `e` gives (`origins_of`).

These coins are used in an `if`, which no command takes. The sixteen proofs are by hand, from the equations of each generated function at zero and at a successor (`Alike.branch`).

## 5. Complete and cut rounds

| Statement | Premises | Status |
| --- | --- | --- |
| Two complete rounds with the same answers, as values with decisions, mean the programs are seen the same, and conversely | each round visited its whole tree; both programs plain at the maps that their own searches reach; the maps of one lead to answers | `complete_iff_sees` |
| Programs seen the same have the same round **at every budget, cut or not**: answers in one order, flags, number of nodes | both programs plain at the maps that their own searches reach | `sees_equal_budget`, `agree_equal_budget` |
| Two cut rounds that are the same mean anything | | false: two nodes show the same answer, flags and cost for two sources that disagree, and three nodes tell them apart (`cut_round`) |
| A budget that completes one test completes the others | | false: for `(coin, coin)` three nodes complete the first projection and cut the whole pair (`budgets_apart`) |

"Plain" is: a value that can be read, or a request for one of two alternatives. Each program gets it from its own `Follows` (`Follows.plain`). `diagonal_rounds` uses the transfer from eight computed rounds, with no run of a source.

## 6. What is proved, and what is beyond the bridge

| | Source theorem | Generated proof | Beyond |
| --- | --- | --- | --- |
| The four tests decide all clients | `bits_iff` (REP5) | `queries_iff_clients`, for pairs that have the four proofs | clients that aren't terms of C6 |
| Waiting places, unused alternatives | `outcome` | `Follows.see_run` | |
| Constructor test | no term (`seen_not_definable`) | two queries that differ (`constructor_tells`) | a basis with it, which is REP9's question |
| Places | labels of the term | none, supplied as `P` | that the labels are those of the written program (REP7, REP8) |
| Reverse test by one `match` | `backward` | `follows_swap`, by hand | a command for it |
| `if` | in C6 | `Alike.branch`, by hand | a command for it |
| Arguments, unknowns, recursion, failure, constraints | | | all |

**General theorems**: everything in the three bridge modules. **Finite controls**: agreement of the concrete sources, from the runs up to a length at which all end (`agree_of_bound`), and rounds computed by the kernel at level zero. `round_level` carries the latter to every level.

**Trusted inputs.** The kernel; the terms and the maps of places, written by hand; C6's evaluator as the meaning of a source; `see` as what a client may see.

**Difference from the brief.** REP6's command proves the requests without `if`. For the witnesses with two coins the source comparisons are proofs by hand, as said above. No target failed.

**Next.** A command that takes the arm `(b, a)`, and an `if`, would remove the hand proofs. The general theorems for both are here.

## 7. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `c524fd6` plus this step.

| Command | Outcome |
| --- | --- |
| `LEAN_ABORT_ON_PANIC=1 lake build --wfail` | passed, 1924 jobs |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 38,374 declarations, no violations |
| `lake exe coverage` | passed after `--repin` added four files: 39,640 pairs in 796 modules, 617 pin files agree |
| `lake exe inventory` | passed: 857 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check`, `python3 scripts/value_readers.py` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed |

The step adds no command, so it has no registration or rollback fixture. The bridge modules are imported in `Cleap/Bridge/E9Tests.lean`, which checks that every such module is seen. Left to CI: the self-tests of the integration scripts and `mypy`.
