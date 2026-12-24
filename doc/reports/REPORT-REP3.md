# Report: step REP3 (which pair observations survive projection?)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-REP3.md` · Started from `68e2d39` · New module `Cleap/Bridge/REP3Demand.lean` · Tests `Cleap/Tests/REP3Boundary.lean`, `REP3Projection.lean` · Trace `doc/trace/REP3.md`

## 1. Answer

**Agreement on a whole pair doesn't survive projection. Agreement on how the pair's constructor is exposed does.** A proof about a pair can be used under a projection when two things hold at each decision map: both sides ask for the same decisions before the pair's constructor is there, and then the *requested* field asks the same on both sides. Nothing is needed of the other field.

**The rule covers generated code at every level.** `gSnd`, `gFst`, the owner's `p.1` and `p.2`, and a projection of a projection are proved against their source terms. Steps C6 and REP1 had `gSnd` and `gFst` at level 2 only. Closed queries have no fuel threshold.

**The whole pair and both projections together still don't suffice.** `let x := coin; (x, x)` and `(false, false) <|> (true, true)` agree on all three at every map. The consumer `match p with | (_, _) => false` finds one answer in the first and two in the second. It is the observer that REP5 should include.

| Part | What is proved | Theorem |
| --- | --- | --- |
| 1 | The whole pairs `A` and `B` ask the same at every map and level, and have the same answers, decisions, traces and events | `whole_agrees`, `whole_answers`, `whole_traces`, `whole_events` |
| 1 | Their second fields occur once and twice, with all traces given | `sndA_valid`, `sndB_valid` |
| 1 | So these two congruences are false | `no_congruence`, `no_count_congruence` |
| 2 | The rule for a consumer | `Exposes.consumer` |
| 2 | Its premise, with both fields, is exactly agreement for three consumers | `exposes_iff` |
| 2 | Generated projections follow their terms, with places and counts | `gSnd_follows`, `gFst_follows`, `gSnd_demands`, `gFst_demands`, `counts` |

**Axioms.** `propext` and `Quot.sound` at most, pinned for the main theorems.

## 2. The boundary

| Term | Whole result | Second field |
| --- | --- | --- |
| `A`: `(coin, false)` | `(false, false)`, `(true, false)` | `false` once, no event |
| `B`: `(false, false) <|> (true, false)` | the same, with the same decisions and events | `false` twice, with different alternatives |

**What is refuted.** *"If two closed terms' whole pairs are in step at every reached map and every level, then so are their second fields."* Equal traces and equal events of the whole pairs don't repair it: the counts still differ. REP1's theorems aren't touched. They fix one observer, the whole result, and claim nothing under another consumer.

**The same with generated programs.** The query `qInside` follows both terms. Its second field follows only one of them (`projected_differs`, `no_projection_rule`).

| Query | How it is written | What the generator uses | Level | Budget | Answers |
| --- | --- | --- | --- | --- | --- |
| `sndInside` | `let p := (coin, false); p.2` | the owner's open projection `Prod.L.sndO` | takes none | 10 nodes, not minimised | `false`, no decision |
| `matchInside` | `match (coin, false) with \| (_, b) => b` | its own function `matchInside.M1.L` | passed to it | 1 node | `false`, no decision |
| `sndOutside` | `p.2` of the choice of two pairs | `Prod.L.sndO` | takes none | 3 nodes | `false` twice, at alternatives 0 and 1 of `[0]` |
| `matchOutside` | `match` on the choice of two pairs | `matchOutside.M1.L` | passed to it | 3 nodes | the same |

All run at the root supply. No flag is set at these budgets. For the two `match` queries, one node fewer cuts the search (`least_budgets`).

* **Computed**, at levels 0, 1 and 2 with ten nodes: `computed`, `computed_whole`, `computed_seen`.
* **Proved for every level**: the two `match` rounds (`outside_shown`, `inside_shown`, `least_budgets`), and that `matchOutside` and `sndOutside` give the same round at every level and budget (`match_is_snd`).

## 3. The rule

`expose D p` asks for the constructor of `p` at the map `D`, and returns the two fields without looking at them. `Exposes D Q p p'` says that the two exposures are in step: the same demand, or both fail, or both are cut, or the same guard is missing, or both pairs are there and `Q` holds of their fields.

`Reads k m` says that `m` is a consumer that takes a pair apart and goes on with `k`. It has one equation for each form of a known pair. For every consumer here the five equations hold by `rfl`, at level zero and at a successor.

**`Exposes.consumer`:** if the constructors are exposed in step, and what `k` goes on with is in step for those fields, then the two consumers' results are in step. For `p.2`, `k` is the second field, so the first occurs in no premise. For an outer choice, `Exposes.choice` asks for one identity and the same alternatives, and compares an alternative only at a map that picks it.

**Premises.**

| Question | Answer |
| --- | --- |
| Is the premise with both fields too strong? | No. At each map it holds exactly when `p.1`, `p.2` and the constructor consumer all agree (`exposes_iff`) |
| A weaker version that fails | Agreement on the whole pair (`no_congruence`), and even with both projections added (`diagonal_agrees`, `diagonal_seen`) |
| Is it necessary for a single projection? | No. `(false, false <|> false).2` asks what `matchOutside` asks, and the constructors aren't exposed in step (`one_projection`). A client that has only the projection's agreement needs no rule |
| Where the stronger relation holds | Each pair in section 4, and `Exposes.whole`: it gives agreement on the whole pair back |

**One relation for all consumers.** The brief allows an abstraction only when two consumers need it. `gSnd`, `gFst`, `p.1`, `p.2` and the constructor consumer use the same rule.

**Fuel.** A pair that is known, meaning that no unknown stands where the constructor is asked for, needs no level (`gSnd_level`, `matchOutside_level`). For an unknown pair the threshold is one. At level zero the generated `match` is cut and `p.2` isn't (`unknown_zero`). From level one on they agree (`unknown_succ`), and the threshold can't be lowered (`threshold`). No term of C6's language gives an unknown, so this is no assumption of the closed theorems.

**Rounds.** Two programs in step have the same flags and number of nodes at every budget, and answers that match in order (`search_sameRun`). This is why the budgets above hold at every level.

## 4. Generated clients and controls

| Client or control | Result at every level | Theorem |
| --- | --- | --- |
| `gSnd` | decides place 2 only; `true` once, `false` once | `gSnd_demands`, `counts` |
| `gFst`, with named code | decides the choice of the first call, at `[0, 0]` | `gFst_demands` |
| `p.1.2` | the same rule, applied to its own result | `nested_follows` |
| Unread choice | has no event | `gSnd_demands`, `inside_demands` |
| Unread failure, unread cut (target terms) | the other field is there; the whole pair fails, or is cut | `unread`, `unread_whole`, `unread_fail`, `unread_cut` |
| A pair that fails, is cut or is guarded | the projection does the same | `spine` |
| One field read twice, and computed twice | only the second has `(false, true)` | `twice_mixed` |
| Diagonal choice, `(p.1, p.2)` against two separate evaluations | only the second has `(false, true)` | `correlated` |

The places are written by hand in the tests, not read off a program.

**`if`.** `gIf` follows its term at every level (`gIf_follows`), and the branch that isn't selected has no event, though it contains a choice. What transfers is `Follow`, `andThen` and the rule for a choice. `Exposes` isn't needed, since a bit has no fields. New is the continuation, which selects a branch. The proof here is for a condition that is one choice; a general rule for `if` isn't stated.

## 5. For the next steps

**REP2** could use `Reads k m` and `Exposes.consumer` when it adds `match`. For each `match` function the command would prove `Reads`, by `rfl` at zero and at a successor, and would build `Exposes` along the scrutinee. No change to the generator is needed.

**REP5** should include `match p with | (_, _) => false` among its observers, beside the whole result and the projections. With it the three give exactly the exposure of the constructor and both fields (`exposes_iff`), at one map. Whether they suffice for every context of a grammar is REP5's question.

**Not proved here.**

* `Exposes` for the translation of every term. The REP2 thread has a relation on the shape of terms (`Alike`) with such a theorem. I had its draft files on this subject when I started, and proved the results here by another route: its relation compares the shape of values, while `Exposes` compares what is asked at one map. The two should be reconciled after both reports, as `doc/STREAMS.md` says.
* The rule for types with several constructors, for unknown pairs in the reference, and for a general `if`.
* Anything about recursion. The consumers take one step.

## 6. Failed approaches

* **Whole pairs with both projections as the premise.** This was my first candidate for the weakest premise. The diagonal pair refutes it.
* **Computation of a round by `rfl`**, as in REP1. The rounds are taken to level zero by `search_level`, and the kernel computes them there.
* **Rewriting under `L .bit`**, which hides the reference's bits. The proofs use `Follow`'s equations at the plain types.

## 7. Trusted inputs

The source terms and the hand-written places; the source evaluator and `Normalize.probe`; that `Pair.L`'s projections are what the reference should do; the kernel. The generator isn't trusted, since the theorems speak of its output.

## 8. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `68e2d39` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1828 jobs, no warning |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 36,550 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed: 36,091 pairs in 748 modules, 589 pin files agree. This step adds four pin files for the generated declarations of its two test modules |
| `lake exe inventory` | passed: 809 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed (11, 10 and 7 files) |

Left to CI: the self-tests of the integration scripts and `mypy`. This step doesn't change those scripts.
