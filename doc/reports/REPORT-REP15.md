# Report: step REP15 (one Boolean conditional as a generated consumer)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-PARALLEL-478.md`, REP15 · Started from `b3d2053`, the fixed baseline · New modules `Cleap/Bridge/REP15Cond.lean`, `REP15Name.lean` · Tests `Cleap/Tests/REP15Cond.lean` · Trace `doc/trace/REP15.md`

## 1. Answer

**A generated `match` on a bit follows the source's `.ite` at every level, and the branch rule holds for every term of C6's language.** What a conditional asks at a decision map is what its condition asks, and then what the selected branch asks at that map. The other branch is in no premise.

**Comparing shapes, as REP2 does, isn't enough for `if`.** In `match x with | false => (x, …) | …` the lift has the literal `false` for `x` inside the branch, and the reference reads the shared value again. The two values have different shapes at every level (`again_not_alike`), so REP2's rule can't prove the comparison. It is true all the same, because `x` is decided at each map that selects the branch. The new rule compares one map at a time and uses this.

**A name check is needed beside the equation.** The kernel accepts the claim about `lazyQ` with the function that the generator wrote for *another* query, `bothQ`, since the two bodies are equal by computation. `checkConditional` reads the written text of the lift and refuses it.

**Axioms.** `Quot.sound` for the comparison at every level, `propext` also for rounds. Pinned.

## 2. The rules

| Statement | Theorem |
| --- | --- |
| What a conditional asks: its condition, then the selected branch | `Arms.obs_eq` |
| Two conditionals are in step at a map if their conditions are, and the selected branches are | `Arms.step` |
| Once the condition is decided, this premise is also necessary | `Arms.step_iff` |
| The translation with generated conditionals in it is the reference, as far as each map shows, for every term, in any environment, at any two levels | `trCond_at` |
| A program that is this translation by computation follows its term | `follows_of_cond`, `Conditional.follows` |
| Its rounds are the same at every level | `Conditional.round_level` |

**The equations.** `Arms e₀ e₁ m` has one equation for each form of a known condition. For the actual functions, such as `lazyQ.M1.L`, all six hold by computation at zero and at a successor, for any two arms.

| Condition | What the generated function does | Theorem for `lazyQ.M1.L` |
| --- | --- | --- |
| `false`, `true` | returns that arm | `lazyQ_is.arms` |
| Choice | asks for the choice, then goes on in the alternative | `choice_case` |
| Guard | checks the constraint, then goes on | `guard_case` |
| Failure, cut | fails, is cut | `fail_case`, `cut_case` |
| Unknown | **excluded.** Level zero cuts, and later levels go on with the arm | `unknown_zero`, `unknown_succ` |

No closed term of the language gives an unknown, a guard or a failure. The last two are proved for the function, and no closed query here reaches them.

**Supply.** The condition is numbered first, then the branch for `false`, then the one for `true` (`target_ite`). The numbers don't depend on which branch is asked: `bothQ` asks `[1]` after `false` and `[2]` after `true` (`both_round`).

**Laziness.** Where the condition is `false`, the arm for `true` can be replaced by anything, and the other way round (`unselected`, `unselected'`).

## 3. The queries

All comparisons and rounds below are for every level, unless it says otherwise. Counts are of answers.

| Query | Shows | Sufficient budget | Truncated |
| --- | --- | --- | --- |
| `lazyQ`: a choice in the condition and in one branch | after `true`, one decision and no second demand | 5 nodes: `true` twice, `false` once (`lazy_round`, `lazy_counts`) | 3 nodes: one answer of three, flag set (`lazy_cut`) |
| `unusedQ`: a shared choice that one branch uses | it is asked after the condition, and only there | 5 nodes, 3 answers (`unused_round`) | 2 nodes: one answer (`unused_cut`) |
| `againQ`: a shared condition read again | one decision for all its uses | 5 nodes, 3 answers (`again_round`) | |
| `aliasQ`: the same through a second name | only the matched name becomes a literal | 3 nodes, 2 answers (`alias_round`) | |
| `freshQ`: the condition computed again | six answers, and the new value `(true, false)` | 11 nodes (`fresh_round`) | |
| `exchangedQ`: exchanged arms | the bag of values is that of `lazyQ`, and the decisions differ | 5 nodes (`exchanged_round`) | 1 node: the same round as `lazyQ`; at 2 they differ (`exchanged_cut`) |

## 4. Four outcomes, kept apart

| Outcome | Example | Evidence |
| --- | --- | --- |
| Proved | nine queries, each with its own claim | `lazyQ_is` and the others |
| **Refuted** at every level | `exchangedQ`, `freshQ` and `strictQ` against the wrong terms | `exchanged_refuted`, `fresh_refuted`, `strict_refuted`: a map that the search reaches, where the two ask for different things |
| **No proof by the equation**, and true | `match coin with \| false => false \| true => true` against `coin` | the kernel refuses the equation. `same_follows` proves the claim from `ite_literals`, which holds for every closed condition |
| Not lifted as a conditional | `if … then … else …` on a `Bool` | the generator's error, pinned at `ifQ` |

`strictQ` is `bif … then … else …`. It is lifted as an ordinary function of three known bits, so it demands the branch that isn't selected too: four answers against three. **A user who writes `bif` for `match` gets another program.** This is existing behaviour of the generator, and I changed nothing.

## 5. The interface for a later command

The claim is a structure, and names the generated function in its statement:

`Conditional q.L q.M1.L e : Prop`, with `arms` (six equations, any arms, every level) and `lift` (`q.L` is the translation of `e` with this function for `.ite`, every level).

A command would:

1. find the function with `condUse`, before any proof. It wants exactly one `match` function of `q`, applied in `q.L` to the lift's own level, two written arms and the condition, and declared in the same module;
2. prove `arms` by `rfl` at zero and at a successor;
3. prove `lift` by `Eq.refl`, checked by the kernel;
4. run `checkConditional` on the finished theorem: its statement names this lift and this function as they stand;
5. report a failed equation as "no proof", and "refuted" only with a reached map (`not_follows`).

| The name check | Kernel | By name |
| --- | --- | --- |
| `lazyQ` with its own function | accepts | accepts |
| `lazyQ` with `bothQ.M1.L` | **accepts** | refuses |
| `lazyQ` with its function under another name (`renamed`) | accepts | refuses |
| Two conditionals, one function for both (`nestedQ`) | **accepts** | refuses, since one is taken |
| `lazyQ` against the exchanged term | refuses | |

The three accepted claims with a wrong name give true comparisons. What is wrong is the record of which function stands where. For several conditionals the claim would need one function for each place; the rule `trCond_at` takes a function for each result type only.

## 6. Limits

* Known conditions, closed queries, and results built from bits and pairs. No arguments, unknowns or recursion. A `match` on a pair next to the conditional isn't covered, only the owner's projections.
* Terms and labels are written by hand. That they are the written program isn't checked.
* `condUse` reads the lift that the environment holds. It trusts that the generator's names are `q.Mk.L`.

**Kinds of evidence.** The rules in section 2 and all comparisons are quantified proofs. Rounds are computed by the kernel at level zero and carried to every level by `round_level`. Only `strict_round` is finite: levels zero and one. `traces` and `events` are computed from the source evaluator. The name check is a program that runs in the tests, with no theorem about it.

**Trusted inputs.** The kernel, the terms and labels, C6's evaluator, and `Normalize.probe` as what a client may ask.

**Differences from the brief.** None in what was asked. The branch rule covers whole terms, which the brief left open. REP6's commands and the open pull requests aren't used. REP11 (PR 494, open) has a rule for `if` that compares shapes. This one doesn't import it, and covers the shared condition that it can't.

**Next.** A command by the five steps above, if wanted. It could replace the hand proofs for the conditionals in REP11.

## 7. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `b3d2053` plus this step.

| Command | Outcome |
| --- | --- |
| `LEAN_ABORT_ON_PANIC=1 lake build --wfail` | passed, 1930 jobs |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 38,307 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed after `--repin` added three files: 37,958 pairs in 799 modules, 616 pin files agree. The one about keys records that `freshQ` has no generated key proof, since `pick` has none; nothing here uses keys |
| `lake exe inventory` | passed: 860 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check`, `python3 scripts/value_readers.py` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed |

The step adds no command, so it has no registration or rollback fixture. Left to CI: the self-tests of the integration scripts and `mypy`, and the build on the current `main`.
