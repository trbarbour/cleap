# Report: step G10 (the shared choice, generated)

21 December 2026 · brief: `doc/TASK-G10.md` · design: `doc/DESIGN.md` D34, D41 (not edited) · plan: Fable's plan for G10 (21 December; no escalation) · trace: `doc/trace/G10.md` (TRACE G10)

**Status: complete, with two deviations (§2).** G10.1 to G10.4 are done. The shared choice `let z := a <|> b` is a telescope entry. Its readable graph `∃ z, (z = a ∨ z = b) ∧ …` is generated. The mixed pairs are excluded by a generated theorem and by request, with a reason. A mutant generator that gives a second read its own root is caught. The guard-order rule is a CI check (CG1). Axioms: generated theorems at most `propext`, `Quot.sound`; `c3_no_mixed_tele` only `propext` (pinned). No `sorry`.

## 0. What the telescope needed to change

- **One new entry, one root.** `Tele.choice r p ea eb fa fb ha hb` (`Cleap/Bridge/GraphTele.lean`) and the matching realisation entry `Real.choice` (`Cleap/Bridge/PairEnvKit.lean`). Each extends the context by one number and the roots by `p`. The two alternatives `ea eb` are deterministic terms over the earlier context, with laws `DetT ea fa` and `DetT eb fb` (G9.2's law, unchanged). Later entries and the result read only the bound variable (Y2).
- **The value is picked by the decision at the root, once.** `pick σ p u v` (`Cleap/Bridge/ChoicePick.lean`) is `u` under decision 0 at `p`, `v` under 1, and `⊥` otherwise. The environment of the telescope stores `pick σ p (fa ρ) (fb ρ)` once. Every read of `z` is that one value under that one `σ`. That is Y1 and Y5 in the proof: the completeness proof sets `p` once, to `decOf w (fa ρ)` (`asg`), and both reads see the same decision. A proof that set a valuation per read would need two roots, and the realisation has one.
- **Typing.** A decision root is typed `some .branch` in the query's context, not `none` as the plan assumed (spike finding). So `Typed` of a choice entry says `S p = some .branch`, with the new lemma `rootsTyped_upd_branch`. The generated `keyCons`, `legal`, `bbranching`, `typed` and `good` facts needed no change.
- **`Over` gained three cases** (left, right, and bottom, where bottom keeps `over_env`). The statements of C4 (`realises_tele`, `graphSound_of_readers_tele`, `graphCovers_of_readers_tele`) are unchanged. Every lemma of the telescope (`derives_wrap_iff`, `over_env`, `asg`, `asg_typed`, `le_env`) got a choice case.
- **The field rule.** A result field that reads `z` is read through `Reads S f t` (`Cleap/Bridge/ChoiceBind.lean`). It says the field's instances are exactly the numbers below `f σ`. `Reads.choice2` is the rule for the shared choice term, and `Reads.succ` the rule for a deterministic binding after it (T3). `FS.reads` and `FC.reads` give the field facts the joint readers already consume.
- **The readable reader.** `sread_choice_nat` (`Cleap/Bridge/GraphRead.lean`) peels a choice binder into `∃ z, (z = A ∨ z = B) ∧ …`. `emitGraphIffNested` (`Cleap/Bridge/GraphGen.lean`) uses it whenever a leading binder is a choice, also with one binder.

## 1. Decisions, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| Y1, T3 | Done. A deterministic binding after the choice (`let w := succ z`) adds no root. `t3`'s telescope has the roots `[[1]]`, checked by `rfl` on the table, and its graph is `(z, z + 1)`. | `t3` (`Cleap/Bridge/G10Choice.lean`) |
| Y2 | Done (§0). | `Tele.choice`, `Real.choice` |
| Y3, H1 | Done. `sh.graph_iff : … ↔ ∃ z, (z = 0 ∨ z = 1) ∧ p₁ ≤ p₂ ∧ v = (z, z)` with numerals. `shy` has a public `y` and alternatives `y` and `succ y`, giving `z = y ∨ z = y + 1`. G9's `t5q` (a private `y`) gives `∃ y z, (z = y ∨ z = y + 1) ∧ …`. | `sh`, `shy` (`G10Choice`), `t5q` (`G9Dep`) |
| Y4, H2, T1 | Done. By request: `#logic_graph_decide sh [0, 0] (0, 1) as noMix01` emits `sh.noMix01 : ¬ selGraph …`. The reason is checked: "excluded under each of the 2 decision(s) of the shared choice(s) [z] (by `decide`)". The same holds for `(1, 0)`, and `(1, 1)` is a member. By theorem at every input: `sh_fields_eq` and `sh_no_mixed`. Control: `ind` (two independent choices) has `(0, 1)` and `(1, 0)` as members by request, and `ind_mixed` holds at every input where the guard holds. | `G10Choice` |
| H3 | Done. `#logic_graph_sound` and `#logic_graph_covers` for `sh` and `shy` through `graphSound_of_readers_tele` and `graphCovers_of_readers_tele`. The claims are also read through `graph_iff` (`soundAtRead`, `coversAtRead`). `#logic_derive_claims sh` and `logic_correct% sh` work through the public assembler. | `G10Choice` |
| Y5, T4 | Done. The test option `logic.pairSource.mutantSplitChoiceRoot` makes the generator give the second read of the choice its own root `p ++ [0]`. The joint readers refuse: "the shared binding 2 is realised on two roots ([1] and [1, 0])". Without the option the retry is served. If such a generator were trusted, the reading it would state is the independent one. A theorem refutes that reading against `sh.noMix01`. | `shM` (`G10Choice`) |
| Y6 | Unchanged from G9: the observations are total. Nothing in this step uses a partial public pair. | — |
| Y7, T5 | Done (§3). | `scripts/check-guard-order.sh`, CHECKS CG1 |
| Y8 | Binary choice of numbers bound by `let`, read any number of times. n-ary choice is not built (§2). | — |
| T2 | Done. `t2three` reads `z` three times (`(z, (z, z))`), and its graph is generated with one existential. `t2zero` does not read `z`: the choice still has its root `[1]`, and its graph has the existential with no reads in the result. | `G10Choice` |
| T6 | G9's statements are unchanged. One pin group moved: G9's `t5q` (a choice beside a guard) was refused as "not recognised" and is now served. Its pins show the generated source and graph, and its documentation says so. `c3q`'s refusal (no guard) is unchanged. The `#logic_graph` short report now names shared choices ("shared choices: z (step G10)"). No existing pin had one. | `Cleap/Bridge/G9Dep.lean` |
| Acceptance 1 | G9's hand proof `c3_no_mixed` is kept as a cross-check. `c3_no_mixed_tele` states the same proposition: equal fields for every total result of `c3src`. It is proved through the library's telescope (`Tele.choice` over `Tele.free`, `derives_wrap_iff`) instead of `derives_let_choice`. | `G10Choice` |
| Acceptance 2 | `propext`, `Quot.sound`, pinned per theorem. | `G10Choice` |
| Registration, rollback | `#logic_graph_decide` has a registration fixture and an injected kernel failure with a retry. The joint and graph commands keep theirs (G9). `ChoicePick` and `GraphDecide` are imported by `E5Registration`. | `Cleap/Bridge/E5Fixtures/GraphDecide.lean` |

## 2. Deviations, choices and findings

- **D1 (deviation): H1 is served with a guard on a public pair, not as a closed query.** The joint route needs an atom guard. The closed `let z := 0 <|> 1; (z, z)` with no guard stays unserved, as `c3q` (Fable's plan). The generated statements quantify over the public pair and carry `p₁ ≤ p₂`.
- **D2 (deviation): no n-ary choice.** `a <|> b <|> c` nests a choice inside an alternative. The alternatives must be deterministic (`DetT`), so it is refused as "not recognised", with the alternative named (`nary` in `G10Choice`). Iterating would need a choice entry whose alternative is itself a choice entry, with one root per level. That is a change to the law of an alternative, not just the recogniser. Proposed as P1.
- **C1 (choice): `#logic_graph_decide` in place of a witness request.** The brief asks for the exclusions "by request". There is no `#logic_witness` command. `#logic_graph_decide q [inputs] v as name` decides a point from `q.graph_iff`. It reads the readable theorem through its record (`readRecord?`, as the other graph requests do; Codex review), peels each shared choice into its two alternatives (`exists_choice_iff`) and then runs `decide`. It emits either a member or an excluded theorem. It refuses when a private unknown ranges over all numbers, with that as the reason, since no finite split decides it.
- **C2 (choice): the mutant is a `logic.pairSource.*` option.** It follows V14's `mutantDropCancelled` and is listed with it in CHECKS CT2 and in `scripts/test-checks.sh`.
- **F1 (finding): a decision root is typed `branch`, not `none`** (§0). The plan's `none` would have failed `typed`.
- **F2 (finding): `Meta.reduce` unfolds `Cleap.choice2` into an unreadable matcher.** A rebuilt `choice2` is then not definitionally recognised by `isDefEq` at reducible transparency. `reduceKeepChoice` (`PairEnvEmit`) abstracts the `choice2` applications, reduces, and puts them back with reduced arguments.
- **F3 (finding): an atom operand bound by a choice** (`atomChoice`) is refused by the earlier check that the program does not choose before the pair. G10's own refusal in `jointParts` is a second line of defence that this test does not reach.

## 3. Y7: guards before extraction

**The rule (CHECKS CG1).** `scripts/check-guard-order.sh` runs in CI after check-forbidden, with a self-test. It rejects any line of a tracked `Cleap/Meta` or `Cleap/Bridge` file where a lifted `(← …)` with a panicking extraction (`…]!`, `name!`) follows `&&` or `||`. Three lines are exempt by their exact text.

**Sites changed** (each now reads the shape with a reader that returns the components as an `Option`; T5 has an `#eval` of each reader on a refused shape, checking the returned reason or `none`):

| Site | Before | After |
| --- | --- | --- |
| `Cleap/Meta/PairEnvEmit.lean`, field reads of the joint route | `isAppOfArity … && (← … appArg!)` | `fieldPairOf?` (field index and root, or `none`) |
| `Cleap/Meta/PairEnvEmit.lean`, constructor decisions | `isAppOfArity … && (← … appArg!)` | `ctorDecisionOf?` (constructor and arity, or `none`; an alias gives `none`) |
| `Cleap/Bridge/GraphGen.lean`, pair types | `isPairNatTy` (PR 273's fix, ordered by hand) | `pairTyOf?` (the two component types), with `isPairNatTy` on top of it |
| `Cleap/Bridge/GraphGen.lean`, `readBody` | `!v.hasMVar && (← isDefEq …)` | nested `if` (not an extraction, but the same lifting) |
| `Cleap/Meta/PairGen.lean`, `prepare` | the result type's head read beside its guard | `tmResultTy?` |

**Exempt lines** (outside the binder and graph modules; each reason is in the script):

- `Cleap/Meta/Capability.lean`, two lines in `logic_correct%`. There is no guard. Both sides are decoded records whose keys exist, and a claim's type always has those arguments.
- `Cleap/Meta/Lift.lean`, one line. Every `ms[i]` is a metavariable of `forallMetaTelescope`, so `mvarId!` cannot fail.

**New readers in this step** (all return data, none extract beside a guard): `jaltRead`, `jchoiceRead`, `jaltOf?`, `liftedBinding?` (`PairEnvEmit`); `leadingPrivsF` with `PrivKind`, `leadingChoices` (`GraphGen`); `privatesF` (`GraphDecide`).

## 4. Proposals for the design (not applied)

- **P1.** n-ary choice by nesting entries. An alternative of a choice entry may itself be a choice entry with its own root, and the value is picked level by level. This changes the alternatives' law from `DetT` to a sum of `DetT` and a nested entry.
- **P2.** A served closed query. Let the joint route take a guardless body, with the trivial guard `True`, so that `c3q` and the closed `(z, z)` get generated claims without a public pair.
- **P3.** Name the short report's "private unknowns" as "private bindings" once deterministic bindings and choices are both listed. Today choices are listed separately and deterministic bindings not at all.
