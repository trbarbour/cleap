# Report: step N2 (answers range over sorted valuations)

17 December 2026 · plan: Fable's design for N2 (there is no TASK brief), after Astra's `doc/REVIEW-63-79.md` §1, which Tim accepted · design: `doc/DESIGN.md` L4, L14, D12, D28, D32 · code: `KicsLean/SortedAnswers.lean`, `Cleap/Tests/SortedAnswers.lean` (new) · trace: `doc/TRACE.md` §39

N2 is in three parts. **N2a** (this PR) is additive: the sorted relation is defined beside the raw one, and the two are proved equal for typed programs over contexts of numbers and Booleans. No existing statement changes. **N2b** renames the raw relation `answers` to `answersRaw`. **N2c** makes the public `answers S P v` the sorted relation, and gives `SourceLevel` the context.

> **For a typed program over numbers and Booleans, ranging over sorted valuations loses no answer.** Any coherent valuation that gives a typed program a value can be *repaired* (each sorted ID mapped to a well-sorted tree of its sort, keeping a legal head) into a coherent, sorted valuation that gives the same value at the same fuel. So the sorted and the raw relations agree (`answersSorted_iff_raw`). Where the program is *not* typed by the context, they differ, and the tests pin how.

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned.

## 1. Decisions (Fable's design)

| Question | Decision | Alternatives rejected |
| --- | --- | --- |
| One relation or two | `answersWith ev S P v`, the sorted existential over an interpretation `ev`; `answersSorted` is it at `Semantics.sem`, `answersA` at `BranchTerm.semA` (`answersA_iff_with`, `Iff.rfl`) | A second copy of the existential for each meaning. |
| How sorted and raw are related | A **repair** `repairV S σ`: at a sorted ID, the tree repaired at the ID's sort; elsewhere unchanged. Numbers keep `zero` and `succ` heads and repair the field; a Boolean keeps `false` and `true`; any other head becomes the sort's witness | Building a sorted valuation from the program's run: needs the run's footprint. Choosing the witness everywhere: loses values the program reads. |
| Why the repair is coherent | The repair is one function of (sort, tree), and a sorted ID's children have the field sort, so a kept `succ` head's field is the repaired child | |
| The scope of conservation | `FlatCtx S`: no data root is a product | Products now: a malformed pair head forces the witness, whose components disagree with the children repaired one by one. Left open (§4). |
| Generic statement | Class `Conserves`: a typed term keeps its value under the repair. Instances for the reference `N.L` and `Bool.L` by structural recursion over `Typed`; for a generated type by transport (`Transport.conserves`) | A per-program proof. |

## 2. What was built (N2a)

| Item | Theorem or test | Axioms |
| --- | --- | --- |
| The sorted relations | `answersWith`, `answersSorted`, `answersA_iff_with`, `answersSorted.raw` | none |
| The repair is sorted and coherent | `repairV`, `sorted_repairV`, `coherent_repairV` | none; p, q |
| The repair keeps decodable trees, constructor tests, choices, bind constraints | `repairNat_of_decode`, `repairBool_of_decode`, `ctorIs_repairV`, `choose_repairV`, `holds_repairV`, `gate_repairV` | p, q |
| **Conservation** for typed reference terms | `N.L.sem_repair`, `Bool.L.sem_repair`, instances `Conserves N.L Nat`, `Conserves Bool.L Bool` | p, q |
| Conservation for a generated type | `Transport.conserves` | p |
| **The sorted and raw relations agree on typed programs** | `sorted_success`, `answersSorted_iff_raw` | p, q |
| Sorted and joint relations agree on atom-free programs | `N.L.answersSorted_iff_answersA`, `Bool.L.answersSorted_iff_answersA` | p, q |
| Root assignments of the right sorts give sorted valuations | `sorted_ofRoots` | none |

p = `propext`, q = `Quot.sound`.

## 3. Tests (`Cleap/Tests/SortedAnswers.lean`)

| Test | What it shows |
| --- | --- |
| T1 `t1` | A number hole under a context that says Boolean: the raw relation answers 1, the sorted one does not, and still answers 0. The program is not typed by that context, so conservation does not apply. |
| T2 `t2` | A valuation giving a number root and a Boolean root the same tree is sorted, yet the alias between them is not compatible (`AliasOK` fails). Sortedness alone does not decide alias compatibility. |
| T3 `t3` | A raw witness with an ill-sorted tree at a root the program never reads is unsorted; its repair resets that root, keeps the read one, and the answer survives. |
| T4 `t4` | The generated `positive` query (`(x =:= succ y) &> x`) answers exactly the positive numbers under its generated context, with the sorted witness `σP n`. |
| T5 `t5` | A generated query without `=:=` has the same sorted and raw answers, through the transported `Conserves` instance. |
| T6 `t6` | Without atom guards, the sorted and joint relations agree under any context. |

The module audits its generated declarations (`#audit_generated`, pinned).

## 4. Findings and open items

* **Typing of `=:=`.** There is no lemma that the bind constraints made by `unify` are typed (`ConstraintOK`) for typed operands. So conservation does not yet cover programs with `=:=`; T4 proves `positive` directly by its sorted witness instead. N2c needs either such a lemma, or a sorted witness per registered source result. This is the main risk for N2c.
* **Generated `Conserves` instances.** `Transport.conserves` is instantiated by hand in the tests. `Connect` does not emit it, because a generated product type has no reference instance (products are outside `FlatCtx`). Emitting it for number and Boolean types is a small change for N2c.
* **Products.** Conservation over product contexts needs a repair that rebuilds a pair from its repaired children, with the witness only for a missing head. Not needed for any current source result.
* **N2c question for Tim**: should a query without a generated context lose the `source` capability, or keep it under a separate raw name? Astra favoured the separately named raw capability; **Tim chose it** (17 December), see §6.

## 5. N2b: the raw relation renamed

`KicsLean.answers` is now `KicsLean.answersRaw`, everywhere it is used (84 uses in 30 modules, and the backquoted names in comments). No statement, proof or axiom pin changes otherwise; the test helper `Cleap.Tests.answers` (a list of collapsed results) keeps its name. This frees the name `answers` for the sorted relation in N2c.

Fable's review of the `=:=` finding (§4): none of the nine registered `source` results needs a typing lemma for `unify`. Six have no data roots, so every valuation is sorted for them; `positive` is test T4; `cyclic` and `u6q` have no answers under either relation. The typing lemma, and typing of generated programs in general, is a later step (N2d).

## 6. N2c: `answers` and `source` are sorted

| Item | Where | Notes |
| --- | --- | --- |
| **`answers S P v`**, the public denotation: coherent valuations sorted by `S` | `KicsLean/Answers.lean` | Was `answersSorted` (N2a). `answersWith` and `answers.raw` moved here, so the bridge's statement needs only `Meaning` and `SortedModel`. |
| No data roots: every valuation is sorted | `sorted_of_noData`, `answers_iff_raw_of_noData` | Fable's lemma for the choice-only queries. |
| **`SourceLevel S e enc P`** (sorted) and `SourceLevelRaw e enc P` (the old statement) | `Cleap/Bridge/Statement.lean` | `SourceLevel.of_raw` turns a raw pairing into a sorted one given the two relations agree; `of_obs_iff`, `obs_iff` for both. |
| **`source` fixes `S := q.ctx`** | `Cleap.Meta.statementOf` | A query without a generated context cannot state `source`; the error says so (pinned with `lamQ`, a query applying a function value). |
| **`sourceRaw`**, Tim's decision (keep the unsorted claim under its own name) | `Cleap.Meta.Capability` | The same fixed term and encoding over raw answers; a capability row only when registered (`positive` registers both). |
| `paired` stays raw | `statementOf` | A supplied specification; its statement is read off the theorem. |
| The nine registered `source` results, re-proved sorted | `e1b`, `e1p`, `e2b`, `e3`, `e5` (`Bridge/Capability.lean`, via `noData_tac` and `of_raw`); `c3_source` (`of_obs_iff` after `of_raw`); `b1` (`OpenAnswer.sorted_answers_iff`, moved from the N2a test); `b2`, `b3` (both sides empty, via `answers.raw`) | No statement was false under the sorted relation, so nothing needed Tim. |
| M4 under the sorted statement | `m4_sorted` | The mutant answers `zero` under its own context (witness `σM`, sorted), so no sorted pairing holds either. |

Unchanged: the raw paired theorems (`p1`…`p4`, `answers_iff`, `*_no_answer`, `sumTo_paired`, the `checked` pairings, mutants) are stated with `answersRaw` / `SourceLevelRaw`; the generic runtime theorems stay raw. `SourceLevelA S` (atoms read by their truth) and `SourceLevel S` agree on atom-free programs (`N.L.answers_iff_answersA`); they are kept apart.

Later (N2d, Fable): a typing lemma for `unify`'s bind constraints and typing of generated programs, so `answers_iff_raw` applies to `=:=` queries without a hand witness; `Connect` could then emit `Conserves` for number and Boolean types.

## 7. N2d, part 1: `=:=` of typed terms is typed

Tim approved N2d (17 December): evidence that a generated program uses its context correctly (Astra, REVIEW-63-79 §1).

| Item | Theorem or test | Axioms |
| --- | --- | --- |
| A typed continuation of unification; the top continuation emits a typed guard | `KTyped`, `unify.done_typed` (`KicsLean/SortedUnify.lean`) | p |
| **Unifying typed numbers or Booleans gives a typed `Bool.L`**: every collected binding fits its ID (`BindOK`), so the guard is `ConstraintOK` | `N.L.bindK_typed`, `N.L.unifyK_typed`, **`N.L.unify_typed`**; the same for `Bool.L` | p |
| `b &> x` of a typed condition and a typed number is typed, at every fuel; narrowing a Boolean hole is a typed choice | `N.L.ensureL_typed`, `choiceOK_bool` | none |
| T7: `positive` is typed by its generated context, so its sorted and raw answers agree by conservation, with no hand witness | `positive_typed`, `t7` | p, q |
| M1: under a context declaring `x` Boolean, `positive` is not typed | `m1` | p, q |
| M2: aliasing a number hole with a branch site's hole is not typed | `m2` | p |

This closes the finding of §4: conservation now covers queries with `=:=` once their typing is shown. Part 2 (Fable's plan) generates that typing for lifted programs, as `q.good` is generated: a library of per-construct typing lemmas relative to the supply (`CtxAt`), generated `T.L` typing lemmas and a `Conserves` instance in `Connect` (only where the reference type conserves, so products are skipped), and per query `q.typed`, `q.ctx_flat` and `q.sorted_iff_raw`.
