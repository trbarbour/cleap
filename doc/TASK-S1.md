# Task brief: step S1 (independent source rules)

15 December 2026 · Drafted by Claude for Timothy Barbour, with design advice from Fable · Follows `doc/ADOPTION.md` S1 and `doc/ARCHITECTURE.md` §1–2

## Goal and scope

Give the first-order core a meaning of its own, stated without the lifter, lifted types, decision maps or search (L15, D34, Q12). This is the first slice. It must be small enough to finish, and strong enough to tell **two uses of one binding** from **two evaluations of one expression**. In order:

1. A small typed syntax with explicit binding.
2. A judgement of finite derivability over partial values.
3. The seven distinguishing examples, proved in both directions.
4. Stability under renaming and weakening.
5. Two wrong semantics as negative controls.

A later step, S2, will relate this to generated code. This step proves nothing about the runtime and imports nothing from it.

Two tasks run in parallel:
- `doc/TASK-R1.md` adds new files elsewhere;
- `doc/TASK-A1.md` edits the audit and some `KicsLean/` proofs.

So **add new files only:**
- `Cleap/Source/` as its own Lake library `CleapSource` (one `lakefile.toml` stanza, which only S1 touches), so that A1's inventory and the generated-code audit don't pick it up mid-flight;
- a script `scripts/check-source-deps.sh`, wired in with one line at the end of `scripts/test-checks.sh` and of the CI workflow, and nothing else there, since A1 edits both;
- one row at the end of the table in `doc/CHECKS.md`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Inputs

- **Design:** `doc/DESIGN.md`.
  - Sections: Meaning, especially "Strict evaluation doesn't change the meaning" and "An answer denotes a relation"; "Lifting preserves sharing".
  - Requirements and decisions: L4, L5, L6, L13, L15, D27, D34, Q12.
- **Plan:** `doc/ADOPTION.md` S1, whose example table this brief adopts; `doc/ARCHITECTURE.md` §1–2.
- **Background reading:** call-time choice and let-rewriting (López-Fraguas, Rodríguez-Hortalá and Sánchez-Hernández; `arxiv.org/abs/1209.2617`). Its CRWL-style partial values are one suitable model; you may choose another if it proves the same examples.
- **Lean:** 4.25.0, core only.

## Rules

- **Dependencies:** modules under `Cleap/Source/` import only Lean core and each other. No `KicsLean`, no `Cleap.Meta`, no generated code. `scripts/check-source-deps.sh` enforces this, with a fixture that it must reject.
- **Assumptions:** proofs use at most `propext` and `Quot.sound`. This is L13's target, met here from the start. No `Classical.*`, no `classical` tactic, no `open Classical`. Pin `#print axioms` on every headline theorem.
- No `sorry`, `partial`, `unsafe`, `native_decide`, axioms, `termination_by` or `decreasing_by`. Use structural recursion, or induction on derivations.
- No executable enumerator is required. A small decidable checker for the examples is welcome, but the theorems must not rest on running it.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| S1a | Syntax | Types: a two-constructor data type (`zero`, `one`) and pairs. Terms: variables, `let`, binary choice, `failed`, constructors, pairs, `fst`/`snd` (or case on a pair), and case on the two-constructor type. No functions, no free variables, no recursion in this slice (Fable). |
| S1b | Binding | Intrinsically scoped and typed variables (de Bruijn indices into a typed context), with weakening and context extension. Or a raw syntax with a proved lookup judgement, if that is simpler; record the choice. |
| S1c | Values | Partial values ordered by information: bottom (`⊥`, undemanded), constructors, and pairs whose fields are independently partial. Bottom is never a successful ground answer. |
| S1d | Judgement | `Derives Γ ρ e v`: under an environment `ρ`, which gives each variable one partial value, `e` can produce the partial value `v` by a finite derivation. **`let`** chooses *one* approximation of its bound expression, and the body sees that same value at every use. **Choice** takes a non-bottom observation from one arm. **`failed`** has only `⊥`. A **variable** derives every `v ⊑ ρ x`. **Case** demands only the constructor it inspects. **Pairs** demand their fields independently. Every expression derives `⊥`. |
| S1e | Observations | `Obs e v`: `v` is total (no `⊥` anywhere) and `Derives [] [] e v`. A fuel cut or a timeout is never a source value: none exists in this layer. |

## Theorems

All without `sorry`, with axioms at most `propext` and `Quot.sound`.

| Id | Expression | Required observations (both inclusions, or an iff) |
| --- | --- | --- |
| E1 | `let x := coin; (x, x)` | exactly `(0, 0)` and `(1, 1)` |
| E2 | `(coin, coin)` | all four pairs |
| E3 | `let x := failed; zero` | exactly `zero` |
| E4 | `let x := failed; x` | none |
| E5 | `fst (zero, failed)` | exactly `zero` |
| E6 | `let p := (coin, failed); (fst p, fst p)` | exactly the diagonal |
| E7 | `let x := coin; let x := one; x` | exactly `one`, with no capture |

`coin` abbreviates `zero <|> one`, written afresh at each occurrence.

| Id | Statement | Requirement |
| --- | --- | --- |
| R1 | Weakening: adding an unused binding preserves `Derives` both ways | Required |
| R2 | Renaming: a consistent renaming of variables preserves `Derives` (with intrinsic scoping, a context morphism) | Required |
| R3 | Monotonicity: if `e` derives `v` and `v' ⊑ v`, then `e` derives `v'` | Required |
| N1 | Eager `let` is wrong: define the variant where `let` demands a total value of its bound expression, and prove it gives no observation for E3 | Required |
| N2 | Substitution is wrong: define the variant where a `let`-bound variable re-evaluates its expression at each use, and prove it admits `(0, 1)` for E1 | Required |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| D1 | `scripts/check-source-deps.sh` on a fixture under `Cleap/Source/` that imports `KicsLean.Core` | Rejected |
| D2 | The same script on the real `Cleap/Source/` | Accepted |
| D3 | `#print axioms` on E1–E7, R1–R3, N1 and N2 | At most `propext` and `Quot.sound`, pinned |

## Acceptance criteria

- [ ] `lake build --wfail` succeeds; all checks pass, including the new dependency check.
- [ ] E1–E7, R1–R3, N1 and N2 are proved, with axioms pinned.
- [ ] Nothing in `CleapSource` imports the runtime or the generator.
- [ ] Only new files are added, plus CI wiring and one `CHECKS.md` row.
- [ ] `doc/TRACE.md` gains section 15 for S1 naming L15 and D34.
- [ ] `doc/reports/REPORT-S1.md` is written.

## Out of scope

- Functions, recursion, free variables, `=:=`, guards (the next source slice).
- Any bridge to generated code (step S2).
- Closures, capsules, negation, higher-order answers.

## What to report back

Write `doc/reports/REPORT-S1.md` with:

1. **Status:** each criterion and theorem, with pinned axioms.
2. **Design findings:** anything in `doc/DESIGN.md`, S1a–S1e or `doc/ADOPTION.md` S1 that proved wrong or underspecified, with the evidence. This matters most.
3. **Choices made**, especially the representation of binding and of partial values, and why.
4. **Proof cost**, and what the next slice needs: function clauses with structural recursion, then free variables as logical unknowns related by one assignment, then `=:=` and guards.
5. **Recommendations for step S2:** the statement shape of a paired source/target theorem for E1 and E2 against the generated code, and the mutant that should fail it.

Don't edit `doc/DESIGN.md`; put proposed changes in the report.
