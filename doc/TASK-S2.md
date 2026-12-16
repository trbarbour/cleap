# Task brief: step S2 (translation validation)

16 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/ADOPTION.md` S2 and `doc/reports/REPORT-S1.md` §2 and §5

## Goal and scope

Step S1 gave the first-order core a meaning of its own (`Cleap.Source.Obs`). This step relates it to code the generator actually emits: for a handful of queries, the **source observations** and the **target denotation** (`KicsLean.answers`) are proved equal, and **mutants** of the generated code that lose or add sharing, or evaluate a `let` eagerly, are proved to break that equality. In order:

1. **Per-construct valuation lemmas** for the generated code of the fragment: constructors, `choice2`, `failed`, and generated case functions on a two-constant type and on a pair.
2. **Paired theorems** for the shared and independent coin (E1b, E2b), then for E3 and E5.
3. **Negative controls:** lost sharing, added sharing and an eager `let`, each proved to break the paired theorem.
4. **Extraction:** a reviewable reader from a user's `@[logic]` declaration to the source syntax tree, checked against S1's hand-written trees, with the capture tests that S1 could not express (REPORT-S1, finding 1).

This step proves nothing about search or the scheduler (ADOPTION: "do this before appealing to the scheduler"). The arithmetic extension of ADOPTION S2 (`sumTwo` for every target `k`, combined with eventual coverage) was done by step R1 (`Cleap.Tests.SumTo.sem_sumTo` and `covers_iff`, REPORT-R1 §2.2). The source layer has no numbers yet, so that result has no source side to pair with; record this and don't redo it.

A sibling thread does step R2 in parallel. It edits `KicsLean/` and adds new test files, and takes TRACE section 17. So **add new files only**:
- `Cleap/Bridge/` as its own Lake library `CleapBridge` (one `lakefile.toml` stanza, plus `defaultTargets`);
- TRACE section 16, one row at the end of `doc/CHECKS.md` if a new check is added, and the report `doc/reports/REPORT-S2.md`;
- one line in `scripts/check-classical.sh` listing the bridge modules as migrated, if they avoid classical logic.

Don't edit `Cleap/Source/`, `KicsLean/` or the generator. If something is missing there, define it in the bridge and report it. Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Inputs

- **Plan:** `doc/ADOPTION.md` S2; `doc/ARCHITECTURE.md` §1–2.
- **Design:** `doc/DESIGN.md`, Meaning ("Strict evaluation doesn't change the meaning", "An answer denotes a relation"), "Lifting preserves sharing"; L5, L13, L15, D20, D27, D34, Q12.
- **Earlier work:** `doc/reports/REPORT-S1.md` (findings 1, 4, 5 and §5 above all); `Cleap/Source/Examples.lean` (`e1b`, `e2b`, `e3`, `e5`, `e7`); `Cleap/Tests/Connect.lean` (two-constant types connect to `KicsLean.Bool.L`); `KicsLean/Meaning.lean` (`answers`, `Coherent`, `choose`).
- **Lean:** 4.25.0, core only. `lake build --wfail`, `lake test` and every script in `doc/CHECKS.md` must keep passing.

## Rules

- **Assumptions:** at most `propext` and `Quot.sound` (L13). No `Classical.*`, no `classical` tactic. Pin `#print axioms` on every headline theorem with `#guard_msgs`.
- No `sorry`, `partial`, `unsafe`, `native_decide` or axioms. The extraction reader is meta code and may use ordinary `MetaM`; it is not part of any proof.
- The **source side** of every theorem is stated with `Cleap.Source.Obs` on a `Cleap.Source.Tm`, and the **target side** with `KicsLean.answers` (or `Semantics.sem` under a coherent valuation) on the generated `.L`. Neither side is derived from the other.
- Theorems about concrete runs of the search are not required. A theorem must not rest on running code.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| V1 | Target type | A user type `Bit` with two constants, `deriving Lifted`, so that it connects to `KicsLean.Bool.L` (step 3i, J1). Pairs appear only inside a query, never as its result: products are not connected (R2). |
| V2 | What is compared | Source: `Obs e v`. Target: `KicsLean.answers P b`, which is "some fuel and some coherent valuation give the value `b`", with no search. The decoding `enc : Bit → Val .bit` is injective, and every total source value of type `bit` is in its image, so an iff over `Bit` is the whole statement. |
| V3 | Statement shape | For each pair `(e, P)`: **(T→S)** `answers P b → Obs e (enc b)`; **(S→T)** `Obs e (enc b) → ∃ σ, Coherent σ ∧ ∀ n ≥ n₀, sem σ (P n root) = value b`, with `n₀` given explicitly (persistence at larger fuel). Their conjunction gives `Obs e (enc b) ↔ answers P b`. |
| V4 | Proof structure | Per-construct lemmas, composed per query. In particular, one generic lemma for any generated case function on `Bit`, from the definitional equations it satisfies, rather than a separate unfolding of every query. The valuation `σ` plays the role of the source derivation's choices: one choice ID is one choice, shared by every use. |
| V5 | Holes | The queries of this step have no free variables, so their generated values contain no holes. The lemmas may assume that, stated as an explicit predicate. Holes and fuel demand belong to the next source slice. |
| V6 | Mutants | Each mutant is a hand-written `Program` that differs from the generated one at one site, with that relation stated by `rfl` where possible (for example, the lost-sharing mutant of E1b is definitionally the generated E2b). Each negative control proves that the mutant has a target answer the source excludes, or the reverse, and concludes that the paired theorem fails for it. A failing tactic is not enough. |
| V7 | Extraction | A term elaborator `source% d` reads the skeleton `LogicSkel.d` (the plain-typed definition the lifter read) and builds a `Tm [] a`. Fragment: `let`/`have`, `Logic.choice`, `Logic.failed`, the two constants of `Bit`, `Prod.mk`, and `match` on `Bit` or on a pair. A pair match is read as a `let` of the scrutinee and projections, since a `match` evaluates its scrutinee once. Anything else is an error naming the construct. Its output is checked against S1's trees by `rfl`. |

## Theorems and tests

| Id | Statement | Requirement |
| --- | --- | --- |
| P1 | E1b, `let x := coin; same x x`: both directions of V3; exactly `zero` | Required |
| P2 | E2b, `same coin coin`: both directions; `zero` and `one` | Required |
| P3 | E3, `let x := failed; zero`: both directions; exactly `zero` | Required |
| P4 | E5, a projection of `(zero, failed)`: both directions; exactly `zero` | Required; if the extraction of a pair match differs from `Examples.e5`, prove the source side for the extracted term |
| M1 | Lost sharing: E1b with the two uses of `x` given fresh choices admits `one`; the source excludes it | Required |
| M2 | Added sharing: E2b with one choice shared loses `one`; the source has it | Required |
| M3 | Eager `let`: E3 with the bound `failed` forced loses `zero`; the source has it (the target image of S1's N1) | Required |
| X1 | `source% e1b`, `e2b`, `e3` equal `Examples.e1b`, `e2b`, `e3` by `rfl` | Required |
| X2 | Capture: `let x := coin; let x := one; x` extracts to `Examples.e7`; an inner shadowing binder that the outer name is used after extracts to the right indices | Required |
| X3 | Unsupported constructs (a call to another definition, a lambda, a free variable) are rejected with a message, pinned | Required |
| A | `#print axioms` for P1–P4, M1–M3 | At most `propext` and `Quot.sound`, pinned |

## Acceptance criteria

- [ ] `lake build --wfail` and every check pass.
- [ ] P1–P4, M1–M3 proved; X1–X3 pass; axioms pinned.
- [ ] Only new files, plus the lakefile stanza, TRACE §16 and the report.
- [ ] `doc/reports/REPORT-S2.md` is written.

## Out of scope

- Free variables, `=:=`, guards, functions and recursion in the source (the next source slice).
- Pairs as query results (R2), closures (ADOPTION's later closure test), search and fairness (F1).
- A verified extractor. The reader's correctness is the remaining trusted step, and the report must say so.

## What to report back

`doc/reports/REPORT-S2.md` with: status of each item with pinned axioms; **design findings**, especially anything in REPORT-S1 §5 or ADOPTION S2 that proved wrong or underspecified; choices made; proof cost; and what the next source slice and the bridge need, in particular how the per-construct lemmas would extend to holes, fuel and function calls.
