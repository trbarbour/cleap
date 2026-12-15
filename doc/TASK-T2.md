# Task brief: KiCS2-for-Lean prototype, step T2 (the tier 2 rigid lift)

14 December 2026 · Timothy Barbour

## Goal and scope

Build the tier 2 combinator (D20) in the runtime, and prove what makes it trustworthy. Tier 2 is how most existing Lean definitions will be used in logic mode, including well-founded ones and those with proof arguments. It calls the original function unchanged, on arguments made known first. In order:

1. Write a generic "make known" operation per lifted type, and the rigid lift built on it, for functions of one or more arguments.
2. Get proof arguments from `Decidable` instances; a false obligation is `fail`.
3. Test strictness against tier 1, and test the examples the design names.
4. Prove adequacy, monotonicity, goodness and the semantic characterisation.

Everything is hand-written: no macros or generation. Step 3i wires tier 2 into the generator, as the default for undeclared existing definitions. Two tasks run in parallel:
- `doc/TASK-2d.md` edits existing `KicsLean/` modules;
- `doc/TASK-3y.md` works in a new `Cleap/` library.

So **add new files only:** `KicsLean/Rigid.lean`, `KicsLean/RigidProofs.lean` and `KicsLean/RigidTests.lean`, plus one import line each in `KicsLean.lean`, appended after `KicsLean.Tests`, one entry in the audit's `defaultAxiomFree` list (`Audit/Main.lean`) so that R8 covers `Rigid`, and one row in `doc/CHECKS.md`. Read the other modules, but don't edit them. If something you need is missing from them, define it in your own files and report it.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Inputs

- **Design:** `doc/DESIGN.md`.
  - Relevant sections: Lifting existing definitions (the tier table, declaring the tier, proof-carrying types), Meaning (the denotation, refinement), Strictness and termination (the fuel pattern).
  - Relevant decisions and requirements: D20, D21, D22, L6, L8.
- **Earlier work:**
  - `KicsLean/Core.lean`: lifted types, `NonDet`, `narrow`.
  - `KicsLean/Order.lean`: `ApproxOrder`.
  - `KicsLean/Meaning.lean`: `sem`, `decode`, `Coherent`, and the per-type, scope-indexed `N.L.Scoped Γ` and `Bool.L.Scoped Γ`.
  - `KicsLean/Completeness.lean`: `N.L.Good Γ`, `Bool.L.Good Γ`, `narrow_good`.
  - `KicsLean/Lifted.lean`: tier 1 examples, `ignore.L`, `first.L`.
- **Lean:** 4.25.0, core only. `lake build --wfail`, `lake test`, `scripts/check-forbidden.sh` and `scripts/test-checks.sh` must keep passing.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| R1 | Shape of "make known" | A class `Known (L : Type) (P : outParam Type)`, giving `known {R} [NonDet R] : Nat → L → (P → R) → R`, in continuation-passing style. It follows the fuel pattern: outer recursion on fuel, inner structural on the term. A constructor is made known field by field. Write the continuation `κ`. `choice i ars alts` gives `choice i ars (fun j => known n (alts j) κ)`. `fail` gives `fail`, and `cut` gives `cut`. `guard g c x` gives `guard g c (known n x κ)`. `hole i` at fuel `n + 1` gives `narrow i (fun t => known n t κ)`, and at fuel 0 gives `narrow i (fun _ => cut)`, as the fuel pattern does. Instances for `Bool.L` (plain `Bool`), `N.L` (plain `Nat`, as `N.L.decode` already uses) and `Color.L`. Also `List.L α` and `Pair.L α β`, given `Known` for the elements. |
| R2 | Embedding results | A class `Embed (P : Type) (L : outParam Type)` with `embed : P → L`, and instances matching R1. Use existing conversions (`N.L.ofNat`, `Bool.L.ofBool`) where they exist. |
| R3 | The rigid lift | `rigid1 (f : A → B) : Nat → A.L → B.L := fun n x => known n x (fun a => embed (f a))`, and the same for two and three arguments, making arguments known left to right. A function whose result type has no `Embed` instance is out of scope (report any you meet). |
| R4 | Proof arguments | For `f : (a : A) → p a → B` with `[DecidablePred p]`, use `rigidDec f n x := known n x (fun a => if h : p a then embed (f a h) else fail)`. Likewise with two arguments and a proposition on both, which covers `Nat.div`-style preconditions and `Nat.sub` with `b ≤ a`. A false obligation is `fail`, never an error. |
| R5 | Where the result lands | The fuel `n` passed to a rigid lift is the caller's current level, as with tier 1 callees (REPORT-3x finding 8). |
| R6 | Tier 2 is strict | By design: a `fail` or unbound variable in any argument is propagated or enumerated, even when `f` ignores that argument. Answers are a subset of tier 1's. The tests make this visible. |

## Theorems

All without `sorry`. Axioms at most `propext`, `Quot.sound` and `Classical.choice`, plus whatever the original function itself uses (report them). Required for `rigid1` and `rigid2` at `N.L` and `Bool.L` argument and result types. A generic proof over the `Known` class, with per-type facts as class fields, is preferred over per-function copies.

| Id | Statement | Requirement |
| --- | --- | --- |
| A1 | Adequacy: `rigid1 f n (embed a) = embed (f a)` for every `n`. Likewise `rigid2`, and `rigidDec` when the obligation holds; when it doesn't, the result is `fail`. | Required |
| A2 | Monotonicity in argument-monotone form: `n ≤ m → x ⊑ x' → rigid1 f n x ⊑ rigid1 f m x'`, with `ApproxOrder` from `Order.lean`. Likewise `rigid2`. | Required |
| A3 | Goodness, per result type: for example, `N.L.Good Γ x → N.L.Good Γ (rigid1 f n x)` when both are `N.L`. Likewise for `Scoped`, `rigid2` and `Bool.L`. This is what step 2d's composition needs. | Required |
| A4 | Soundness under a valuation: for coherent `σ`, if `sem σ (rigid1 f n x) = value v`, then `sem σ x = value a` for some `a` with `v = f a`. | Required |
| A5 | Completeness under a valuation: for coherent `σ`, if `sem σ x = value a`, then for every `n` with `n ≥ 1 +` the largest depth of a ground term `σ` assigns to a hole of `x`, `sem σ (rigid1 f n x) = value (f a)`. For an `N.L` hole valued `a` that is `a + 1`; for `Bool.L`, 1. | Required for `N.L` and `Bool.L` |
| A6 | Subset of tier 1: for `ignore.L` against the rigid lift of `fun _ => 1`, and `first.L` against `rigidDec` of `fun xs (h : xs ≠ []) => xs.head h`, every `v` with `sem σ (rigid … ) = value v` also has `sem σ (tier1 …) = value v`. | Required for these two; the general statement may be left stated |

## Tests

As `#guard`s in `RigidTests.lean`. Observe answers with `searchAt` or `eval` from `Search.lean`. Don't use `search`: step 2d renames it.

| Test | Query | Expected |
| --- | --- | --- |
| K1 | `rigid1 Nat.succ` on `coin` | 1, 2; exhaustive |
| K2 | `rigid2 Nat.gcd` (well-founded) on `(coin, 6)` | `gcd 0 6 = 6` and `gcd 1 6 = 1`; exhaustive |
| K3 | `Nat.gcd` with both arguments free, under a guard `gcd x y =:= 2`, at a small fuel | only pairs with gcd 2 among those enumerated; not exhaustive (`narrowingCut`) |
| K4 | `rigidDec` division, `x / y` with `y > 0`: `(4, coin)` | `fail` for 0, which is dropped, and 4 for 1 |
| K5 | Strictness: the rigid lift of `fun _ => 1` on `failed` | no answer. Contrast `ignore.L` on `failed`, which gives 1 |
| K6 | Strictness: `rigidDec` of `fun xs (h : xs ≠ []) => xs.head h` on `1 :: failed`, so that `[]` fails as it does in `first.L` | no answer. Contrast `first.L` on `1 :: failed`, which gives 1 |
| K7 | Unbound argument: the rigid lift of `fun _ => 1` on `free` | 1, once per enumerated value up to the fuel, with `narrowingCut`; tier 1 `ignore.L` gives 1 once, exhaustively |
| K8 | Sharing: `let x := coin; rigid2 (· + ·) x x` | 0, 2 |
| K9 | Pull-tabbing: `rigid1 f` on a `choice` gives a `choice` with the same ID, checked by `rfl` | holds |
| K10 | Mixing tiers: tier 1 `add.L` applied to the result of `rigid1 Nat.succ` on `coin` | as the plain composition |

## Acceptance criteria

- [ ] `lake build --wfail` succeeds; all tests pass as part of the build.
- [ ] No `sorry`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint` or `@[extern]`. Every definition in `Rigid.lean` is structural (audit R6, R8). The originals called may be well-founded; they are called, not lifted.
- [ ] A1–A5 are proved for `rigid1` and `rigid2` at `N.L` and `Bool.L`; A6 for `ignore` and `first`.
- [ ] K1–K10 pass.
- [ ] Only new files are added, plus the import lines, the audit entry and the `CHECKS.md` row.
- [ ] `doc/reports/REPORT-T2.md` is written.

## Out of scope

- Generating tier 2 lifts from declarations, or making tier 2 the default in the elaborator (step 3i).
- `Fin n`, subtypes and structures with Prop fields (D21): note what each would need from `Known`.
- Native numbers (D9). `Nat` here is the plain type of the unary `N.L`, so K2 and K3 are slow by design. Keep their fuel small.
- Theories, CHR, encapsulated search.

## What to report back

Write `doc/reports/REPORT-T2.md` with:

1. **Status:** each acceptance criterion, met or not, and for each theorem: proved, under which hypotheses, stated, or missing.
2. **Design findings:** anything in `doc/DESIGN.md` or R1–R6 that proved wrong, unworkable or underspecified, with the evidence. This matters most. In particular, whether "answers are a subset of what tier 1 would give" holds in general, and how fuel should be shared between making arguments known and the caller's own recursion.
3. **Choices made:** every decision this brief didn't fix, and why.
4. **Cost:** node counts for K2 and K3 against tier 1 equivalents where they exist, and whether `known` should be lazier, for example by making an argument known only to the depth the function inspects. That would no longer be tier 2 as defined; report it as a proposal.
5. **Recommendations for step 3i:** what the generator must emit per type (the `Known` and `Embed` instances), per declared function, and what a call from tier 1 code to a tier 2 function looks like.

Don't edit `doc/DESIGN.md`; put proposed changes in the report.
