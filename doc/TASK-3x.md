# Task brief: KiCS2-for-Lean prototype, step 3 experiments (elaboration and generation)

14 December 2026 · Timothy Barbour

## Goal and scope

Find out, by experiment, whether Lean 4's metaprogramming can do what step 3 of `doc/DESIGN.md` needs: elaborate `logic def`s into skeletons, generate lifted types, and generate lifted functions that Lean accepts as structural. This runs in parallel with step 2c (`doc/TASK-2c.md`), which is reworking the core's decision maps and proofs. So this task covers only what doesn't depend on maps, search or proofs.

These are experiments, not the final generator. For each, the result wanted is "Lean accepts the output as structural and axiom-free", or the smallest case where it doesn't, with the error. A negative result reported clearly is a success.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it.

## Inputs and layout

- **Design:** `doc/DESIGN.md`. Relevant: The transformation adapted to Lean (Elaboration, Surface, Lifted types, Lifted functions, Lifting existing definitions), Strictness and termination (the fuel pattern, matchers, flattening), D2, D3, D6, D7, D8, D20, Q4, Q5, Q11, Q13.
- **Hand-written model:** `KicsLean/Core.lean` and `KicsLean/Lifted.lean` show the shape generated code should have (`f.G`, `f.L`, `f.M`; see `doc/reports/REPORT.md`, recommendation 1). Read them; don't import or edit them. Step 2c is changing them.
- **Lean:** 4.25.0, core only (no Mathlib, no other dependencies).
- **Layout:** a new Lake library `Experiments`, in `Experiments/` with root `Experiments.lean`, added to `lakefile.toml` as its own `lean_lib`. Touch nothing under `KicsLean/`, `Audit/` or `doc/` except as said below.
- **Prelude:** `Experiments/Prelude.lean` defines what generated code targets, independently of `KicsLean`: `ID`, `Supply`, a stub `Constraint`, and the class `NonDet α` with `choice (i : ID) (ars : List Nat) (alts : Nat → α)`, `fail`, `hole`, `guard` and `cut`. Generated code must build and match lifted values only through `NonDet` and per-type `narrow` functions, so that the node shape can later change in one place.

## Rules

- Metaprogram code (macros, elaborators, `MetaM`, `CommandElabM`) may use `partial def`, as Lean's own does. **Generated declarations may not:** no `sorry`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint`, `@[extern]`, no `termination_by` or `decreasing_by`, no well-founded recursion, no axioms. Skeletons are the exception: they are `noncomputable` by design and never executed.
- Extend the existing checks so that they still pass and cover this: `scripts/check-forbidden.sh` must exempt metaprogram source files in `Experiments/` by an explicit list, not a blanket exclusion; and a check (a command or the audit tool) must confirm, for every generated lifted declaration, no `WellFounded.fix` and no axioms.
- `lake build --wfail` must succeed. An experiment that fails is recorded as an `#guard_msgs` test capturing the error, or as a file excluded from the build and quoted in the report, not as a broken build.

## Experiments

### X1. Placeholders and the scoped choice operator (D6, D7)

- `Logic.choice` as an `opaque` constant taking a site number, with a left-returning implementation; `Logic.failed` and `Logic.free` as `noncomputable opaque` constants requiring `[Nonempty α]`.
- A `logic def` command that elaborates its body at plain types, with `a <|> b` becoming `Logic.choice n a (fun _ => b)` for a fresh site number `n`. Try a scoped macro rule and a scoped elaborator; report which works and why.
- Check: outside `logic def`, `<|>` on `Option` elaborates as before, and `(0 <|> 1 : Nat)` is still an error. Inside, `decide` and `rfl` can't prove `Logic.choice 1 0 (fun _ => 1) = 0`, and two occurrences with different site numbers are not definitionally equal.
- Check what happens to `<|>` inside a `logic def` on `Option` values, and inside nested `do` blocks.

### X2. Skeleton names (Q13)

- Skeletons live under a reserved namespace; an environment extension maps each public name to its skeleton and (later) its lift.
- Test name resolution from one `logic def` to another: in the same namespace, across namespaces with `open`, across two modules (import), in a `mutual` block, under partial application, and with a local variable shadowing a logic definition.
- Report how errors in a `logic def` body are shown to the user: do they mention the skeleton's name or placeholders?

### X3. Generated lifted types (D2, Q5)

- A command that, from an existing inductive type, generates its lifted type (original constructors with lifted fields, plus n-ary `choice`, `fail`, `hole`, `guard`, `cut`), its `NonDet` instance and its `narrow` function (one branch per constructor, with arities).
- Types: `Bool`, a Peano `N`, `List α`, `Prod α β`, a three-constructor `Color`, `Option α`, `Tree` with a `List Tree` field (nested), a mutual pair of types, and a structure with two fields.
- For the nested type, confirm or refute Q5: is turning `SizeOf` generation off needed, and does anything else then break?
- Report which instance arguments polymorphic types need (`[NonDet α]`, and what a later normalisation class would require).

### X4. Generated lifted functions (D3, D8, Q4)

Generate fuel-style lifted functions (body `f.G` taking one continuation per function in its group and the current level of callees; fuel wrapper `f.L`; a fuel-indexed matcher receiving its branches as closures for each `match` on a non-argument; nested patterns flattened into auxiliaries) and check that Lean accepts each as structural and axiom-free.

| Function | What it tests |
| --- | --- |
| `not`, `and` | Smallest cases |
| `append` | Polymorphic structural recursion |
| `add`, `half` | Narrowing; a nested pattern needing flattening |
| `zip` | Matching a second argument inside the recursion (matcher with closures) |
| `take`, `drop` | Recursion on a number with a list alongside |
| lexicographic `compare` on lists | Nested match on a call's result |
| `isEven` / `isOdd` | A mutual pair |
| `size` on `Tree` (with `List Tree`) | Nested recursion |
| `map`, `foldl` | Higher-order arguments: lift with the supply taken at application (D27). Attempt, and report what is needed |

Do this from two sources, and compare:

1. **`logic def` skeletons** from X1, using the case trees of their matchers (D8).
2. **Existing definitions** from Lean core, at least `List.append`, `List.zip`, `List.take` and `List.foldl`. Try the matchers' case trees, and separately the compiler's proof-erased intermediate form (Q4), still emitting ordinary kernel-checked declarations. Report which source is workable, and what breaks: auxiliary definitions, `brecOn`, implemented-by variants, universe polymorphism.

Sanity checks without any search: on ground arguments, each lifted function's result equals `embed` of the original's (`by decide`, `rfl` or `#guard`); on a `choice` argument, the result is a `choice` with the same ID over the two lifted results (pull-tabbing); on `fail`, `fail`.

### X5. Tier declarations (D20, Q11)

`logic derive f` and `logic rigid f` as syntax that records the tier in an environment extension, with a command to print a function's tier. No lifting behind `logic rigid` yet. Report a proposal for Q11's default, with the cases from X4 where automatic tier 1 lifting failed.

## Out of scope

Until step 2c lands:

- Generated `=:=` and unifiers; normalisation, `probe`, `sem` or anything touching decision maps.
- Generated proofs (monotonicity, adequacy).
- Search, constraint theories, CHR.
- The tier 2 combinator itself, proof-carrying types and indexed families.
- Any change to `KicsLean/`.

## Acceptance criteria

- [ ] `lake build --wfail` succeeds with the `Experiments` library; the existing checks pass, extended as under Rules.
- [ ] X1–X5 each have a result: working code with its checks, or a recorded failing case with the error.
- [ ] Every generated lifted declaration that is claimed to work is structural and axiom-free, confirmed mechanically.
- [ ] `doc/reports/REPORT-3x.md` is written.

## What to report back

Write `doc/reports/REPORT-3x.md` with:

1. **Results table:** for each experiment and each type or function in it: accepted, accepted with a stated workaround, or failed (smallest failing case, error message).
2. **Design findings:** anything in `doc/DESIGN.md` that proved wrong, unworkable or underspecified, with the evidence. This matters most.
3. **Answers to open questions:** Q4 (which source to lift from), Q5 (`SizeOf`), Q11 (default tier), Q13 (skeleton names), and the scoped mechanism for D7.
4. **Choices made:** every decision this brief didn't fix, and why.
5. **Recommendations** for the real generator: its architecture, what it should emit per type and per function, and which Lean internals it depends on and how stable they look.

Don't edit `doc/DESIGN.md`; put proposed changes in the report.
