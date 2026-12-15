# Task brief: KiCS2-for-Lean prototype, step 3y (surface, sharing, names)

14 December 2026 · Timothy Barbour

## Goal and scope

Turn the step 3 experiments into the first version of the real generator, with these changes, in order:

1. Sharing. A lifter that passes the sharing regressions, including curried closures and choices between functions.
2. Surface. `@[logic] def` intercepted on Lean's own declaration syntax, with no reserved word; the tier attributes; `deriving Lifted`.
3. Names. Name resolution through temporary plain-typed stubs, for recursive and mutual definitions, with its cost measured.
4. Recursion shapes. The suspended-sibling case of flattening.

The generator still targets a prelude, not the search. Connecting generated code to `KicsLean`'s search, normalisation and proofs is step 3i, which follows this step and step 2d. Two tasks run in parallel:
- `doc/TASK-2d.md` reworks proofs in `KicsLean/`;
- `doc/TASK-T2.md` adds the tier 2 combinator as new files in `KicsLean/`.

Don't edit anything under `KicsLean/` or `Experiments/`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A negative result reported clearly, with the smallest failing case, is a success.

## Inputs and layout

- **Design:** `doc/DESIGN.md` (14 December).
  - Relevant sections: The transformation adapted to Lean (all of it, especially "Lifting preserves sharing"), and Strictness and termination (the fuel pattern and the two transformations).
  - Relevant decisions: D3, D6, D7, D8, D11, D20, D27. Open questions: Q13, Q16.
- **Earlier work:**
  - `doc/reports/REPORT-3x.md`;
  - `doc/REVIEW-2C-3X.md` section 1;
  - the code in `Experiments/`, which stays as the record of the experiments.
- **Lean:** 4.25.0, core only.
- **Layout:** a new Lake library `Cleap`, in `Cleap/` with root `Cleap.lean`, added to `lakefile.toml`. Code may be copied from `Experiments/`. Keep the module split that `REPORT-3x` section 5 recommends: Surface, Names, Types, CaseTree, Plan, Lift, Shape, Audit. Tests go in `Cleap/Tests/`, and a separate package-local test module for the import-only check (S3).
- **Runtime types:** import `KicsLean.Core` for `ID`, `Supply`, `Decision`, `Constraint` and `NonDet` (REVIEW-2C-3X 1.7), and use nothing else from `KicsLean`. Whatever the generator needs beyond these goes in `Cleap/Prelude.lean`, such as `Supply.site`. If something in `Core` is unsuitable, define a local replacement there and report it, rather than editing `Core`. Generated lifted types live in the user's namespace, as before, so they don't clash with the hand-written `N.L` and the other types `Core` defines. Never `open KicsLean` in `Cleap`, since `Core` also defines `coin`, `free`, `N.L`, `Bool.L` and `Color`; refer to `KicsLean.ID` and the rest qualified. The experiments' `ID.child` and `Supply.site` are missing or different in `Core`.

## Rules

As in `doc/TASK-3x.md`. Metaprogram code may use `partial def`. Generated declarations may not use any of these:
- `sorry`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint`, `@[extern]`;
- `termination_by` or `decreasing_by`;
- well-founded recursion;
- axioms.

Skeletons are `noncomputable` and never executed. The generated-code audit (`#audit_generated`) and the explicit exemption list in `scripts/check-forbidden.sh` carry over to `Cleap/`. `lake build --wfail` must succeed. Expected failures are pinned with `#guard_msgs`.

## Observing answers

Until step 3i, tests observe answers through a small enumerator in `Cleap/Tests/`. It is not generated code, and it must be structural and fuel-bounded. It enumerates call-time choice: walk the lifted term, choose a branch at each choice ID, and take the same branch at every occurrence of an ID. It returns the multiset of ground results. Holes are out of its scope. A test with a hole checks the shape of the term instead (for example, that `narrow` was reached).

## Work

### Y1. Sharing (D27, "Lifting preserves sharing")

Fix the lifter so that every row below holds, then keep the table as regression tests. Numbers and `+` are out of scope (D9), so the sources are shorthand:
- write `0`, `1` as the constructors of the experiments' Peano `N`, and `+` as `add`;
- `coin` is `zero <|> succ zero`;
- give `N` a `Nonempty` instance, so that `failed` elaborates;
- derive `Lifted` for `Prod`.

Test Y1.7 and Y1.8 twice: once with `h` as a `@[logic] def`, and once with `h` let-bound.

| Test | Source | Expected answers |
| --- | --- | --- |
| Y1.1 | `(fun x => add x x) coin` | 0, 2 |
| Y1.2 | `let f := add coin; (f 0, f 0)` | (0, 0), (1, 1) |
| Y1.3 | `let c := coin; let f := fun x => add c x; (f 0, f 0)` | as Y1.2 (REVIEW-2C-3X 1.3) |
| Y1.4 | `let f := fun x => add coin x; (f 0, f 0)` | all four pairs (control) |
| Y1.5 | `(fun x => (x, x)) coin` | equal pairs only |
| Y1.6 | `(fun _ => 1) failed` | 1 |
| Y1.7 | `h := fun x => let y := coin; fun z => add y z`, then `let g := h 0; (g 0, g 0)` | equal pairs only (REVIEW-2C-3X 1.4) |
| Y1.8 | The same `h`: `(h 0 0, h 0 0)` | all four pairs |
| Y1.9 | `let f := (fun x => x) <|> (fun x => succ x); (f 0, f 0)` | (0, 0), (1, 1) |
| Y1.10 | `let f := fun (_ : N) => coin; add (f zero) (f zero)` | 0, 1, 1, 2 (a multiset) |
| Y1.11 | `map (add coin) [0, 0]` | [0, 0], [1, 1] |
| Y1.12 | `map (fun x => add coin x) [0, 0]` | all four lists |

The rules to implement, from the design:
- Never beta-reduce a source redex: `(fun x => b) a` lifts to `let x := a; b`.
- Reduce only administrative lambdas that matcher elaboration introduced, and only when their argument is a variable.
- An under-applied function binds the arguments it has before building its closure.
- One supply per group of lambdas in a definition, for direct, fully applied calls to a known definition.
- A function *value* takes one supply per arrow, `Supply → A.L → Supply → B.L → C.L`, since its type doesn't reveal how its lambdas were grouped. This is what a value passed to `map` or `foldl` needs. Report whether this differs from the design.
- A function value fixes its fuel level where it is created.
- A choice between functions takes its ID when built and is eta-expanded.

**Q16.** At the earliest representation the lifter reads, check whether Lean has already beta-reduced or inlined anything in the bodies of Y1.1–Y1.12. That means the skeleton's pre-definition and its matchers. Report what you find. If it has, find where it happens and whether it can be prevented, for example with an elaboration option or by reading an earlier form. Record each affected case as a failing test pinned by `#guard_msgs`.

### Y2. Surface (D6, D7, D20)

- **`@[logic] def`.** An elaborator registered for Lean's declaration syntax takes declarations marked `logic` before the stock one. Every other declaration passes through untouched, which means throwing `unsupportedSyntax` or the current equivalent. Lean's own `mutual` blocks are taken as a group when every member is marked. A block with only some members marked is rejected with a message. `@[logic]` on `theorem`, `instance`, `abbrev`, `opaque` or `structure` is rejected with a message. Other attributes in the same list are kept and applied to the public lifted declaration: `@[logic, simp]` keeps `simp`. Report any attribute where that is wrong. No public plain-typed declaration is ever created.
- **Tier attributes.**
  - `attribute [logic_narrowing] f` derives the tier 1 lift and records tier 1. A failed derivation records nothing.
  - `attribute [logic_rigid] f` records tier 2. It generates no lift: T2 provides the combinator, and step 3i wires it in.
  - `#logic_tier f` prints the tier.
  - A logic definition is tier 1.
  - An existing definition with no declaration is tier 2. Until 3i, a call to one from a logic body is an error that names the function and says it is tier 2 and has no lift yet. The error must not suggest tier 1 is a default.
  - Changing a recorded tier is refused (D20).
- **Types.** `deriving Lifted` on an `inductive` or `structure`, and `deriving instance Lifted for T₁, T₂`, generate what X3 generated: the lifted type, its `NonDet` instance and `narrow`. Add a structural, computable `embed` (REPORT-3x section 5).
- **Placeholders.** As in X1: the scoped macro rule for `<|>`, and the opaque `Logic.choice`, `Logic.failed` and `Logic.free`.

### Y3. Names through stubs (D6, Q13)

While a logic body is elaborated, every visible logic definition has a temporary plain-typed stub at its public name. Afterwards the environment is restored, and references are renamed to the skeleton. Implement this. Then test:

- recursion, both direct and through a mutual group;
- a logic definition named like a root declaration or alias (`not` in a namespace), and like a plain declaration in the same namespace (REPORT-3x finding 3);
- the same short name at two namespace levels;
- a local variable shadowing a logic definition;
- `open`, qualified names, and a reference across modules;
- partial application.

Messages from a logic body must show the user's names, including termination errors (REPORT-3x finding 4). If stubs work for all of these, drop the restriction that a logic definition may not reuse a name that resolves to a plain declaration. Otherwise keep it for the failing cases and say which.

**Cost.** Measure elaboration time per logic definition with 10, 100 and 1,000 visible logic definitions (the 1,000 case may be dropped if time is short). Report it, and say whether it needs a remedy, such as stubbing only the names that occur in the body.

### Y4. The suspended-sibling case (D3)

Implement the flattening rule as the design states it. A nested pattern becomes a mutual auxiliary only if every recursive call below it is on its own sub-fields. A recursive call on a sibling is passed to the auxiliary as a suspended argument built in the caller. Every other inner match becomes a fuel-indexed matcher with closure branches. Test on:
- `half`;
- `List.unzip`;
- the tree function of REVIEW-2C-3X 1.5, renamed `mixed`, since `example` is a keyword;
- a variant of `mixed` whose sibling call sits inside a `match` scrutinee.

Each must be accepted as structural, axiom-free and agreeing with `embed` of the original on ground arguments.

### Y5. Regression of the experiments

Every function and type that X3 and X4 accepted must be generated again through the new surface (`@[logic] def`, `logic_narrowing`, `deriving Lifted`), with the same sanity checks. For each one, either it passes the audit, or the report names it with its error.

## Tests

The sharing table (Y1), the name cases (Y3), the recursion shapes (Y4) and the regression (Y5), plus:

| Test | Check | Expected |
| --- | --- | --- |
| S1 | `def logic := 1`, `fun logic => logic`, and a structure field named `logic`, in a module that imports `Cleap` | accepted, unchanged meaning |
| S2 | `<|>` on `Option` outside logic definitions; `(0 <|> 1 : Nat)` outside | unchanged; still an error |
| S3 | Import-only compatibility: a module of ordinary Lean, with defs, structures, a mutual block, `where` clauses and attributes such as `@[simp]` and `@[inline]`, builds identically with and without `import Cleap`. Compare `#print` output pinned with `#guard_msgs`; declaration hashes are optional. | identical |
| S4 | `@[logic] theorem`, a partly marked `mutual`, and a second tier declaration | rejected with a message |
| S5 | `@[logic, simp] def` | the lifted declaration carries `simp`, or the report says why it can't |

## Acceptance criteria

- [ ] `lake build --wfail` succeeds with the `Cleap` library, and all existing checks pass, extended to `Cleap/`.
- [ ] Y1.1–Y1.12 pass, and Q16 is answered.
- [ ] `@[logic] def` works with no reserved word; S1–S5 pass.
- [ ] Name resolution through stubs passes every Y3 case, or each failing case is pinned and explained; the cost is measured.
- [ ] Y4's four functions are accepted as structural.
- [ ] Y5: every X3/X4 item regenerated, or listed with its error.
- [ ] Every generated declaration claimed to work is structural and axiom-free, confirmed mechanically.
- [ ] `doc/reports/REPORT-3y.md` is written.

## Out of scope

- Connecting to `KicsLean`'s search, `Normalize`, `=:=`, `sem`, and generated proofs (step 3i).
- The tier 2 combinator (T2).
- Numbers and literals (D9): `List.length` and other `OfNat`-based definitions may stay failing.
- Proof-carrying types, indexed families, theories, CHR.

## What to report back

Write `doc/reports/REPORT-3y.md` with:

1. **Results table:** each test and each item, with one of: passed, passed with a stated workaround, or failed (smallest failing case and error).
2. **Design findings:** anything in `doc/DESIGN.md` that proved wrong, unworkable or underspecified, with the evidence. This matters most. In particular, whether the sharing rules are complete, and whether the declaration-elaborator approach is robust. Report what it depends on in Lean's internals, and how stable those look.
3. **Answers:** Q13 (complete), Q16, and the cost of stubs.
4. **Choices made:** every decision this brief didn't fix, and why.
5. **Recommendations for step 3i:** what the generator must emit to connect to the real runtime, and what it needs from `KicsLean` that isn't in `Core`. Say exactly how the generated `narrow` agrees with `KicsLean`'s hand-written `*.L.narrow`, including argument holes as `ID.arg`.

Don't edit `doc/DESIGN.md`; put proposed changes in the report.
