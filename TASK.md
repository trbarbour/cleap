# Task brief: KiCS2-for-Lean prototype, steps 1–2

Dec 13, 2026 · @Timothy Barbour

## Goal and scope

Build prototype steps 1 and 2 of the design "Logic programming for Lean 4 via the KiCS2 transformation": a hand-lifted core and its search, in plain Lean 4, with search soundness proved and four regression tests passing. The milestone checks the core of the design before any metaprogramming is written.

Everything is written by hand: no macros, no elaborators, no `MetaM`. Where the design and this brief disagree, follow this brief and record the disagreement in the report. Where neither decides something, choose, keep the choice small and reversible, and record it.

## Inputs and environment

- **Design document:** `DESIGN.md`, a Markdown export of the design doc, in the repository root. Relevant sections: Meaning, Strictness and termination, The transformation adapted to Lean (Lifted types, Lifted functions, Supply and IDs, Search), and decisions D1–D4, D10–D12, D22, D23, D27.
- **Lean:** 4.25.0, pinned in `lean-toolchain`. No Mathlib and no other dependencies; Lean core only.
- **Layout:** a Lake package `KicsLean` with modules `KicsLean/Core.lean` (IDs, supply, lifted types), `KicsLean/Lifted.lean` (lifted functions), `KicsLean/Search.lean` (denotation and search), `KicsLean/Proofs.lean`, `KicsLean/Tests.lean`, and an executable `bench` for the measurements.
- **Build:** `lake build` must succeed with no errors and no warnings about `sorry`.

## Decisions fixed for this milestone

The design leaves these open. They are fixed here so that the tests have definite answers; each may be revisited after the milestone.

| # | Question | Decision |
| --- | --- | --- |
| B1 | `Susp` representation | `abbrev Susp (α : Type) := Unit → α`. An abbreviation keeps recursion through `l ()` structural. Thunk is only measured (M2). |
| B2 | ID representation | `Path := List Nat`, built by consing, so extending a path is O(1) and prefixes are shared. `ID := prog (p : Path)`; the solver namespace is not needed yet. No cached hash yet. |
| B3 | Supply discipline | A supply is a path. `split s = (0 :: s, 1 :: s)`. An ID is taken from a supply only when that supply will never be split again. To take an ID and continue, split first and use one half as the ID. |
| B4 | Variable subtrees | A logic variable with ID `p` records its constructor decision at `p`. Its `k`-th argument hole has ID `k :: p`. Because `p` is never split again (B3), its subtree is its own. |
| B5 | Decisions | `Decision := ctor (index : Nat) \| alias (j : ID)`. A binary `choice` reads `ctor 0` as left and `ctor 1` as right. All three types in this milestone have two constructors, so narrowing `hole i` produces a `choice` node with the hole's own ID `i`, and one decision serves both the choice and the variable. `eval` resolves a decided hole by building constructor `k` with argument holes `0 :: p`, `1 :: p`, … (B4). Types with more constructors are deferred. |
| B6 | Constraints | `Constraint := bind (bs : List (ID × Decision)) \| atom (a : Unit)`; `atom` is a stub and never produced. `=:=` produces `bind`. A `bind` that disagrees with a decision already in the map fails the branch; otherwise it extends the map. |
| B7 | Guard IDs | A guard's ID is an ID taken from the supply at the `=:=` call site (B3). A guard ID already asserted on the path is skipped. |
| B8 | `=:=` | Compares spine-first and fails at the first mismatch. A hole against a constructor term binds the hole's `ctor` decision and recursively its argument holes (B4). Hole against hole is `alias`. No occurs check in this milestone; note where one would be needed. `=:=` needs no fuel when one side is ground. |
| B9 | Fuel 0 | As in the design's code: at fuel 0 a hole still expands once, and its children are `cut`. The test thresholds depend on this. |
| B10 | Decision map | `DecisionMap := List (ID × Decision)` with a lookup function, for easy proofs. Performance is not a goal. |
| B11 | Outcome of evaluation | `Outcome α := value (v : α) \| fail \| cut \| need (i : ID)`. |
| B12 | Answers | An answer is a lifted value normalised through the decision map. Holes still undecided are kept and shown as `_p` (partial answers are allowed). An answer containing `cut` is not reported; it makes the flag `cut`. Answers from distinct decision paths are reported separately, so duplicates appear (a multiset). |
| B13 | Rounds | `searchAt n t` searches at a single fuel level `n`. `search k t` runs rounds at fuel 1, 2, 4, … up to `k` and reports each answer once, deduplicated by decision path. |
| B14 | Breadth-first search | Recursion over the queue is structural on an explicit node budget. An exhausted node budget sets the flag to `cut`. |
| B15 | Completeness flag | `exhaustive \| cut`. `undecided` exists in the type but cannot occur yet. |

## Step 1: the hand-lifted core

Write by hand what the transformation will later generate, for three small types and six functions.

**Lifted types.** `Bool.L`, a Peano `N.L` (`zero`, `succ`) and `List.L α`, each with the original constructors plus the five from the design:

```lean
inductive N.L where
  | zero
  | succ (n : N.L)
  | choice (i : ID) (l r : Susp N.L)
  | fail
  | hole (i : ID)
  | guard (g : ID) (c : Constraint) (x : N.L)
  | cut
```

`List.L` is included to show that polymorphic lifted types work; it needs no tests of its own beyond compiling and one structural function (`append`).

**`NonDet` class** providing `choice`, `fail`, `hole`, `guard` and `cut`, with instances for the three types.

**Lifted functions**, in the fuel style of the design (D3): fuel is the outer structural recursion, each level receives the next level for the `hole` case and the current level of every lifted function it calls, and every `match` has alternatives for all five extra constructors.

| Function | Original meaning | Purpose |
| --- | --- | --- |
| `not` | Boolean negation | Smallest case |
| `add` | Peano addition, recursion on the first argument | Basic narrowing |
| `double` | `double x = add x x`, `x` shared | Call-time choice |
| `half` | `half 0 = 0`, `half 1 = 0`, `half (n + 2) = succ (half n)` | Nested pattern, flattened into `half` and an auxiliary `half₂` |
| `isZeroSum` | `match add x y with \| zero => true \| succ _ => false` | A match on a non-argument scrutinee, through its own fuel-indexed matcher |
| `unify` (`=:=`) | Equality as a constraint, on `N.L` and `Bool.L` | Produces `guard` with `bind` (B6–B8) |

**Primitives:** `coin s := choice (id s) zero (succ zero)` and `free s := hole (id s)`, following B3.

**Checks for step 1:** every definition is accepted as structural (no `termination_by`, no `decreasing_by`, no well-founded fallback), and `#print axioms` reports no axioms for any lifted definition.

## Step 2: denotation, search and proofs

A program here is a function `P : Nat → Supply → T.L` from fuel and supply to a lifted value. At a fixed fuel the value is a finite tree, so everything below is ordinary structural recursion on that tree.

**Denotation.**

- `eval : DecisionMap → T.L → Outcome T.L` follows choices and holes through the map, checks each `guard`'s `bind` against it, and normalises the value: the result contains no `choice`, `guard` or `cut`. An undecided ID gives `need i`; a disagreeing `bind` gives `fail`.
- `answers P : T.L → Prop` holds for `v` when there are a fuel `n` and a map `D` with `eval D (P n s₀) = value v`, for the root supply `s₀`.

**Search.** `searchAt n P` explores the tree of `P n s₀` breadth-first. On `need i` it branches with `ctor 0` and `ctor 1` for `i`; holes reach the search as choice nodes with their own ID (B5). On a `guard` it adds the guard's `bind` to the map, or fails the branch if it disagrees. It returns a list of answers, each with the decision map that produced it, and the flag (B12–B15). `search k P` runs the rounds of B13.

**Theorems to prove**, all without `sorry`:

1. **Search soundness, per round:** every `(v, D)` returned by `searchAt n P` satisfies `eval D (P n s₀) = value v`. Hence `answers P v`.
2. **Search soundness across rounds:** every answer `search k P` reports satisfies `answers P v`.
3. **Approximation order:** define `⊑` on lifted values, with `cut` below everything, congruent on constructors, and pointwise on suspended children. Prove that `eval` is monotone in it: `t ⊑ t'` and `eval D t = value v` imply `eval D t' = value v`.
4. **Fuel monotonicity for `add` and `double`:** `n ≤ m` implies `f n x ⊑ f m x`. For the other functions, state the lemma and prove it if the pattern carries over; otherwise report why not.
5. **Exhaustiveness:** if `searchAt n P` returns flag `exhaustive`, then every `v` with `eval D (P n s₀) = value v` for some `D` is among the answers. Prove it if time allows; it is the property that makes "no answer" meaningful.

## Tests and measurements

T1–T4 are the design's regression tests, with expected results confirmed by the reviewer's own prototype. T5–T7 cover the step 1 functions; their fuel thresholds are not known in advance and should be reported. Write each test as a `#guard` (or `example … := by decide`) in `Tests.lean`, so `lake build` fails if one breaks. Numbers are Peano values of `N.L`.

| Test | Query | Fuel | Expected answers | Expected flag |
| --- | --- | --- | --- | --- |
| T1 | `double coin` | any `n` | 0, 2 | exhaustive |
| T2 | `add coin coin` (two separate coins) | any `n` | 0, 1, 1, 2 | exhaustive |
| T3 | `add free coin` (the ID-collision regression) | `searchAt 3` | 0, 1, 1, 2, 2, 3 | cut |
| T4 | `let x := free; guard (add x x =:= 4); x` | `searchAt n`, n = 0–2 | none | cut |
| T4 | same | n = 3–4 | 2 | cut |
| T4 | same | n ≥ 5 | 2 | exhaustive |
| T5 | `half coin` | any `n` | 0, 0 | exhaustive |
| T5 | `let x := free; guard (half x =:= 1); x` | enough fuel | 2, 3 | exhaustive (report from which `n`) |
| T6 | `let x := free; let y := free; guard (isZeroSum x y =:= true); x` | enough fuel | 0 | exhaustive (report from which `n`) |
| T7 | `not (choice i true false)`, written with `choice` directly | any `n` | false, true | exhaustive |
| T8 | `search 8` on T3 | rounds 1, 2, 4, 8 | each answer of `searchAt 8` exactly once | cut |

If an expected result in T1–T4 is not obtained, stop and report: these were confirmed independently, so a mismatch most likely means the implementation departs from B1–B15.

**Measurements**, run by the `bench` executable:

- **M1, round growth (Q2).** For T3 and for `let x := free; let y := free; guard (add x y =:= 10); x`, record the number of tree nodes visited per round of `search k` for k up to 64, and the total compared with a single `searchAt k`.
- **M2, suspension (Q6).** Replace `Susp` by `Thunk` in a copy of the core and compare running time on a query where one `choice` child is forced by several consumers, for example `double (double (double c))` with `c` a chain of coins. Report time, and memory if it can be measured simply.

## Acceptance criteria

The milestone is done when all of these hold:

- [ ] `lake build` succeeds on Lean 4.25.0, with tests T1–T8 passing as part of the build.
- [ ] No `sorry`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint` or `@[extern]` anywhere (checked with `grep`).
- [ ] Every lifted definition is structural: no `termination_by` or `decreasing_by`, and `#print axioms` reports no axioms for it.
- [ ] Theorems 1, 2 and 3 of step 2 are proved, and theorem 4 for `add` and `double`. Their `#print axioms` lists at most `propext`, `Quot.sound` and `Classical.choice`.
- [ ] T1–T4 give exactly the results in the table.
- [ ] M1 and M2 have been run and recorded.
- [ ] `REPORT.md` is written (see below).

## Out of scope

These belong to later prototype steps. Leave them out even if they look easy, so that the milestone tests the core alone.

- Metaprogramming of any kind: `logic def`, placeholders, skeletons, generated types or theorems (step 3).
- Lifting existing Lean definitions, the tier 2 combinator, proof-carrying types (step 4).
- Constraint theories, `atom` constraints, `Step`, `checkStep`, native numbers (step 5).
- CHR (step 6), encapsulated search and parallel search (step 7).
- Higher-order functions and the supply-at-application rule (D27).
- Adequacy theorems (D22): they need the plain originals that step 3 produces.
- Performance work beyond what M1 and M2 need, including hashed paths.

## What to report back

Write `REPORT.md` in the repository root with:

1. **Status:** each acceptance criterion, met or not.
2. **Design findings:** anything in `DESIGN.md` or in B1–B15 that proved wrong, unworkable or underspecified, with the evidence (Lean error, counterexample, failing test). This matters more than anything else in the report.
3. **Choices made:** every decision taken that this brief didn't fix, and why.
4. **Measurements:** M1 and M2 results, as tables, plus the fuel thresholds for T5 and T6.
5. **Proofs:** which proved easily, which needed changes to definitions to become provable, and which (if any) were left out and why.
6. **Recommendations** for step 3, the first metaprogramming step, based on what writing the code by hand revealed.

Don't edit `DESIGN.md`; put proposed changes in the report.
