# Report: KiCS2-for-Lean prototype, steps 1–2

Dec 13, 2026. Brief: `doc/TASK.md`. Design: `doc/DESIGN.md` (not edited; proposed changes are below).

Code: `KicsLean/Core.lean` (IDs, supply, lifted types, `NonDet`), `KicsLean/Lifted.lean` (lifted functions), `KicsLean/Search.lean` (`eval`, `answers`, search), `KicsLean/Proofs.lean`, `KicsLean/Tests.lean`, `Bench.lean` (M1, M2), `scripts/bench-m2.sh`. Build and checks are described in `doc/CHECKS.md`.

## 1. Status

| Acceptance criterion | Status | Evidence |
| --- | --- | --- |
| `lake build` succeeds on Lean 4.25.0, T1–T8 pass in the build | Met | `lake build --wfail`: no errors, no warnings. All tests are `#guard`s in `Tests.lean`. |
| No `sorry`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint`, `@[extern]` | Met | `scripts/check-forbidden.sh` (grep, comments included) and audit rules R1–R4, R7 (`lake test`). |
| Every lifted definition structural, no `termination_by`/`decreasing_by`, no axioms | Met | Audit R6 (no `WellFounded.fix` anywhere in the package, search and bench included) and R8 (no axioms in any definition of `Core` and `Lifted`). `rfl` proofs in `Tests.lean` show kernel reduction. |
| Theorems 1, 2, 3 proved; theorem 4 for `add` and `double`; axioms ⊆ {propext, Quot.sound, Classical.choice} | Met | `searchAt_sound`, `searchAt_answers`, `search_sound`, `N.L.eval_mono`, `Bool.L.eval_mono`, `add_fuel_mono`, `double_fuel_mono`. The most any theorem uses is `propext`. |
| T1–T4 give exactly the results in the table | Met | Same answers and flags at every fuel listed, first time. |
| M1 and M2 run and recorded | Met | Section 4. |
| `REPORT.md` written | Met | This file. |

Beyond the minimum: theorem 4 is proved for all six functions (and `ensure`), in a stronger form that composes, and for a whole T4-shaped program. Theorem 5 is false as stated; a formal counterexample is in `Proofs.lean` (finding F1).

## 2. Design findings

Ordered by importance.

**F1. Theorem 5 (exhaustiveness) is false with open answers (B12).** The program `free` is searched exhaustively and reports one answer, the open hole `_`. But `eval [(_, ctor 0)] free = value 0`, and `0` is not among the answers. Evidence: `theorem5_counterexample` in `Proofs.lean`, proved by `decide`. The statement needs "every such `v` is an instance of some reported answer", where instance means: the answer's map is contained in `D` up to canonical IDs, and `v` is the answer with its open holes resolved through `D`. The same correction applies to D12's reading of `exhaustive`. Not proved in this milestone.

**F2. Theorem 4 as stated (same argument at both fuels) does not compose.** The denotation `answers P` takes a union over fuel, which is sound only if `P n s ⊑ P m s` for the whole program. A program feeds one lifted function's result into another (`isZeroSum` feeds `add` into its matcher; T4 feeds `add` into `=:=` into `ensure`), so each function needs monotonicity in fuel *and in every lifted argument*: `n ≤ m → x ⊑ x' → f n x ⊑ f m x'`. All lemmas are proved in that form, and they compose: `guardedDouble_mono` proves it for the T4 program with any target, and `guardedDouble_eval_stable` turns it into "an answer at fuel `n` is an answer at every larger fuel". Proposed for D22: generate the argument-monotone form.

**F3. `=:=` needs no fuel at all, not only when one side is ground (B8).** Holes are bound, never expanded, so unification recurses only on the two terms. `N.L.unify` and `Bool.L.unify` take no fuel; `unify_mono` is monotone in both arguments.

**F4. B6 read literally is incomplete with aliases.** Comparing per ID, `x =:= y; x =:= 1` fails: the second bind `(x, ctor 1)` disagrees with `(x, alias y)`. Implemented instead (`Search.lean`, `canon`, `addBind`): bindings are stored at canonical IDs; `canon` follows aliases at every prefix of a path, so the argument holes of an aliased variable are aliased too (B4 makes this well-defined); an alias is only added between distinct canonical IDs, one of them undecided, so chains are acyclic. Tests X1 and X2 pass. Remaining gap: aliasing two variables that are both already decided is treated as a disagreement. Merging them needs their arities, which the untyped map does not have. This loses answers but never adds wrong ones. D10's union–find needs that arity, so the generator should emit it per type, or `=:=` should compare the resolved terms instead.

**F5. Guard IDs need no "already asserted" set for `bind` constraints (B7).** Rechecking a `bind` against a map that already contains it is a no-op, so `eval` checks every guard against `D` and keeps no set of asserted IDs. That keeps `eval` a function of `D` and the term alone, which simplifies every proof. The set is needed only for `atom` constraints (step 5), where a multiset store would count an atom twice.

**F6. `eval` must require a guard's bindings to be present in `D`, not only consistent with it.** Otherwise `answers` would include values whose constraints were never enforced. With presence required, a missing binding is an undecided ID, so `eval` returns `need i` (B11 unchanged). The search needs to tell "missing binding" apart from "undecided choice", because it adds the binding rather than branching on it. So the search uses `probe`, which is `eval` with one more outcome, `assume i bs`. `eval` is defined as `probe` with that outcome turned into `need i`.

**F7. Resolving a decided hole is not structural on the term (B5).** `hole i` decided as `succ` becomes `succ (hole (0 :: i))`, which is not a subterm. `N.L.resolve` takes fuel `|D| + 1`, which is enough because each step consumes a distinct map entry unless the binding is cyclic. Running out means a cyclic binding (finding F8) and fails.

**F8. No occurs check: `x =:= succ x` gives a cyclic binding.** `(x, ctor 1), (0 :: x, alias x)`. Resolution runs out of fuel and the answer fails (test X3). That matches what an occurs check would give, but only by accident of the fuel bound. The check belongs in `N.L.bindHole`, case `hole j`.

**F9. `search k` keeps running rounds after an exhaustive one.** By F2, an exhaustive round already holds every answer of every later round, up to instance (F1). M1 shows the waste: for `add x y =:= 10` the round at fuel 16 is exhaustive, and rounds 32 and 64 more than double the total cost (ratio 4.7 instead of 2.7). Proposed: stop at the first exhaustive round. Kept to B13 here, because the justification is the corrected theorem 5.

**F10. `Thunk` children are not structural (Q6, D4).** Recursion through `l.get` for `l : Thunk T` is compiled by well-founded recursion on Lean 4.25.0 (tested: it uses `WellFounded.fix` and depends on `propext` and `Quot.sound`). So `Thunk` in the core would break L3/L9 unless every function carried a separate structural budget, which the M2 copy has to do. Combined with M2's numbers, this settles Q6 for `Unit → T`.

**F11. Smaller points.**
- Polymorphic lifted code needs `[NonDet α]`: narrowing a `List.L α` hole builds a hole of the element type (`append.L`), and evaluating one needs `[Normalize α]`. The generator must add these instance arguments.
- `guard (c); x` needs a lifted `&>`, which is not in the brief's list. It is `ensure.L`, generic over `[NonDet α]`.
- Constructor order is the decision index (B5), so `Bool.L` lists `false` before `true`, as `Bool` does.
- String functions in Lean core depend on `propext`, so display code can't live in `Core`/`Lifted` under the "no axioms" rule. It is in `Search.lean`.
- `show` is a keyword, so a generated `f.show` would fail. Avoid keyword names when generating.

## 3. Choices made

| Choice | Why |
| --- | --- |
| Search is breadth-first over decision maps. Each node runs `probe D t` from the root of the fixed-fuel tree: two children on `need i`, one child (`D` plus the bindings) on `assume`. | Soundness becomes nearly immediate: an answer is reported only when `eval` itself produced it. The cost is a re-walk per node (factor ≈ tree depth × map size). B10 says performance is not a goal. A zipper-based walker would avoid the re-walk; see recommendations. |
| `Probe` (internal) has `assume i bs` in addition to B11's four outcomes; `Outcome` is exactly B11. | F6. |
| `=:=` collects all bindings found along one path and emits one `guard g (bind bs) true`, with `g` from the call-site supply. No guard if there are no bindings. | One guard ID per call can't then carry two different constraints on one path. |
| `=:=` returns `Bool.L` (`true` or fail), used through `ensure`. | Matches Curry's `=:=`. |
| `ensure.L` (`&>`) is a lifted function with fuel. | Its `Bool.L` argument can be a hole. |
| `canon` takes a fast path when the map has no alias. | Same result; cut M1 times about 17×. |
| `rounds k`: 1, 2, 4, … ≤ `k`, then `k` itself if it is not a power of two; `[0]` for `k = 0`. | `search k` is then never less complete than `searchAt k`. |
| Deduplication across rounds compares decision maps as sets. | Insertion order could in principle differ between rounds; T8 checks the result. |
| The flag of `search` is the flag of its last round. | The last round has the most fuel. |
| Node budget per round: 1,000,000. Exhausting it sets `cut` (B14). | Never reached in the tests or measurements. |
| An `atom` constraint fails. | Never produced (B6); failing is the safe default. |
| `eval` on `List.L` evaluates head before tail and returns the first non-value. | Deterministic. A `cut` in the head may hide a `fail` in the tail, which makes the flag conservative, never wrong. |
| Lifted functions are named `f.L`, with body `f.G`; matchers are `f.M`. | Mirrors the design's `f.L`. |

## 4. Measurements

All on the session's machine (shared cloud container, few cores). Times are wall-clock milliseconds and are indicative only. Reproduce with `lake exe bench m1` and `scripts/bench-m2.sh`.

### Fuel thresholds for T5 and T6

| Test | Result by fuel |
| --- | --- |
| T5b `guard (half x =:= 1); x` | 0–2: no answer, `cut`; 3: `2`, `cut`; from 4: `2, 3`, `exhaustive` |
| T6 `guard (isZeroSum x y =:= true); x` | 0: no answer, `cut`; from 1: `0`, `exhaustive` |

### M1: round growth (Q2)

"Tree nodes" counts every node of `P k s₀` with both children of every choice forced. "Nodes" are search nodes (one `probe` each). The ratio is the total over all rounds of `search k` divided by one `searchAt k`.

**T3, `add free coin`**

| k | tree nodes | `searchAt k` nodes | answers | flag | `search k` nodes | ratio | ms `searchAt` | ms `search` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 9 | 7 | 2 | cut | 7 | 1.00 | 0.01 | 0.00 |
| 4 | 27 | 19 | 8 | cut | 37 | 1.95 | 0.02 | 0.02 |
| 16 | 99 | 67 | 32 | cut | 139 | 2.07 | 0.34 | 0.65 |
| 64 | 387 | 259 | 128 | cut | 529 | 2.04 | 41.2 | 51.9 |

**`let x, y := free; guard (add x y =:= 10); x`**

| k | tree nodes | `searchAt k` nodes | answers | flag | `search k` nodes | ratio |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 6 | 6 | 1 | cut | 6 | 1.00 |
| 4 | 15 | 15 | 4 | cut | 30 | 2.00 |
| 8 | 27 | 27 | 8 | cut | 57 | 2.11 |
| 16 | 34 | 34 | 11 | exhaustive | 91 | 2.68 |
| 32 | 34 | 34 | 11 | exhaustive | 125 | 3.68 |
| 64 | 34 | 34 | 11 | exhaustive | 159 | 4.68 |

**Extra: `add (add x y) z`, unconstrained (two call chains)**

| k | tree nodes | `searchAt k` nodes | answers | `search k` nodes | ratio | ms `searchAt` |
| --- | --- | --- | --- | --- | --- | --- |
| 4 | 71 | 51 | 16 | 79 | 1.55 | 0.13 |
| 8 | 235 | 163 | 64 | 242 | 1.48 | 1.07 |
| 16 | 851 | 579 | 256 | 821 | 1.42 | 12.0 |
| 32 | 3235 | 2179 | 1024 | 3000 | 1.38 | 194.5 |

Per-round detail of `search 64` (fuel, nodes, new answers):
- T3: (1, 7, 2), (2, 11, 2), (4, 19, 4), (8, 35, 8), (16, 67, 16), (32, 131, 32), (64, 259, 64)
- `add x y =:= 10`: (1, 6, 1), (2, 9, 1), (4, 15, 2), (8, 27, 4), (16, 34, 3), (32, 34, 0), (64, 34, 0)

What this says about Q2:
- **Round size grows polynomially in fuel. The degree is the number of independent call chains**, not exponentially. One chain (T3) grows linearly. With `add (add x y) z`, `y` is narrowed by the outer `add` with a full budget whatever `x` used, so the round has k² answers, against about k²/2 if fuel bounded whole paths. This is D3's "fuel bounds call chains, not paths" made concrete: a constant factor per extra chain, not a blow-up, in these examples.
- **Iterative deepening costs at most about 2× while answers keep growing**, and less (1.4×) when rounds grow faster.
- **Once the space is finite, later rounds are pure waste** (F9).
- **Time per node grows with depth and map size**, because each node re-walks the tree and looks up a list map (T3 at 64: 0.16 ms per node). This is the cost of the restart search and of B10's association lists, not of fuel.

### M2: `Unit → T` against `Thunk T` (Q6)

Query: `double (double (double c))`, where `c` is a chain of `k` coins (`coin + (coin + … )`, one ID each), so every choice child of `c` is forced by several consumers. `core` is the real core. `susp` and `thunk` are copies of the needed part of the core that differ only in the suspension; both carry the same depth budget (finding F10). Each run is in its own process; memory is peak RSS (VmHWM).

| k | answers | search nodes | ms core | ms susp | ms thunk | peak kB core | peak kB susp | peak kB thunk |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 4 | 16 | 31 | 0.11 | 0.10 | 0.20 | 10412 | 10580 | 10404 |
| 6 | 64 | 127 | 0.85 | 0.70 | 2.02 | 10424 | 10484 | 12552 |
| 8 | 256 | 511 | 5.96 | 4.92 | 12.5 | 10364 | 10452 | 12484 |
| 10 | 1024 | 2047 | 38.3 | 31.8 | 82.2 | 12416 | 12464 | 18660 |
| 12 | 4096 | 8191 | 227 | 226 | 548 | 14480 | 14632 | 45184 |
| 14 | 16384 | 32767 | 1371 | 1100 | 3211 | 28900 | 28924 | 170004 |

`Thunk` is 2.4–2.9× slower here and its peak memory grows about 6× at k = 14, because forced subtrees stay alive, as D4 predicted. This holds even though the restart search re-forces the same tree at every node, which is the case most favourable to memoisation. With F10, Q6 is answered: keep `Susp := Unit → T`.

## 5. Proofs

| Theorem | Lean name | Difficulty |
| --- | --- | --- |
| 1. Soundness per round | `searchAt_sound`, `searchAt_answers` | Easy, by an invariant over `bfs`, because answers come straight from `probe` (section 3). |
| 2. Soundness across rounds | `search_sound` | Easy: an invariant over the rounds. |
| 3. `eval` monotone in `⊑` | `N.L.eval_mono`, `Bool.L.eval_mono` | Easy once stated as "`probe D t = cut` or `probe D t' = probe D t`", by induction on `⊑`. `⊑` is an inductive relation with `cut` below everything, congruent on constructors and pointwise on suspensions; reflexive (`Approx.refl`) and transitive (`N.L.Approx.trans`). |
| 4. Fuel monotonicity | `add_fuel_mono`, `double_fuel_mono`; also `not_mono`, `half_mono`, `isZeroSum_mono`, `ensure_mono`, `unify_mono`, `guardedDouble_mono` | Mechanical. One lemma per body `f.G` ("continuations pointwise `⊑` and arguments `⊑` give results `⊑`", by induction on `⊑` of the matched argument), then induction on fuel. The mutual `half`/`half₂` is proved as one conjunction. `unify` needs a nested induction whose hypothesis is quantified over the inner argument. |
| 5. Exhaustiveness | `theorem5_counterexample` | False as stated (F1). The corrected form was not attempted. |

No definition had to change to become provable. Two choices made the proofs short: `eval` keeps no state besides `D` (F5), and the search reuses `eval` (section 3). Search soundness, `N.L.eval_mono` and `guardedDouble_eval_stable` use `propext` (through `simp`); all the others use no axioms.

## 6. Recommendations for step 3

1. **Generate exactly the shape written here.** For each function or mutual group: a body `f.G` that takes one continuation per function in the group, a fuel wrapper `f.L` (`0 ↦ cutK`, `n + 1 ↦ f.L n`), and a fuel-indexed matcher per non-argument scrutinee. Flatten nested patterns into mutual auxiliaries. All of this was accepted as structural without help.
2. **Generate the monotonicity proof with each function, in the argument-monotone form (F2).** The proofs are uniform: one line per constructor of `⊑`, with `narrow_mono` for holes. They can be emitted as fixed tactic scripts. Also generate `Approx`, `Approx.refl` and `probe_approx` per lifted type.
3. **Generate `=:=` per type from its constructors**: `bindHole` (constructor `k` ↦ `(i, ctor k)`, then argument `j` with ID `j :: i`) and one helper per constructor with arguments. Emit per-type arity so the search can merge two decided aliased variables (F4), and place the occurs check in `bindHole` (F8).
4. **Add instance arguments `[NonDet α]` and `[Normalize α]`** for polymorphic types, and generate `NonDet`, `Normalize` (`probe`, `resolve`) and `narrow` per type.
5. **Library additions**: `ensure` (`&>`) and the `Probe`/`Outcome` split.
6. **Before step 5**, replace the restart search with one that keeps a zipper (a continuation) per node, and prove it equal to the restart search, so the soundness proof carries over. Replace the list map with a persistent hash map with path hashes (D11). Stop `search` at the first exhaustive round once the corrected theorem 5 is proved (F1, F9).
7. **Avoid keyword names** for generated declarations (`show`, …).

## Proposed changes to DESIGN.md

- Meaning / D22: fuel-monotonicity lemmas in the argument-monotone form (F2).
- Supply and IDs / Search: guard IDs are needed for atoms only; `bind` guards are idempotent (F5). Unification needs per-type arity, and an occurs check (F4, F8).
- Search / D12: the completeness flag's meaning with open answers is "every answer is an instance of a reported one" (F1). Stop at the first exhaustive round (F9).
- D4 / Q6: settled for `Unit → T` (M2, F10).
- B8 in the brief: `=:=` needs no fuel at all (F3).
