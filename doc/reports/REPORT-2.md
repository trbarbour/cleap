# Report: KiCS2-for-Lean prototype, step 2b (corrections from review)

14 December 2026 · brief: `doc/TASK-2.md`

## 1. Status

| Acceptance criterion | Status |
| --- | --- |
| `lake build --wfail` succeeds; all new tests and T1–T8 pass as part of the build | **Met.** The new tests are `#guard`s in `KicsLean/Tests.lean`. `lake test` (audit) and `scripts/test-checks.sh` also pass. |
| No `sorry`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint`, `@[extern]` | **Met** (`scripts/check-forbidden.sh`, audit R1–R7). |
| Every lifted definition structural and axiom-free (R6, R8) | **Met.** The new map operations (`occursF`, `addAliasF`) are structural on fuel. |
| Theorems E and A proved; existing theorems still hold; U stated, and proved or covered by U11 | **Partly met.** A: proved for `add` and `not`. E: the search side is proved, and it is what justifies the early stop. The denotational side, over every map, is stated (`TheoremE`) but not proved: it is false over arbitrary maps (formal counterexample), and over the maps the search can build it needs most of theorem U (finding 2). Theorems 1–4 still hold, adapted. U: stated (`Reference.UnifySpec`), not proved, covered by U11 (about 29,500 comparisons). |
| M3 recorded | **Met** (section 5). |
| `REPORT-2.md` written | This file. |

## 2. Design findings

**1. C1 does not work as written: narrowing does not create the decision, the search does.** A hole is narrowed into `choice i l r`, and the decision `(i, ctor k a)` is created later by the search, when it decides that choice. A per-type table in `probe` cannot supply the arity either, because the choice node lives at the *result* type of the narrowing function, not the hole's type: `isZeroSum` narrows an `N.L` hole into a `Bool.L` choice, and `=:=` pull-tabs `N.L` choices into `Bool.L`. What works, and is implemented: every `choice` carries the arities of its two branches' constructors (`choice (i : ID) (ar : Arities) (l r)`). Narrowing fills them in, pull-tabbing copies them, the probe reports them with `need i ar`, and the search records them. A choice that is not a narrowing (`coin`) carries `(0, 0)`. This replaces the per-type arity table that D10 mentions, at the cost of one field on every `choice`. Evidence: U2, where `x` is decided by narrowing and then merged with `y`, which was bound by `=:=`.

**2. Theorem E over every map is false. Over built maps it needs theorem U.** `theoremE_arbitrary_map_counterexample` (in `Proofs.lean`, by `decide`): `let x := free; guard (x =:= succ x); 1` is exhaustive with no answers at every fuel, yet the cyclic map `[(0 :: x, alias x), (x, ctor 1 1)]` evaluates it to `1`. A decision map is just a list, and nothing stops a list from holding a binding that no `addBind` would produce. So `D` must range over maps built by `addBind` from the empty map (`Reference.Built`), which is how `TheoremE` is stated. Even then, the proof needs three facts about the union–find map: adding bindings that hold in an extension succeeds; it yields a map still contained in that extension; and resolution composes. Those are the correctness of `addBinds` against a reference substitution, which is theorem U. Proposed for DESIGN: state the exhaustiveness theorem over built maps, and order the work U, then E.

**3. The search side of E is stronger than needed, and is what C5 needs.** `Refining.searchAt_stable`: for a refining program, if round `n` meets no `cut` node, every later round gives an identical result: the same answers with the same maps in the same order, the same flags and the same node count. Neither `budgetCut` nor the budget matters. The proof uses only theorem 3 (`probe` differs at larger fuel only where it returned `cut`). `Refining.search_eq` follows: the search that stops after the first exhaustive round reports exactly the answers and flags of the search that runs every round. So the stop is exact, not just complete up to instance. The stop could even be taken at the first round without `narrowingCut` (and, from step 5, without `undecided`), budget cut or not, since later rounds would repeat it, budget cut included. I kept C5's "exhaustive" condition.

**4. C2's merge leaves two canonical IDs for one value.** Merging two decided variables aliases their argument holes pairwise. The two variables themselves stay separate decided entries, because turning one into an alias would orphan its argument entries. So "same canonical ID" is not "same value", and a `bind` guard cannot be checked entry by entry, as `checkBind` did before (which is how the U1 bug arose). Now a guard holds when `addBinds` leaves the map unchanged, fails when `addBinds` fails, and is missing otherwise. `eval` and the search judge guards with the same function, and the search reuses the extended map (`Check.missing i D'`, `Probe.assume i D'`). Containment of answer maps in theorem E is defined the same way (`Contained`).

**5. The occurs check is needed only when aliasing an undecided ID.** A `ctor` binding gives fresh argument holes, so it cannot close a cycle; merging two decided IDs recurses until one side is undecided; so every cycle is closed by an `alias` from an undecided ID into a term that contains it, and the check sits there (C3). This relies on the invariant "no entries below an undecided canonical ID", which holds for built maps and not for arbitrary lists: another reason for finding 2.

**6. "Never runs out of fuel" is tested, not proved.** `resolve`, `occursF` and `addAliasF` all take the map size plus one. Running out fails (or counts as "occurs"), so it could only lose answers, never add wrong ones. U11 would catch a loss: a real resolution that is not a plain value, or a real failure where the reference succeeds, fails the comparison. A proof needs the acyclicity invariant of built maps, the same invariant theorem U needs, so it belongs with U.

**7. `=:=` on types with several arguments needs continuations.** `cons` and `mk` unify their arguments one after another, threading the bindings. Each unifier now takes a continuation (`unifyK a b bs k`, class `Unify`), which keeps every function structural on its first term argument and lets `List.L` and `Pair.L` call the element type's unifier. The generator should emit this shape. `unify_mono` holds with an extra hypothesis that the continuations are ordered.

**8. Two smaller points.** `resolve` builds argument holes as `i.child k` rather than `(canon i).child k`, which is equivalent, since `canon` canonicalises prefixes. It made the adequacy proof avoid an idempotence lemma about `canon`. Also, a decided `choice` now fails if its decision's arity disagrees with the choice's (`Decision.pick`), so a map that confuses types cannot select a branch.

**9. Single-constructor types are never narrowed by a choice.** `Pair.L` has one constructor, so a binary `choice` does not fit. No test function inspects a pair, so `Pair.L` has no `narrow`. When one is needed, it should be `guard i (bind [(i, ctor 0 2)]) (k (mk (hole 0::i) (hole 1::i)))`: it records the decision, with its arity, without branching.

## 3. Choices made

- `Arities := Nat × Nat` on `choice` (finding 1). `(0, 0)` for choices that are not narrowings.
- `Decision.pick` and `Branch` select a branch; a wrong index or arity fails.
- `Probe.need i ar` carries the arities. `Outcome.need i` is unchanged (B11).
- Alias direction when both sides are undecided: the first becomes an alias of the second.
- Fuel exhaustion: `occursF` answers "occurs", `addAliasF` fails, `resolve` fails. All err towards losing answers (finding 6).
- `Flags.cut` (narrowing cut only) is the translation of the old flag `cut` for R1. `searchRounds` takes `stop : Bool`. `search` passes `false`; `Refining.search` passes `true`.
- `Refining α` bundles a program with its proof that it refines with fuel. The order moved to a new module, `Order.lean`, as the class `ApproxOrder` with orders for `N.L`, `Bool.L`, `List.L` and `Pair.L`. `LawfulProbe` (theorem 3 as a class) has instances for `N.L` and `Bool.L` only, so `Refining.search_eq` covers programs at those types. `List.L` and `Pair.L` need `probe_approx`, which is mechanical.
- Programs used with the early stop, with their proofs: `guardedDoubleR` (T4's shape) and `guardedAddR` (M1/M3's shape).
- `ignore.L` takes fuel only to keep the uniform shape. `first` fails on `[]`. Both are generic in the element type.
- U-tests use a small query helper (`Query`, `nth` supplies) so that U10 can reorder constraints without changing variable IDs.
- U11 goes beyond the brief's single equations: all pairs of `N.L` equations up to size 3 (20,736), a systematic family `x =:= t₁; y =:= t₂; x =:= y` that always merges two decided variables when both `t`s are constructor terms (3,264), and 4,000 sampled triples. Single equations alone never alias two decided variables. Total about 29,500 comparisons; the build runs them in about three seconds.
- `UnifySpec` is stated on `N.L`. A solution is an assignment of ground terms to IDs; `Holds` follows `lookup`'s first-entry rule.
- The reference unifier is Robinson's, with an idempotent substitution and fuel 1000 (test code, so a fuel bound is fine; running out fails the test).

## 4. Proofs

- **Theorems 1–4** carried over with small changes: the `choice` case of `probe_approx` splits on `Decision.pick`, and `unify_mono` was redone for continuations. The approximation order now compares arities too.
- **E, search side:** easy once stated as "identical later rounds". The key lemma, `bfs_eq`, is an induction on the budget, using the fact that `narrowingCut` is never reset (`bfs_narrowingCut`). `rounds k` being sorted needed `Nat.log2_self_le`. About 200 lines.
- **E, full:** not proved (finding 2). `theoremE_of_round_complete` reduces it to completeness of each exhaustive round, so the remaining work is per round and needs no monotonicity.
- **A:** moderate, about 230 lines. For `add`, the induction is on the argument's structure, with a separate induction for holes on their value, because narrowing re-enters at one fuel level less with `succ (hole (0 :: i))`. It needed `resolve`'s fuel monotonicity and the change in finding 8. `N = v + 1` for `add` and `N = 1` for `not`. The "value or cut at every fuel" half follows from monotonicity and theorem 3. Both theorems hold for every map, not just built ones.
- **U:** stated only.
- `theorem5_counterexample` still holds, with the flags translated.

## 5. Measurements

### M3: early stop on `add x y =:= 10`

Same query as M1. Run with `lake exe bench m3`; times are in ms on the shared container and indicative only. `search k` reproduces M1's node counts exactly (6, 30, 57, 91, 125, 159).

| k | `search k` rounds | nodes (all rounds) | answers | flags | `Refining.search k` rounds | nodes | answers | flags |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 1 | 6 | 1 | narrowing cut | 1 | 6 | 1 | narrowing cut |
| 4 | 3 | 30 | 4 | narrowing cut | 3 | 30 | 4 | narrowing cut |
| 8 | 4 | 57 | 8 | narrowing cut | 4 | 57 | 8 | narrowing cut |
| 16 | 5 | 91 | 11 | exhaustive | 5 | 91 | 11 | exhaustive |
| 32 | 6 | 125 | 11 | exhaustive | 5 | 91 | 11 | exhaustive |
| 64 | 7 | 159 | 11 | exhaustive | 5 | 91 | 11 | exhaustive |

At `k = 64` the early stop saves 43% of the nodes (91 against 159). The total no longer grows with `k` once a round is exhaustive. Per round: (1, 6, 1), (2, 9, 1), (4, 15, 2), (8, 27, 4), (16, 34, 3), then stop.

### Fuel thresholds ("enough fuel": all flags false)

| Test | Result by fuel |
| --- | --- |
| U2 `add x 0 =:= 1; y =:= 1; x =:= y; x` | 0–1: no answer, narrowing cut; from 2: `1`, exhaustive |
| P1–P3 (pairs) | exhaustive at every fuel, 0 included (no narrowing) |
| U1, U3–U9, L1–L3 | exhaustive at every fuel |
| T4 with the early stop | rounds 1, 2, 4, 8, then stop (T4 is exhaustive from 5) |

T1–T8 and X1–X6 give the same answers as before (R1). X3 now fails by the occurs check rather than by `resolve` running out.

## 6. Recommendations for step 3

1. **Generate the arities on `choice`** (finding 1) and the continuation-passing `=:=` (finding 7), with `Unify` and `Normalize` instances per type.
2. **Prove theorem U next, then the rest of E.** Both rest on the same invariant of built maps: acyclic, no entries below undecided IDs, and enough fuel for `canon`, `resolve`, the occurs check and merging. A clean route is to define the resolved term of an ID under a built map, prove that `addBind` changes it exactly as the reference substitution does, and derive per-round completeness by simulating the search along `D`. This is research-sized compared with the rest of step 2b. It is worth doing before the generator, since generated `=:=` will rely on it.
3. **Generate adequacy theorems in the shape of A.** The proof pattern is uniform: an induction on the argument with one case per extra constructor, plus an induction on hole values. It needs `resolve`'s fuel monotonicity per type.
4. **Generate `LawfulProbe` per lifted type**, so that `Refining.search_eq` applies at every type.
5. **Keep the restart search for now.** The early stop removes the waste F9 measured, and the remaining cost per node is the list map (D11).

## Proposed changes to DESIGN.md

- *Lifted types*: `choice (i : ID) (ar : Arities) (l r : Susp α)`; replace "using each type's constructor arities, which the generator emits" with "using the arity recorded in each `ctor` decision, which narrowing puts on its `choice`" (finding 1).
- *Lifted types*: merging two decided variables aliases their arguments and keeps both entries; a `bind` guard holds when adding it leaves the map unchanged (finding 4).
- *Meaning*, exhaustiveness theorem: quantify over maps built by the search's own operations, and note the cyclic-map counterexample (finding 2). Add the proved statement: a refining program's later rounds repeat an exhaustive round exactly (finding 3).
- D12, D23: the early stop is exact, not just complete up to instance; it needs only "no narrowing cut, nothing undecided" (finding 3).
- D22: the adequacy shape of theorem A is now proved for two functions; record `N = v + 1` for structural recursion with narrowing.
