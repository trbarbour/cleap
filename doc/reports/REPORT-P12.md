# Report: step P12 (pairs where they are matched: keys, legality, typed narrowing; the demand bound as one class)

19 December 2026 · brief: `doc/TASK-P12.md` · design: `doc/DESIGN.md` Q24, Q27, D42 · code: `KicsLean/Derive.lean`, `KicsLean/DemandScoped.lean` (removed), `KicsLean/LegalHole.lean` (new), `Cleap/Std/ProdDemand.lean`, `Cleap/Std/ProdGen.lean`, `Cleap/Std/ProdLegal.lean`, `Cleap/Std/Prod.lean`, `Cleap/Meta/{Connect,Keys,Legal,Inventory}.lean`, `KicsLean/S9Matrix.lean`, `scripts/check-classical.sh` · tests: `Cleap/Bridge/P12Tests.lean` (new), `Cleap/Bridge/P11Alias.lean`, the owner's contract test (`Cleap.Std.ProdDemand.Contract`), the re-pins of F7 · trace: `doc/TRACE.md` §100 · review during the step: Fable (ruling 1, `/mnt/project-files/p12/fable-ruling.md`, no escalation)

**Status: P12.1 to P12.5 complete.**

> **M6's key consistency and legality are generated; the hand lemmas are gone.** A pair `match` site now gets both from the product owner's lemmas for a matched pair, applied by the walks that serve scalar scrutinees, without unfolding the lift: `narrow_keys` and two constructor inversions for keys, and `Prod.L.narrow_lg` for legality, typed by the scrutinee's type code. `m6.keyCons` and `m6.legal` have the hand lemmas' statements (pinned verbatim) and feed M6's coverage. The demand bound is one class again, its `posts_mem` stated at every scope.

No claim statement changed. Nothing renamed. `doc/DESIGN.md` not edited. `KicsLean/BranchSearch.lean` (S11) and `Cleap/Meta/PairGen.lean` (B8) not edited.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| R1 (P12.1, N2) | Done. Every post or clash the probe reaches on a valid, holding branch is in the list: `posts_mem` (at every scope, the owner), and for the key walk's list `probe_mem_kposts`. Not the converse | `Cleap/Std/ProdDemand.lean`, `Cleap/Std/ProdGen.lean` |
| N1, T1 (P12.1) | Done. The contract on the direction (a superset; key consistency over it is the stronger check) is stated in the owner's module doc, with the brief's term as `#guard`s: the list is `[(k, aL), (k, aR)]`, `KeysOK` false, the probe posts `aL` on the root branch and fails with it logged (`t1_root`, `t1_logged`) | `Cleap.Std.ProdDemand.Contract` |
| R2 (P12.2, N3) | Done. `DemandBound.posts_mem` is stated at every scope the valuation satisfies (`Simulates.Good Γ t → ScopeSat σ Γ → …`); the closed form is the theorem `DemandBound.posts_mem_nil`. Every instance migrated (numbers, Booleans, `DemandBound.ofRef` with goodness at every scope, the product, every generated type through `Connect`); no shim. The five theorems that took the closed form use `posts_mem_nil` | `KicsLean/Derive.lean`, `Cleap/Std/ProdDemand.lean`, `Cleap/Meta/Connect.lean` |
| Acceptance 2 | Done. `KicsLean/DemandScoped.lean` is removed | — |
| R3 (P12.3, P12.4, N5) | Done, in the owner. Keys: `narrow_keys` (the unopened pair), `mk_fst_keys_inv`, `mk_snd_keys_inv` (the opened pair). Legality: `Prod.L.narrow_lg` (the unopened pair); for the opened pair `LG.mk` gives the fields | `Cleap/Std/ProdGen.lean`, `Cleap/Std/ProdLegal.lean` |
| R4 | Done. `m6.keyCons : ∀ n σ, KeyCons (β := N × N) σ (m6.L n Supply.root)` and `m6.legal : ∀ n, LegalS m6.ctx [] (m6.L n Supply.root)` are generated; the hand statements are kept verbatim as `example`s proved by them. `m6_keyCons`, `m6_legal` and `m6_posts` are deleted (acceptance 1) | `Cleap/Bridge/P11Alias.lean` |
| R5 (P12.5, N7) | Done. `Prod.L.narrow_lg (hi : InScope Γ i) (hc : typeCodeOf S i = some (.prod (typeCode α) (typeCode β))) (hk : …)`. The type code is the scrutinee's type evidence, carried by `Prod.L.LG.hole` (F2). No untyped form (F4) | `Cleap/Std/ProdLegal.lean` |
| T2 | Done, as a raw term (F3). Two fields of a matched pair guarded under one key with different atoms: its key consistency is false (`t2_not_keyCons`), so it can't be generated. Generated programs can't produce it: a function reused at both fields gets one supply site per call (`t2Call`, `t2Local`, `t2Local_sites`) | `Cleap/Bridge/P12Tests.lean` |
| T3 | Done. An atom on the predecessor of the left field of a matched pair: `atomCheck` refuses it as a dead field (`t3_dead`; its parent, a number, is undecided and not a sole constructor's), and the walk that `@[logic]` runs refuses the continuation (pinned message). The control (an atom on the field itself) is legal by the same walk (`t3_control`) | `Cleap/Bridge/P12Tests.lean` |
| T4 | Done. `m6_covered` takes the generated `m6.keyCons`, `m6.legal`; `m6_covers_diag` and `m6_excludes` follow unchanged. M7 and M8 get both generated too (pinned) | `P11Alias.lean`, `P12Tests.lean` |
| T5 | Done. The owner scan passes: no instance on `Prod.L` outside the owner; the counts grow by the owner's `LegalHole` instance (F7) | `E5OwnerScan`, `E5RogueInstance` |
| Acceptance 3 | Done. `lake build --wfail` passes; axioms unchanged (every pin of a main statement is `propext` + `Quot.sound` or fewer) | the build |

## 2. Findings

**F1. N5's lemmas and arity.** The keys lemmas are per constructor field (one inversion per field) and `narrow_keys` doesn't depend on the arity: the narrowed value posts nothing whatever its fields. `narrow_lg` needs, per field, the field's type code from the parent's (`typeCodeOf_fst`, `typeCodeOf_snd`) and the field type's `LegalHole`. So a sole-constructor type with more fields needs no new *kind* of lemma, but the owner of each such type states its own `narrow_lg` with one hole per field; a generic n-ary version would need the fields' type codes as a list (`TypeCode.field` already indexes by position) and a `LegalHole` per field, i.e. a heterogeneous list of field types. Not attempted. The keys side generalises as is.

**F2. Option A: the pair hole carries its type code (Fable's ruling 1).** `Prod.L.LG.hole` now asks for `typeCodeOf S i = some (.prod (typeCode α) (typeCode β))`, as `N.L.Legal.hole` asks for `.nat`. So legality is one predicate that travels with the scrutinee, the group walk needs no extra premise, and N7's "scrutinee's typing" is read as its type code (a reading, not a disagreement). `LG` gained `Normalize`, `Semantics`, `TermTyping` binders per field; the walker's scrutinee predicate builds `LG` with fourteen implicit arguments. `Prod.L.hole_lg` gains the type-code premise (closed by `rfl` at a query's generated context, as for numbers).

**F3. T2 can't be a generated program; the invariant that excludes it.** Every guard key is a supply site of the program that contains the guard (`Supply.site n s`), and regions under distinct sites are disjoint (`Disj.sites`); a function or a local function used at both fields is called with one sub-supply per call. So two fields of a generated matched pair never post under one key. T2 is therefore stated on a raw term in the lift's shape, as the strongest form: its key consistency is false, so no generator can prove it, and the owner's rule for the opened pair (`mk_keys`) needs disjoint field regions. The superset direction of N1 can only reject raw terms today.

**F4. No caller wanted an untyped narrowing.** The only callers of `Prod.L.narrow_lg` are the generated match units (the hole case of the induction on `LG`, which has the type code) and the tests. None is kept.

**F5. A new runtime mixin, `KicsLean.LegalHole`, not in the owner (deviation from ruling 1's placement).** The ruling put the class in `Cleap/Std/ProdLegal.lean`. But `Connect` must emit an instance for every generated type next to `hole_lg`, and the owner imports `Connect` (through `Cleap.Meta.Surface`), so the class can't live in the owner; a type connected in a module without the owner (`Cleap.Tests.N`, in `Cleap.Std.Peano`) would miss it. It is in the new runtime module `KicsLean/LegalHole.lean` (no existing file outside the brief's list edited), with the number and Boolean instances; the pair's instance is in the owner. It is a candidate to become a field of `LegalShape` (proposal 2).

**F6. The legality walk at a top-level narrowing.** `cleap_legal` closes `Prod.L.narrow_lg` inside a generated unit (where the continuation is a hypothesis), but not on a raw term whose continuation is a literal lambda; the tests take the narrowing step by hand (`refine Prod.L.narrow_lg … fun x hx => ?_`) and then run the walk. Generated code never meets this case.

**F7. Changed pins.** Each connected type records one generated instance fewer (`instDemandScoped`, the fold) and one more (`instLegalHole`), so most per-module audit summaries are back to their numbers on `main` (`SumTo`, `SortedAnswers`, `PairSourceNest`, `AxiomsOpen`, `PairSourceGen`, `AtomPairedGen`: unchanged net), and so is the owner scan (`E5OwnerScan` 62 and 61, `E5RogueInstance` 29: the owner's `DemandBound.Scoped` instance on `Prod.L` left, its `LegalHole` came). Net changes:
- `E5Registration`: the derived type's list has `instLegalHole` in place of `instDemandScoped`.
- `P11Query`'s record: `instDemandScoped` left the generated evidence of `qa_covered`; transitive generated 11 → 10.
- `PairRouteClient`: the route closure has `KicsLean.LegalHole` in place of `KicsLean.DemandScoped` (137 modules, unchanged).
- `ProdDiamond`: the owner's closure 208 → 213 declarations.
- `S10Surface`: `i7_match` and `i7_matchQ` are now legal (they were pinned as "no legality proof").
- `E4Boundary` (C8): visited counts grow (on the merged base: old 12119, new 14982); still no well-founded recursion.

**F8. The global audit.** `AuditAll` imports `P12Tests`. On the base with S11, V12 and G1 merged: 2158 generated declarations, 7440 generated proofs, all pass (on `b87b655`'s base before those merges, P12 alone took it from 2115 → 2126 declarations and 7006 → 7300 proofs). `lake exe coverage`: 9598 generated names, all visited; owner scan 64 instances, none outside its owner. `lake test`: no violations. `lake exe inventory`: 445 modules. `E4Boundary` on the merged base: old 12119, new 14982 visited.

## 3. Proposals for the design

1. **Q24:** record that `DemandBound.posts_mem` is stated at every scope and the mixin is gone (P12.2), and that the agreement lemma for pairs is `probe_mem_kposts`.
2. **D42 / L19:** make `LegalHole` a field of `LegalShape` at the next interface migration (every legality predicate has the rule as a constructor); then `narrow_lg` needs no extra class.
3. **Q27:** a sole-constructor type with more fields needs its own `narrow_lg` (F1); if records arrive, give the owner a positional form over `TypeCode.field`.
4. **L19:** state in the design that the superset direction of a pair's posts can reject only raw terms while guard keys are supply sites (F3), so a generated program is never rejected by it.
5. **Tests:** let `cleap_legal` apply `narrow_lg` with a literal continuation (F6), so raw-term tests need no manual step.
