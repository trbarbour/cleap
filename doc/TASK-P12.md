# Task brief: step P12 (pairs where they are matched: keys, legality, typed narrowing; the demand bound as one class)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG2-S10-V9-V10-E5-P10-P11.md` (its sections on P10 and on reader, alias and match), `doc/reports/REPORT-P10.md`, `doc/reports/REPORT-P11.md` (F6, F7), and `doc/DESIGN.md` Q24, Q27

## Goal and scope

Two things in P11's alias queries are by hand: key consistency and legality at the site where a pair is matched (`m6_keyCons`, `m6_legal`). And step P10 left the product's demand bound in two classes that every caller needs together.

Parts, in stop order:

- **P12.1** The post list's direction, pinned and stated.
- **P12.2** `DemandBound.Scoped` folded into `DemandBound`.
- **P12.3** Key lemmas for a matched pair, in the owner; the generator uses them.
- **P12.4** Legality at a matched pair, generated.
- **P12.5** The typed narrowing rule takes the scrutinee's type evidence.

You may edit `KicsLean/Derive.lean`, `KicsLean/DemandScoped.lean`, `KicsLean/KeyShape.lean`, the instances of `DemandBound`, `Cleap/Std/Prod*.lean`, `Cleap/Meta/Keys.lean`, `Cleap/Meta/Legal.lean`, `Cleap/Meta/Connect.lean` and P11's alias module. `doc/TASK-S11.md` edits `KicsLean/BranchSearch.lean`; `doc/TASK-B8.md` edits `Cleap/Meta/PairGen.lean`. Don't edit those.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run on Lean 4.25.0 at `b87b655`, with `k` a key and `x` a root:

```lean
def t : Prod.L N.L N.L :=
  .mk (.guard k (.atom ⟨[(x, 1)], 0, .le⟩) .fail) (.guard k (.atom ⟨[(x, -1)], 1, .le⟩) .zero)
```

`DemandBound.posts` lists both atoms; `KeysOK` on the list is `false`; `bprobe` on an empty log gives the left post, and with that post logged it gives `fail`. So the check over the list rejects a term on which the search never clashes. This is the accepted, conservative direction.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| N1 | The list is a superset | A pair's posts are its fields' selected posts, concatenated. The contract says so in the owner's module, with the term above as a test: `KeysOK` false, the probe as recorded. |
| N2 | Agreement | A lemma: every post the key walk reaches on a valid branch is in the list (the existing `posts_mem`, stated for the pair, or its strengthening to the walk). Not the converse. |
| N3 | One class | `DemandBound` gains the scoped fields; the mixin goes. Every instance migrates in this step. No instance is left on a compatibility shim. |
| N4 | Fuel-only goodness | Stays as P10 left it: no `good` capability is emitted for a fuel-only query, and the registration says "none owed", which is not the same as "missing". |
| N5 | A matched pair | The owner states the key lemma and the legality lemma for `match p with | (a, b) => …` over an unopened and an opened pair. The generators apply them; they don't unfold the owner's lift. |
| N6 | Match as aliasing | An explicit `match` on a pair is accepted where field aliasing is. The reader gives both the same term or the record says how they differ. |
| N7 | Typed narrowing | `narrow_lg` takes the scrutinee's typing as a premise. Its untyped form stays only if a caller needs it, and is then derived. |
| N8 | The hole capability | `OpsGoodS.hole` stays. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| R1 | N2 | Required for P12.1 |
| R2 | The migrated instances; every theorem that took both classes takes one | Required for P12.2 |
| R3 | N5's two lemmas, in the owner | Required for P12.3 and P12.4 |
| R4 | `m6.keyCons` and `m6.legal`, generated, equal in statement to the hand lemmas | Required |
| R5 | N7 | Required for P12.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | N1's term, as `#guard`s. |
| T2 | A matched pair whose two fields post under one key with different atoms: generated key consistency refuses. |
| T3 | A matched pair with an atom on a field of an undecided parent that isn't a sole constructor's: legality refuses. |
| T4 | P11's alias results (`m6_covers_diag`, `m6_excludes`, `m7`) rebuilt on the generated lemmas. |
| T5 | The owner scan of step E5 still passes: no instance on `Prod.L` outside the owner. |

## Acceptance criteria

1. `m6_keyCons` and `m6_legal` are gone, or kept as R4's reference only.
2. `KicsLean/DemandScoped.lean` is gone or holds no class.
3. `lake build KicsLean Cleap` passes; axioms unchanged.

## Out of scope

`p.1 =:= p.2`. Sums. The joint source theorem (V11).

## What to report back

`doc/reports/REPORT-P12.md`. Design findings matter most: whether N5's lemmas generalise to a sole-constructor type with more fields without a new lemma per arity; what the fold cost in proof changes; whether any caller wanted the untyped narrowing. `doc/TRACE.md` section 100 is reserved.
