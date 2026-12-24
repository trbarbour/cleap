# Step CA12C: costs through shared decisions (24 December)

Source: `doc/TASK-AGDA-AFTER-488.md`, CA12C. Report `doc/reports/REPORT-CA12C.md`. Starting commit `358a91a185df26274b9823186eb7c33230a65e7b`. New files only, under `agda/clients/CA12C/` and `agda/test/refused/CA12C/`. Shared modules, CA9C, CA10G, CA11E, `check.sh`, CI and the pin are unchanged. Nothing comes from a pending branch or another CA12 task.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The threaded equation, proved first | `Compose.then-price`, from `then-support` | Accepted; no hypotheses |
| What changes under restart | `restart-price`, from `restart-support` | Accepted; only `Into δ θ`, which `restart≅` needs already |
| Finite support of newly decided keys, without the starting domain | `Support.support`; `support-new`, `support-decided`, `new-support` | `Controls.from-shadowed`; `refused/CA12C/StartIsPaid` |
| Repeated keys count once | `support-once`, `price-size` | `one-shared`, `two-shared`; `PaidTwice` |
| A union or overlap formula for compatible restarted paths | `sequence-price`, `pair-price`; `union-in`, `in-union` | Accepted; the cases by `refl` |
| Addition and no subtraction | Every equation is a sum on both sides | By inspection |
| Restarted result, or a restricted case | Proved in general | No restriction was needed |
| Disjoint draws | `disjoint`; in general `apart-price` | By `refl`; accepted |
| One shared key | `one-shared`, `not-just-added` | `PaidTwice` |
| Conflicting decisions | `each-alone`, `conflict`, `no-occurrence`, `keys-dont-decide` | `ConflictingParts` |
| Shadowed initial bindings | `from-shadowed`, `from-plain`, `again-shadowed`, `six-entries` | `StartIsPaid` |
| Two intermediate results erased by a constant continuation | `two-prices`, `erased-results`, `no-price-of-result`, `drawn` | By `refl` |
| Why one occurrence can't certify exhaustion | `not-finished`, `only`, `same-price`, `finish-apart`; report §5 | `FinishedByPrice` |

## Audit of the roots

| Path under `agda/` | Module | Class | Options | Builtins reached |
| --- | --- | --- | --- | --- |
| `clients/CA12C/Support.agda` | `CA12C.Support` | verified core | `--safe --cubical-compatible` | `Agda.Primitive`; `Agda.Builtin` `Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma`, `Unit` |
| `clients/CA12C/Compose.agda` | `CA12C.Compose` | verified core | `--safe --cubical-compatible` | `Agda.Primitive`; `Agda.Builtin` `Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma`, `Unit` |
| `clients/CA12C/Controls.agda` | `CA12C.Controls` | verified core | `--safe --cubical-compatible` | `Agda.Primitive`; `Agda.Builtin` `Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma`, `Unit` |

The effective options are the library file's `--safe -W error` with each module's `--safe --cubical-compatible`. Nothing is excluded: there is no executable support, no driver and no Cubical client. The four files under `test/refused/CA12C/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The support is a list computed from the derivation, with a proof that nothing repeats.** A predicate on keys would have no size without a finiteness argument. A list that is cleaned of repetitions afterwards would hide that the runtime never repeats a key.

**The restarted equation comes from an equation of lists**, `restart-support`, and not from an induction on prices. An induction on prices alone fails at a fresh choice, since it doesn't say which keys the other state had decided. The list says it.

**The number of shared keys is defined from the two parts.** `restart-price` gives it as a count against the final state of the first part. `repeats` turns that into the intersection of the two supports, so that it can be computed before the parts are joined.

**The size of the merged state was rejected as a measure.** `merge` keeps duplicates and the start's entries (`six-entries`).

**No subtraction.** On naturals it would hide a wrong bound by stopping at 0.

## Left open

A closed formula for n parts. Whether searching parts apart is ever worthwhile, which needs measurements.
