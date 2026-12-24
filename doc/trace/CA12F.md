# Step CA12F: translate calls of any arity (24 December)

Source: [CA12F](../TASK-AGDA-AFTER-488.md#ca12f) (PR 502). Report [`doc/reports/REPORT-CA12F.md`](../reports/REPORT-CA12F.md). Base `358a91a`. New files only: `agda/clients/CA12F/`, `agda/test/refused/CA12F/`, `agda/ca12f/`, the report and this page.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Generalise the evidence for arguments, downstream | `Spine.Spine`, `spine`, `call-of` | Agda |
| The actual context and environment order | `position`, `slot`, `at-slot` | Agda; `turned` permutes its variables; refused `SwappedSlots` |
| Placement of each argument | The premise of `_▹⁺_`, at `place (size Φ) s` | Generated bodies unfold to it; `Faults`, the two `refl` lines on places |
| Separation from the callee | `callee-apart`; `call-of` | Agda; `no-collided-callee`; refused `CalleeSupply` |
| Separation of sibling supplies | `used-apart`, `places-apart` | Agda; `no-collided-three`, `no-collided-four`; refused `OneSupply` |
| Recover none, one and two arguments | `none-of`, `one-of`, `two-of`, with the types of `Link.Places` | Agda; the library's evidence derived again by `derive-any` on a copy |
| Keep sharing through a variable, and don't assume independent effects | `sharedThree`, `sharedFour`, `nestedCoins` against `freshThree`, `freshFour`; the rule names own choices only | Lists written by hand, by `refl` |
| Generated declarations of three and four arguments, asymmetric values | `three`, `four`, `turned`, `nested` | Unchanged generator; `threeᵗ`, `fourᵗ`, `turnedᵗ`, `nestedᵗ` |
| Unused failure | `unusedFailure₃`, `unusedFailure₄`, `sharedThree`, `freshFour` | `refl`; `not-eager` |
| Correspondence at arbitrary input | `everywhere`, `call-everywhere` and four instances | Agda |
| A swapped slot is detected | `not-swapped` | Agda; refused `SwappedSlots`; `faults.sh`, `exchanged` |
| Two colliding supplies are detected | `no-collided-three`, `no-collided-four` | Agda; refused `OneSupply`; `faults.sh`, `same-supply` |
| An ignored argument forced eagerly is detected | `not-eager`, `eager-found` | Agda; refused `EagerArgument` |
| Does proof construction scale | `agda/ca12f/arity.py`, arities 1 to 96 | Counts computed by Agda; times unreserved |
| Narrower limits of the generator | Report, section 6; `Matched` | Agda; refused `LibraryArity`; `arity.py 97` |
| No new match rule | `Matched` uses `rec⁺` as it is | Agda |

## Audit

All modules are under `agda/clients/CA12F/`, of the class verified core, with the options `--safe --cubical-compatible` and `-W error`.

| Module | Modules reached |
| --- | --- |
| `Spine` | 35 |
| `Derive` | 37 |
| `Programs` | 51 |
| `Matched` | 51 |
| `Cases` | 52 |
| `Faults` | 52 |

Together they reach these builtins, all on CAF2's list: `Bool`, `Char`, `Equality`, `Float`, `Int`, `List`, `Maybe`, `Nat`, `Reflection`, `Sigma`, `String`, `Unit`, `Word` and `Agda.Primitive`. `Char`, `Float`, `Int` and `Word` come in with `Reflection`. `Agda.Builtin.Strict` isn't reached. Verdict of `agda/caf2/run.sh roots`: the compatible core for all six.

Outside both classes: `agda/ca12f/faults.sh` and `agda/ca12f/arity.py`, which are replay scripts and no Agda modules. The module that `arity.py` writes exists on a temporary copy only.

## Decisions, and what was rejected

**Places by number and not by type.** A first version computed the place from the context. Stating that two positions differ then needs a match on two variables of one context, which Agda accepts only with a warning in the compatible mode. With numbers the separations are plain arithmetic, and the types play no part.

**An inductive spine and not a list of premises for each arity.** A function that computes the type of the rule from the context was the alternative. It gives the same proofs, but the derivation is then a nested tuple whose errors name no argument.

**A private macro.** The proofs by hand would have met the brief. The macro is what shows how construction scales, and it is the change that I propose for `Link.Derive`. The alternative of proving a reference translation of source terms once, and comparing each generated body with it, would need no macro for the places. It is a larger change of design, and it can't unfold a recursion.

**Faults at the third argument and beyond.** The existing fault in `check.sh` gives all arguments one supply, and the library's two-argument examples find that. So it doesn't show whether arity matters.

**No claim on independence.** `places-apart` speaks of choices that an argument makes itself. What the environment holds is the caller's premise `Foreign`, as before.

## Left open

The shared change to `Link.Places`, `Link.Derive` and `Kics.Examples`, which belongs to the coordinator. The joint use with CA12E's recursion.
