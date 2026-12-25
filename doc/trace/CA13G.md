# Step CA13G: how much of a lazy list one observation demands (24 December)

Source: [CA13G](../TASK-AGDA-PARALLEL-502.md#ca13g), and [the review](../REVIEW-AGDA-DURING-502.md). Report [`doc/reports/REPORT-CA13G.md`](../reports/REPORT-CA13G.md). Fixed base `fc3044219e04c35b14e88c5f5226a5a1c39301d9` (#500). New files only: `agda/clients/CA13G/`, `agda/test/refused/CA13G/`, the report and this page.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private bounded list over the landed trees | `Observe.Listᴸ`, `Source.Lst` | Agda |
| Separate choice or failure in the spine, head and tail | `Lst`, `Num`; `Correspond.listᴸ`, `numᴸ` | `failedTail`, `failedHead`, `openHead`, `openCell`, `openTail`, `everywhere` |
| Constructor, first element and prefix specified independently | `Source.constructorᵖ`, `firstᵖ`, `prefixᵖ`, `UpTo` | `Source` imports `Kics.Base` and `Meaning.Demand` alone; `only-part`; `Eager.prefix-takes` |
| Constructor failure apart from a cell with a failing field | `constructorᴸ`; `told-apart`, `not-told-apart` | Agda; refused `SpineAsCell` |
| An independent derivation semantics | `Source._⇓ˡ_`, `_⇓ⁿ_` | `Cases` section 2, ways written by hand |
| Correspondence with the tree interpreter | `Observation.meets`, `Correspond.observed` | Agda |
| Final decisions, multiplicity and cut stated | `decided-as`, `ways≅`, `within-fuel`, `finished`, `observed-price` | `labels-everywhere`, `labels-source`, `Cut`; refused `CutAsFinished` |
| Nil, failed spine, failed tail, ignored failed head | `Cases.Constructor`, `First`, `Prefix` | `refl`; refused `FailedFirst` |
| A selected cell twice, shared or fresh | `One.joined`, `One.clash`, `shared≅`; `fresh≅`, `fresh-labels` | `Cases.Selected`; refused `MixedCell` |
| A context that distinguishes eager traversal | `lost-tail`, `lost-head`, `repeated`, `cut-early`, `not-eager` | Agda; refused `EagerConstructor` |
| A context in which it agrees | `eager-agrees`, `prefix-agrees`; `eager-within` at every answer | `agrees-here`; refused `AgreesAtBound` |
| The first observation that can't be expressed, and its cost | `Boundary.not-one-part`; `route-of`, `forgetting`, `zeroAmong≅` | Agda; `Cases.TwoParts` |
| No general datatypes, no change to the generator, no pending rule | Nothing shared is edited, and nothing of CA12G is used | `git diff --stat` against the base |

## Audit record

| Path | Class | Reachable builtins and reason |
| --- | --- | --- |
| `clients/CA13G/Source.agda` | Checked core, `--safe --cubical-compatible`, warnings fatal | Basic data only: `Bool`, `Nat`, `List`, `Maybe`, `Sigma`, `Unit`, `Equality` |
| `clients/CA13G/{Same,Observe,Correspond,Twice,Eager,Boundary,Cases}.agda` | The same | Basic data, and through `Kics.Types` (generated numbers) or landed modules also `Reflection` with `Char`, `String`, `Float`, `Int`, `Word`. What reflection makes is checked again by Agda. No `Strict` |
| `test/refused/CA13G/*.agda` (six) | Refusals | Must not check |

No exclusions, no executable support and no `agda/ca13g/`, since no driver was needed. No inventory entry, since no gate is live on the base.

## Decisions, and what was rejected

**Demand as a part of the value, for each answer.** The alternative was demand as a set of positions, or a depth. The landed semantics already speaks of parts of numbers and pairs, so a list part extends it, and two uses are joined in the same way.

**Answers that can't occur are excluded by type.** With plain lists as the answers of a prefix, the table would need a case for lists that are too long, and every statement a premise.

**Equal lists of decisions, not equal lookups,** wherever one traversal is compared with another. The price is then a corollary. For one list observed twice only lookups can agree in general, because the second observer meets choices that are decided already.

**The eager law is stated by the part, not by the observer.** A first form spoke of prefixes with a bound beyond the length. The reason behind it, that the part is complete, covers every observation.

**The boundary is proved, and then crossed from outside.** A sum over parts inside `Observation` was rejected, since the three observations don't need it.

## Left open

Generated list types. Sharing between places of a source list. Infinite lists. Observers that return to a skipped head. The order of answers.
