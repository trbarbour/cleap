# Step CA4B: typed translation rules and one recursion rule (23 December)

Source: `doc/REVIEW-CA4A.md`, "CA4B: a bounded recursion proof", after Tim's message of 23 December that points to that review for the Agda work. Report `doc/reports/REPORT-CA4B.md`. All code is under `agda/`. Nothing in the Lean build changed.

| Part | Requirement | Verified by |
| --- | --- | --- |
| `Kics.Types`, `Link.States` | Reusable rules independent of the catalogue of examples; L25, L26 | Imports: nothing under `Link` that the rules use imports `Kics.Examples` |
| `Link.Translate`: `Tr`, `Tr*`, `Unfolds`, `Steps` | A relation indexed by typed source expression and lifted computation; no semantic premise; L15 | Agda; `no-translation` in `Controls` and `SharedSupply` |
| `Link.Read`: `read`, `any-order`, `one-demand` | Order of demands up to lookups; joint demand; L17 | Agda, for all types, parts and states |
| `Link.Decided`, `OneWay`, `Alike`, `Covers`, `Finds`: `within-region`, `one-way`, `kept-same`, `covers`, `finds` | Semantic interface by induction on the rules, recursion included | Agda |
| `Link.Correct`: `open-correct`, `closed-correct`, `same-end`, `elsewhere-asked` | Correspondence for any arguments and earlier decisions, and for closed programs | Agda; `Translated`, `Coverage` |
| `Link.Places`: `TranslatesFor` | Each application tied to the registry's term and target; L24 | Replay of the registry by the macro |
| `Translated`: `+ᵗ`, `upToᵗ`, `sharedᵗ` | Two variables; one recursion rule applied twice | Agda; `+-correct`, `same-coin-sum`, `decided-sum` |
| `Translated`, `Controls` and `Orders` | The five controls, and those on order | `…-agrees`, `outer-source`, `off-diagonal`, `one-lost`, `premise-fails`; answers by `refl` |
| `Link.Derive` | Evidence by reflection, for one existing declaration first | 31 rows of `Coverage`; `test/refused/DeriveUnknownCall.agda` |
| `Link.Evidence`, `Coverage` | Rows hold the checked proof; provenance visible | `Covered links`; `test/refused/Row*.agda` |

## Decisions, and what was rejected

**Compare both sides under one fixed set of decisions.** The alternative was to carry CA4A's interface, with its order of demands, through each rule. That needs a commutation argument in every rule with two parts. With the decisions fixed, order and repetition become facts about one value being at most another.

**States are compared by lookup.** `shared-demand` of CA4A asks for equal lists, which fails for two orders. `one-demand` replaces it without that condition.

**A region is a set of identities, not a supply.** A generated supply is one way of meeting the premise.

**The unfolding premise is an equation at every environment**, so a body that computes the same by another definition is accepted. Requiring the generated syntax would tie the theorem to the generator.

**The two alternatives of a choice needn't be apart.** The generator does separate them. The rule doesn't ask for it, since one run takes one of them.

**The recursion rule names the choices of one step.** With only a region for the whole call, the collision between a choice and a demanded descendant could not be excluded.

**`derive` leaves recursion out** instead of guessing the region of a step. A wrong guess would be refused, but by a message about sets.

**Coverage is a computed type.** The former list was compared with the registry by names, and the kind of evidence was a remark. Now a wrong label can't be written.

## Left open

Matching on pairs, accumulators, nested pairs. Whether the proofs of CA4A should be replaced by the new route. CA5 and CA6 are not started.
