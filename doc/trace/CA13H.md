# Step CA13H: finite unknowns that keep their correlations (24 December)

Source: `doc/TASK-AGDA-PARALLEL-502.md`, CA13H; `doc/REVIEW-AGDA-DURING-502.md`. Report `doc/reports/REPORT-CA13H.md`. Base `fc3044219e04c35b14e88c5f5226a5a1c39301d9`, kept fixed. New files only, under `agda/clients/CA13H/` and `agda/test/refused/CA13H/`. The runtime, the narrowing relation, `check.sh`, CI and the pin are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private language: Boolean variables, binding, equality, disequality | `Language.Atom` | Accepted |
| Satisfaction directly on total valuations over a finite context | `Language.Sat`, `All` | The module imports `Kics.Base` alone |
| A delayed store against an independent enumerator | `Store`; `Brute.brute`; `Enumerate.same-list` | `Brute` doesn't import the store (the audit's module list) |
| An explicit decidable fragment | Conjunctions of the three constraints; report §2, §5 | `solve` is total; `Controls.no-store-for-or` |
| A successful update denotes intersection | `tell-exact`, `solve-exact` | Accepted; two faults refused |
| A reported contradiction has no models | The same, and `contradiction` | `chain-found`, `itself` |
| Are all contradictions detected | Yes: `tell-finds`, `contradiction` | `all-different`, `early` |
| Query agreement after projection | `can-exact`, `projected`, `hide-exact` | `hidden`, `ends-tied` |
| Unresolved, failure and cutoff apart | `Reply`, `Progress`; `ask-means`, `run-says` | `open-unknown`, `no-solution`, `stops`, `goes-on`; `StoppedIsNoContradiction` |
| Set semantics apart from occurrences, with a small tree | `Occurrences`; `values-dont-count` | `found-twice`, `unread`, `said-twice`, `other-order`; `ModelsAreNoOccurrences` |
| Aliases in both directions | `forwards`, `backwards`, `bound-first` | By `refl` |
| A contradiction through an alias chain | `chain-found`, `chain-minimal` | By `refl`, and by the enumerator |
| Redundant constraints | `redundant` | By `refl` |
| Same marginals, different joint answers | `each-open`, `joint`, `marginals-dont-decide` | `LostCorrelation` |
| Evidence needed to count derivations | Report §6 | An argument from the cases |

## Audit of the roots

All seven are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`: `CA13H.Language`, `CA13H.Brute`, `CA13H.Store`, `CA13H.Enumerate`, `CA13H.Query`, `CA13H.Controls` and `CA13H.Occurrences`, each at `clients/CA13H/<name>.agda`. Together they reach `Kics.Base`, `Kics.Bag`, `Kics.Runtime` and the builtin modules `Agda.Primitive` and `Agda.Builtin.` `Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma`, `Unit`. Nothing is excluded. The files under `test/refused/CA13H/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**A definition by older unknowns, and not a union-find table.** With pointers in both directions one must prove that they have no cycle, or follow them with fuel. Here the type excludes cycles, and the recursion is on the context.

**No constructor for a contradictory store.** It would need a proof in every theorem that it isn't there. As the absence of a store, it makes completeness short: every store has a model.

**A disequality is stored as an equality with a negation.** For two bits they are the same. Kept apart, a chain of disequalities would need its own search for contradictions.

**The comparison is an equation of lists, and not of members.** It is stronger, and it also gives the count.

**Unknowns, valuations and stores are defined by recursion on the context.** No indexed family is matched on, as in the runtime.

**The budget counts constraints.** Nothing in this fragment needs a cutoff. It is imposed so that a stop can be compared with a contradiction.

## Left open

A link from trees to stores, and the count of derivations. A store for disjunctions or for larger domains.
