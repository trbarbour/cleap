# Step CA11D: store and scheduler changes commute (24 December)

Source: `doc/TASK-AGDA-AFTER-474.md`, common brief and CA11D (PR 475 to 478, revised by PR 481), and `doc/REVIEW-AGDA-THROUGH-474.md`, section 1. Report `doc/reports/REPORT-CA11D.md`. Code in `agda/clients/CA11D/`, `agda/test/refused/CA11D/` and `agda/ca11d/`. No existing file is changed.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| Pointwise uniqueness for any two position maps into one target with the same reading | `Unique.only-one`; for certificates `Maps.one-map`, `square` | Core |
| The square of budget and order, in either sequence, at cuts too | `Square.tree-square`, `schedules-commute`, `schedules-commute-back` | Core; route `q` of `run.py`; `refused/CA11D/OneFunction` |
| A reader equation for `answers-by` after reindexing along `one-outcome` | `Store.answers-by-reads` | Core |
| Induced reader apart from an operational one | `Operational.walk`, `walks`, `induced-follows` | Core; `refused/CA11D/ByDefinition` |
| One square involving the trie | `Operational.trie-square`, `trie-placed` | Core; route `q` |
| Which equalities of witnesses are needed | Report, section 3; `Square.any-bound`, `Store.any-equation` | Core |
| The unchanged position client on an optimised provider and the opposite order, a cut source and a finished target | `Routes`, with CA10A's `Consumer` | `vectors.txt`; `run.py` |
| One label changed defeats the square, though the printed values agree | `Controls.One-label`, `Draws`, `defeated-square` | Core; `refused/CA11D/WrongLabel`; requests `x i`, `y i` |
| The translation is fixed throughout | One `link` for each `Linked` program | Types of `_⇒_` and `Exchange` |
| Is more needed than injectivity of the target reader | `Unique.no-less`, `Controls.One-label.no-map` | Core |
| No function extensionality, no global uniqueness of identity proofs | `any-equation` uses CA8's `unique`, for values that can be compared | `--safe --cubical-compatible`; `caf2/run.sh roots` |
| Core and executable support declared apart (PR 481) | `agda/ca11d/roots.txt`; report, section 6 | `caf2/run.sh roots`; no core module imports `Routes` |

## Decisions, and what was rejected

**The lemma speaks of sets and a reader, and of no list.** CA10E's `only-one` is for one provider at two budgets. A square crosses providers, so the general form is needed, and it is shorter.

**A map that keeps labels is a record between two certificates.** Its type names the two outcomes and the source, and no search. Each side of a square is then an ordinary value, and a new store or scheduler needs one map to join in.

**The operational reader has a type of paths of its own.** It could have read straight into the runtime's derivations, with the relation between trie and list as an argument. It would then have named the list that it is meant to be independent of.

**The trie's map to more fuel goes by way of the list.** A direct one would be a second proof of CA10E's `within`. By uniqueness it would be the same map.

**The controls are proved for any program with lists of that shape.** With the closed program in the statement, Agda ran out of memory (15 GB). As an instance the module takes seconds.

## Left open

A recursive proof that the walk is injective: `trie-first` takes `once` and `all` through the reader equation. Operational readers for the other two variants, which have induced certificates only.
