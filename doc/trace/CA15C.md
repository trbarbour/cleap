# Step CA15C: laws that let a client change solvers (25 December)

Source: `doc/TASK-AGDA-CLP.md`, CA15C; `doc/NOTE-CA13H.md` §§7, 8 and 10. Report `doc/reports/REPORT-CA15C.md`. Base `b1fc737543197f3390d67f5dbb8ee03cb0d961fe`, selected by the coordinator. CA13H's modules are the same there as at the brief's base `202c9188`. New files only, under `agda/clients/CA15C/` and `agda/test/refused/CA15C/`, and the step's own `agda/caf3/inventory/CA15C.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from an open or parked branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| An abstract signature for context, valuations, constraints, store and membership | `Signature.Space`, `Signature.Domain` | Three instances |
| A fresh variable by extension and restriction | `add`, `restrict`, `restrict-add`; `fresh-law` | `any-element`, `fresh-hide` |
| Exact update and joint projection | `tell-law`, `hide-law` | `tied-four`, `opposed-four`; `ForgottenConstraint` |
| A witness for confirmed stores, and a separate result otherwise | `Verdict`: `confirmed`, `refuted`, `undecided` | `both-stop`; `UndecidedIsNo` |
| Complete consistency, entailment, counting and enumeration apart from the minimum | `Complete`, `Entailing`, `Counting`, `Listing` | `owing-incomplete`, `follows`, `tabled-follows`, `length-is-no-count`, `aged-two` |
| No witness from mere existence | `confirmed` takes a valuation; no operation goes from existence to a witness | By the type |
| Two instances: the store by age, and a small table | `Aged.aged`; `Table.table` | `Table` imports no solver (the audit's module list) |
| A client asking about two visible bits gets the same answer | `Client.agree`, `same-answer`; `Controls.always` | `four` on both |
| The universal property by explicit witness maps | `hide-strongest`, `strongest-above` | Accepted |
| What arbitrary elimination needs | Report §5 | An argument |
| Equality against disequality with the same marginals | `singles-same`, `tied-four`, `opposed-four` | By `refl` |
| Reversed aliases | `reversed` | By `refl` |
| Two stopped prefixes with opposite verdicts | `both-stop`, `opposite-ends`, `later-decided` | By `refl` |
| The disjunction with three models | `three`, `no-aged-or` | Accepted |
| Only operations that the client uses | Report §9 | `run` and `possible` use all five |

## Audit of the roots

All eight are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`: `CA15C.Finite`, `CA15C.Signature`, `CA15C.Client`, `CA15C.Booleans`, `CA15C.Table`, `CA15C.Aged`, `CA15C.Owing` and `CA15C.Controls`, each at `clients/CA15C/<name>.agda`. Beside each other they reach `Kics.Base`, `Kics.Bag`, `Kics.Outcome`, `Kics.Runtime`, five modules of CA13H besides its `Occurrences`, namely `Language`, `Store`, `Brute`, `Enumerate`, `Query`, and its `Controls`, and the builtin modules `Agda.Primitive` and `Agda.Builtin.` `Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma`, `Unit`. Nothing is excluded. The files under `test/refused/CA15C/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**`tell` always returns a store, and `check` gives the verdict.** CA13H's update returns no store on a contradiction. As an interface that would force every solver to find contradictions at once. Apart, a solver may stop, and the laws still hold for what it owes.

**The verdict carries its evidence.** The alternative is a Boolean with a law. Then a wrong solver could still be run before anyone reads its proof.

**The laws are equivalences for each valuation.** An equation between stores would fail for the table, whose rows depend on the order of the constraints. An equation between sets of valuations would need function extensionality.

**Membership need not be a proposition.** In the table it is a position, and a row can have several. This is why the laws are equivalences and not bijections, and why counting is an extra.

**A count carries a list as evidence.** The first version spoke about every list with each member once, and held for any number where there is none. Found by Codex on PR 612.

**A question is a script.** A separate query language would need laws of its own.

**`owing` is a third solver.** The brief asks for two. Without one that stops, nothing would show that `undecided` is needed.

## Left open

An instance whose elements aren't Boolean. Hiding an unknown that isn't the newest. A client that goes on with an open answer.
