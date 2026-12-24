# Step CA9B: which store representations are interchangeable (24 December)

Source: `doc/TASK-CA9B.md` (PR 436). Report `doc/reports/REPORT-CA9B.md`. Code in `agda/clients/CA9B/`, `agda/test/refused/CA9B/` and `agda/ca9b/`. Shared modules, `check.sh`, CI, the toolchain's pin and the Lean build are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| 1: finite keys, contract, two independent stores | `Keys`, `Contract`, `Stores` | `Laws` |
| 1: no functional extensionality for the client theorem | `Clients.same-run` | The core's mode, without hypotheses |
| 2: relation | `agree-empty`, `agree-update` | `same-run`, `only-agreement` |
| 2: normal forms, idempotence, uniqueness, both round trips | `Normal` | `normal-idempotent`, `normal-unique`, `table-round-trip`, `normal-agrees`, `normal-fixes` |
| 2: quotient, induced operations, comparison with tables | `Quotient` | `~-equivalence`, `updateQ`, `to-from`, `from-to` |
| 2: where a set is needed | `values-form-a-set` | `test/refused/CA9B/QuotientWithoutSet` |
| 2: another enumeration | `Enumerations` | `forms-differ`, `other-order-agrees`, `same-size` |
| 3: clients, theorem, two examples, no inspection of states | `Clients`, `Examples` | `test/refused/CA9B/ClientSeesState` |
| 4: the four controls | `Controls`, `Histories` | `RawInverse`, `AppendingIsLawful`, `LengthOfQuotient` in `test/refused/CA9B` |
| Execution boundary | `Script`, `ScriptProof`, `agda/ca9b/` | `agda/ca9b/check.sh`, by hand; `RunsQuotient` |
| What a constraint store must add | `Joint` | `agree-alone`, `not-kept` |

## Decisions, and what was rejected

**The client theorem is about any two lawful stores**, not about lists and tables alone. The proof is no longer for it, and further stores need their laws only.

**Clients are trees with functions after a lookup**, so that an answer can decide anything that follows. The compiled program takes a first-order script and builds such a tree, which keeps the theorem about the program that runs.

**A table is a function, and `rows` is the same table written out.** The function needs no enumeration. Written out, equal cells give equal states without extensionality, and the cost stays bounded.

**The quotient uses the core's relation**, with its builtin equality, so its lemmas aren't proved again. That the relation is a proposition was not needed: `exactly` goes through the table.

**The laws of the operations and the proofs are in different modules.** Agda compiles every module in the core's mode that a program reaches (CA7).

**The driver's own input and output module** repeats three lines of `clients/main/Interact.agda`, since CA8 owns that directory.

## Left open

Client theorems for the interfaces with `pop` and with the raw length. An erased interface to the quotient, as in CA7. Large key types. Everything in section 7 of the report after the counterexample.
