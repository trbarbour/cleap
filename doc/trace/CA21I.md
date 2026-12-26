# Step CA21I: counting with "x or y", y private (26 December)

Source: `doc/TASK-AGDA-CA21.md`, CA21I (PR 724). Report `doc/reports/REPORT-CA21I.md`. Starting commit `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. New files only, under `agda/clients/CA21I/`, `agda/test/refused/CA21I/` and `agda/ca21i/`, and `agda/caf3/inventory/CA21I.tsv`. It imports landed modules only: CA13H, CA15B, CA15C, CA15D, CA18C, CA18H, CA19C, CA19D, CA20E and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A disjunction of one common and one local literal, private to this step | `Count.Clause`, `Loose` | The types of `common` and `own`; `both-negated` |
| R2. A weighted count by disjoint visible cases | `cases`, `by-common`, `by-own`, `count` | `of-two`; `Overlap` refused |
| R3. Equalities and preset bits are taken into account | The cases keep the old conditions, and CA13H solves them | `known-before`, `decided-on-path` |
| R4. Equal to the explicit tagged enumeration, for the actual noted runtime | `Exact.expanded⁺`, `counted-now` | `exact`, `or-listed` |
| R5. The old count comes back if the constraint is vacuous | `missed`, `by-neither` | `before`, `vacuous`, `only-vacuous`, `old-number` |
| R6. `x or y`, a forced y, an inconsistent branch and a cut | `Controls` | `or-counted`, `known-before`, `inconsistent`, `by-fuel`, `by-status` |
| R7. A uniform multiplier is rejected | `Visible` says what replaces it | `not-uniform`, `two-factors`; `Uniform` refused |
| R8. It is stated what each number counts: paths, visible rows or extensions | Report, section 4 | `three-numbers`; `RowsAsExtensions` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA21I/{Count,Exact,Visible,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA21I/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**Two ordinary alternatives for one clause (R2, R3).** The other way was a disjunction in CA13H's language. The store would then need more than one substitution, and every proof about it would change.

**The cases are cut by the common literal (R2).** Cut by the private one they would be disjoint too. But then a visible row could belong to both cases, and `two-factors` wouldn't say which power it has.

**What is missing is counted, not only tested (R5).** "The clause holds of all completions" would be a hypothesis over a list. The third case is one more call of the solver, and it gives an equation that also holds if the clause isn't vacuous.

**A clause is optional in each alternative (R1).** So a search can have alternatives with and without one, and those without are counted as before.
