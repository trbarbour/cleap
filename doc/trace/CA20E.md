# Step CA20E: counting the runtime's completions, with private bits (26 December)

Source: `doc/TASK-AGDA-CA20.md`, CA20E; `doc/REVIEW-AGDA-AFTER-653.md`. Report `doc/reports/REPORT-CA20E.md`. Base `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`. The branch starts at `3c559b9`, whose `agda/` is the same. New files only, under `agda/clients/CA20E/`, `agda/test/refused/CA20E/` and `agda/ca20e/`, and the step's own `agda/caf3/inventory/CA20E.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from another CA20 package or an open branch, CA20C included.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA19C's noted results with CA19E's weights | `Count.runtime`, `rows-left` | `Readout.runtime-size` |
| A CA19D alternative at each successful position | `Found`; any attachment by `any-answers` | `one-answer` |
| Weighted sum after local removal = tagged length before it | `runtime-size` | Accepted for all programs, fuels and conditions; three faults in `Count` refused |
| Visible reindexing and branch tags | CA19D's `narrow` in `rows-before`; `by-tag` | `widths-counted`, `TagsMerged` |
| This fuel against eventual totals | `Fuel.more-fuel`, `final`, `enough`, `eventual` | `by-fuel`, `owed-by-cut`, `not-always-final`, `CutAsFinal` |
| What follows from `one-position` | `Distinct.one-owner`, against `readout-once` | Report section 4; `seen-alike`, `not-by-value` |
| Different local widths | `widths` | `widths-counted`, `widths-listed` |
| A local bit fixed by a visible one | `fixed` | `FixedAsFree` |
| Identical returns | `same-twice` | `same-twice-counted` |
| A cut | `cut-left` | `by-status`, `by-fuel` |
| One global factor fails | `no-one-factor` | `OneFactor` |
| `x or y` with y local violates uniformity | `or-numbers`, `no-alternative` | Accepted, for every alternative |

## Audit of the roots

All five are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`: `CA20E.Count`, `CA20E.Readout`, `CA20E.Fuel`, `CA20E.Distinct` and `CA20E.Controls`, each at `clients/CA20E/<name>.agda`. Beside each other they reach `Kics.Base`, `Kics.Bag`, `Kics.Outcome`, `Kics.Runtime`, modules of CA13H, CA15B, CA15C, CA15D, CA18C, CA18H, CA19C, CA19D and CA19E, and the builtin modules `Agda.Primitive` and `Agda.Builtin.` `Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma`, `Unit`. Nothing is excluded. The files under `test/refused/CA20E/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The answers bring their alternatives.** CA19D's programs return an alternative with each value, so the noted program returns tag, value and alternative together. A separate list of alternatives would have to be kept in step with the runtime's list.

**The factor is a number for each answer.** A factor for the search was rejected (`no-one-factor`).

**The caller's conditions come after the removal in the number.** They then never see a private bit. That this is right is CA19D's `removed-narrow`.

**Distinctness by position, and not by tag.** `one-owner` doesn't look at the tag. So the claim also covers readouts that forget it but keep the common bits.

**`eventual` is the number at fuel n.** It needs no limit and no second definition, because `settled` proves that more fuel changes nothing.

## Left open

Tests other than conditions together with private bits. Alternatives whose number of completions depends on the visible bits. Keys that repeat.
