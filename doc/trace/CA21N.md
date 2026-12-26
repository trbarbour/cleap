# Step CA21N: separate draws, from the source (26 December)

Source: `doc/TASK-AGDA-CA21.md`, CA21N, and its common acceptance. Report `doc/reports/REPORT-CA21N.md`. Starting commit `c48309a`, as the brief names it. New files only, under `agda/clients/CA21N/` and `agda/test/refused/CA21N/`, and the step's own lines in `agda/caf3/inventory/CA21N.tsv`. The modules import `Kics`, `Link`, `Meaning`, `Search`, `Translated` and landed steps only. The generator isn't changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private compositional certificate from a small source fragment with arguments and binding | `Split.split`; `parted`, `certificate`, by induction on the landed translation | `accepts` |
| All runtime choice keys lie in the certified regions | `Origin.origin` | `Certified.only-below`, `loose-below` |
| Pairwise disjointness for independent operands | `Split.Own`, `parted`, `Independent.no-key` | `loose-parts`, `wide-parts` |
| The existing loose family | `Certified.loose-parts`, `loose-trees` | for every supply and bound |
| A second generated example with nonconstant arguments | `Programs.wide` | `wide-parts`; `wide-answers` |
| A captured open argument shared across sibling supplies | `Programs.beside`, `captured` | `shared-key`, `not-separate`, `captured-once`; `CapturedArgument`, `SearchedOnce` |
| A dependent bound | CA10F's `triangle` | `refusals`, `dependent`; `DependentBound`, `OwnDrawsOnly` |
| Harmless repeated keys inside one operand | `wide`, with `x + x` | `inside-one-field` |
| A fixed right tree against a family that depends on the left value | `Independent.as-paired` | `keys-apart`, `no-one-tree` |
| Unsupported cases refused conservatively | `split`, its last six clauses | `refusals`; `UnderChoice` |
| A correct fallback to the ordinary search | `Client.by-source`, `client-right`, `once-is-enough` | `dependent`, `fallbacks` |
| A faulty variant that the check detects | `own-draws-only`, `by-name` | `own-draws-wrong`, `by-name-wrong`; `TwoNames`, `OwnDrawsOnly` |
| No generator edits | | the diff |
