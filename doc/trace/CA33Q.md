# Step CA33Q: first decisions in the words of the source (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33Q and its acceptance (PR 1378). Report `doc/reports/REPORT-CA33Q.md`. Starting commit `f27d4f0a`, which has CA33A and CA33B. New files only, under `agda/clients/CA33Q/`, `agda/test/refused/CA33Q/` and `agda/ca33q/`, and the step's own lines in `agda/caf3/inventory/CA33Q.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The guide's translated search | `tree-at`, from `CA33A.Linked.program` | `same-tree` |
| Connected to the residual loop theorem | `mapped`, `certified-mapped` | their types |
| Where the translation exposes the keys | `short-at`, `long-at`, `draws-apart`; report, section 4 | `same-tree` |
| Back to the declaration | `found-is-yielded`, `yielded-is-found` | their types |
| Arbitrary source-level presets need a mapping | `names-at`, `found`, `no-list-for-all` | `wrong-bound`, `not-this-tree`; `WrongBound`, `LastAnswer` |
| The wrong supply changes the answer | `wrong-supply`, `right-names` | `WrongSupply` |
