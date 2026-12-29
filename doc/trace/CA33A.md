# Step CA33A: from the guide's declaration to its answers (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33A and its acceptance (PR 1378). Report `doc/reports/REPORT-CA33A.md`. Starting commit `5a3df3da`. New files only, under `agda/clients/CA33A/`, `agda/test/refused/CA33A/` and `agda/ca33a/`, and the step's own lines in `agda/caf3/inventory/CA33A.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The guide's actual declaration | `CA31A.Stock.joined` | `ca33a/section6.py`: equal by `refl` to the text of section 6 |
| Through the CA11H translation relation | `joinedᵗ`, `translation-of`, `certified` | their types; `ChangedConnector` |
| To CA32A's theorem | `shown≅`, `certified-shows≅`, `ordered-and-linked` | their types |
| What reflection already certifies | report, section 3 | `declared`; `ForgedEntry` |
| Source meaning, tree and observation apart | `joined-yields`, `tree≅`, `shown≅` | `CutIsNotAll` |
| The equation is no premise | it is the result of `joined-yields` | its type has no premise |
| A changed connector is refused | `other-connector` | `ChangedConnector`; `without-long-pieces` |
| A wrong supply is refused | `at-the-guide's-supply` | `WrongSupply`; `supply-matters` |
| The strongest link if order is lost | `same-answers`, `no-order` | `backwards-is-linked`, `two-orders` |
| CA32A for order | `ordered-and-linked` | its type |
