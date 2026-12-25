# Step CA15A: solving with the store gives the search's paths (25 December)

Source: `doc/TASK-AGDA-CLP.md`, CA15A; `doc/REVIEW-AGDA-THROUGH-621.md`, which accepts CA14C as the specification. Report `doc/reports/REPORT-CA15A.md`. Base `e246aad5c507151036597e348246ab60e8d795b5`, selected by the coordinator. The branch starts at `b5119ef`, which adds planning documents only. New files only, under `agda/clients/CA15A/` and `agda/test/refused/CA15A/`, and the step's own `agda/caf3/inventory/CA15A.tsv`, which the live gate requires. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from an open or parked branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA14C stays the specification | `CA14C.Program`, `Paths`, `Contract` are imported unchanged | The audit's module list |
| Translate its conditions and context into CA13H problems | `Translate.problem`, `age`, `row`, `aged` | `three-solved`, `ages` |
| Satisfaction in both directions, with the reversal of age and key order | `same-meaning`, `rows≅`, `look-row` | `YoungestFirst` |
| Solving and reading out lists the paths' rows | `Solve.in-order`, `rows-exact` | `unequal-solved` |
| Compose `same-list` with CA14C's theorem | `read-out`, `in-order`, `path≅position` | Accepted |
| Two inverse maps for paths and models | `path≅member`, `path≅position` | `there`, `and-back` |
| Order separately, with a permutation if required | None is required (`same-rows`). For other orders `Reorder.permutation` | `other-list`, `moved`, `OtherOrder` |
| The fibre above a visible result | `Client.fibre`, `fibre-listed`, `visible-copies` | `kept`, `kept-search` |
| Mapping keeps multiplicity, removing repetitions loses it | `fibre-listed` | `agree-twice`, `agree-once`, `lost`, `HiddenBeforeReading` |
| Zero variables, unsatisfiable, hidden bit, reordered keys, equal returns, fuel one below | Report §6 | By `refl` |
| Unbounded agreement doesn't give a bounded status | `no-transfer` | `one-below`, `ShortFuel` |
| Exactly which clients | `keys-exactly`, `outcome-exactly`, `answers-exactly`; report §§1, 4 | `not-repeated`, `not-decided`, `RepeatedKey` |

## Audit of the roots

All five are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`: `CA15A.Translate`, `CA15A.Solve`, `CA15A.Client`, `CA15A.Reorder` and `CA15A.Controls`, each at `clients/CA15A/<name>.agda`. Beside each other they reach `Kics.Base`, `Kics.Bag`, `Kics.Outcome`, `Kics.Runtime`, CA13H's `Language`, `Store`, `Brute`, `Enumerate` and `Query`, all six modules of CA14C, and the builtin modules `Agda.Primitive` and `Agda.Builtin.` `Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma`, `Unit`. Nothing is excluded. The files under `test/refused/CA15A/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The first draw is the oldest unknown.** The other choice needs no change to the unknowns' names, since both contexts are built alike. But then the listing is in another order, and the status theorem no longer applies to it. `Reorder` covers every other order for clients that only count.

**The translation may give no problem.** One could write a false constant as `x ≠ x`. With zero unknowns there is no `x`.

**The rows are compared as lists first, and the correspondence of paths follows.** Proving the correspondence alone would have left the order and the status open.

**The converse is proved for the keys and the fuel.** The brief asks for exactly which clients. A list of sufficient conditions wouldn't say that.

## Left open

Draws that depend on an earlier test. Conditions outside CA14C's language. Whether solving is cheaper for any client.
