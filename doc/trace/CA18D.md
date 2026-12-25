# Step CA18D: drawing bits under repeated and already decided keys (25 December)

Source: `doc/TASK-AGDA-CA18.md`, CA18D, and "Common acceptance". Report `doc/reports/REPORT-CA18D.md`. Starting commit `e246aad5`, as the brief names it. New files only, under `agda/clients/CA18D/`, `agda/test/refused/CA18D/` and `agda/ca18d/`, and the step's own lines in `agda/caf3/inventory/CA18D.tsv`. The modules import `Kics` and the landed `CA14C`. The script also uses four small helpers of CA11E's script.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Extend the CA14C path specification privately | `Paths.result-rows`, from CA14C's `all-paths` | `distinct-need`, `distinct-models` give CA14C's case back |
| Draws still precede deterministic guards | CA14C's `program`, imported and unchanged | `closure.txt` |
| Charge only distinct initially open keys | `Word.need`; `listed-open`, `open-listed`, `listed-once` | `one-decided`; `LengthAsCost` |
| Enumerate by first unseen key | `Word.open-keys`, `Keyed.spread` | `first-seen` |
| The budget split | `Order.ordered`, `short`, `at-every-fuel` | `one-short`; `OneUnitShort`; the script at every fuel |
| Order | `Order.ordered`, `Keyed.answers-rise` | `both-words`; the script |
| Inverse maps between successful paths and consistent full position rows | `Paths.row-path`, `paths≅rows`; `Order.positions` | `its-path`, `no-path`; `InconsistentRow` |
| Keep duplicates in the position vector | A row has a bit for each position; `Aliases` | `both-words` |
| Does lexicographic order on those vectors preserve the order? | Yes: `Keyed.by-key`, `Order.walk-fitting` | `by-name-falls`; `OrderByName` |
| Replay the finite experiment independently | `draws.py`, `experiment` | 13,662 searches by Agda, the review's four figures |
| Empty word, all preset | | `empty-word`, `all-preset`, `later-wins` |
| Conflicting guard | | `against-decision`, `against-repetition` |
| Reversed first occurrences, one unit short | | `both-words`, `one-short` |
| Mutate the cost to word length | `draws.py`, `mutants` | `not-by-length`; `LengthAsCost` |
| Independently forget alias consistency | `draws.py`, `mutants` | `not-without-alias`; `ForgottenAlias` |
| No solver readout or CA15A dependency | Imports of `Kics` and CA14C only, without a solver | `closure.txt` |
