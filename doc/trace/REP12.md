# Step REP12 (December 2026): which differences in site numbers are harmless

Brief: REP12 in `doc/TASK-LEAN-PARALLEL-478.md`. Report `doc/reports/REPORT-REP12.md`. Tests are in `Cleap/Tests/REP12Sites.lean`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| Eight programs, each with `…Origins` and `…Table` written before the command | item 1: a choice-free helper before a choice, after it and in one field; one that allocates; a shared binding; two fresh calls; a frozen origin table | `…_runs` (every level, every list), `Table.holds`, `decided` |
| `Plan`, `numbered`, `skipping`, `trP` | item 2: the two static allocation descriptions, as data beside one term | `trP_numbered`; the generated queries are `planned e (gen e) n` by `rfl` |
| `sites`, `sitesOf`, `By` | item 2: the correspondence, from the term and the numberings alone; Q22 | no level, map or answer among its arguments |
| `Distinct`, `OneToOne` | item 2: injective on live identities, decided | `Distinct.oneToOne`; `joined`, `clash` refused |
| `Before`, `Increasing` | item 2: the order that is kept | `Increasing.keeps`; `swapped_order` |
| `Sites.under` | item 2: the action on path suffixes; D11 | `sites_under` |
| `partner`, `moveMap`, `Maps` | item 2: translation of a partial decision map; an unmapped demand gives `none` | `moveMap_maps`, `moveMap_of_maps`, `moveMap_reached`; `short_not` |
| `Moved`, `Moved.step` | item 3: one demanded step; D24, D33 | proof |
| `FollowsBy`, `FollowsBy.run`, `FollowsBy.run_places` | item 3: waiting place, value, events and unused input | proof, for every list |
| `movedReading` | item 3: answers and traces one to one | proof |
| `follows_skipping` | item 3: a numbering that skips pure calls | proof for every term, at every level |
| `no_relation`, `no_oneToOne`, `exists_relation` | item 3: which differences a relation erases, exactly | `joined_none`, `split_none`, `fork_none`, `turned_none` |
| `follows_iff` | item 4: the identity-sensitive theorem unchanged, and the case of equality | proof; `#logic_follows` still refuses five of the eight programs |
| Axioms: `propext` and `Quot.sound` at most | L13, D29 | `#print axioms` in the three modules, `scripts/classical-free/REP12.txt` |
