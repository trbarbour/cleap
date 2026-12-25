Base `07edb7d146dd`. The generator there: `Audit/Inventory.lean`, `Audit/InventoryMain.lean`, `Audit/Library.lean`, `Cleap/Category.lean`, `lake-manifest.json`, `lakefile.toml`, `lean-toolchain`.

## One after another, and all at once

| Changes | Orders | Different trees | The union's tree | Is it one of them | Faults | Lines with one owner |
|---|---:|---:|---|---|---|---:|
| #632, #634 | 2 | 1 | `9a5697557239` | yes | 0 | 10 |
| #632, #636 | 2 | 1 | `ea68f6b1fa5e` | yes | 0 | 8 |
| #632, #639 | 2 | 1 | `3ce1ceed8955` | yes | 0 | 8 |
| #634, #636 | 2 | 1 | `6b7057c3b3d7` | yes | 0 | 10 |
| #634, #639 | 2 | 1 | `6701307319bd` | yes | 0 | 10 |
| #636, #639 | 2 | 1 | `ebdca7bac4e5` | yes | 0 | 8 |
| #632, #634, #636, #639 | 24 | 1 | `e0accfba19d4` | yes | 0 | 18 |

`main` after #632 and #634 had really landed: `9a5697557239`, the union of the two: `9a5697557239`.

| Lines of the two lists by member | #632 | #634 | #636 | #639 |
|---|---:|---:|---:|---:|
| `Audit/InventoryExamples.lean` | 2 | 3 | 2 | 2 |
| `Cleap/Bridge/AuditAllImports.lean` | 2 | 3 | 2 | 2 |

## What stood in the two lists before

| Before | The same tree | After one more run | Complaints after the first |
|---|---|---|---|
| the base's | yes | yes | - |
| one member's | yes | yes | - |
| both sides' lines, unsorted | yes | yes | - |
| empty | yes | yes | - |
| a file of another kind | NO | yes | inventory: I4a: ./Cleap/Bridge/AuditAllImports.lean is not what the inventory gives (a merge, or a hand edit): |
| git's conflict markers | yes | yes | - |

## A reviewed change that got lost

| Missing or changed in the joined tree | The generator's complaints | Faults found by comparing with the reviewed heads | The first |
|---|---:|---:|---|
| nothing | 0 | 0 | - |
| #639 dropped whole, with its entries | 0 | 17 | #639: its Audit/examples/Cleap.Bridge.M36Even.entry isn't the reviewed one |
| #639's module and its test dropped, with their entries | 0 | 8 | #639: its Audit/examples/Cleap.Bridge.M36Even.entry isn't the reviewed one |
| one theorem renamed in #639's module | 0 | 1 | #639: its Cleap/Bridge/M36Even.lean isn't the reviewed one |
| the reason in #639's entry shortened | 0 | 3 | #639: its Audit/examples/Cleap.Bridge.M36Even.entry isn't the reviewed one |
| one of #639's scripts dropped | 0 | 1 | #639: its scripts/m36/run.sh isn't the reviewed one |
| a file more, which nobody changes | 0 | 1 | doc/reports/REPORT-M36B.md changed, and no member changes it |
| a module and an entry more, which nobody adds | 0 | 4 | Audit/examples/Cleap.Bridge.I41Made.entry changed, and no member changes it |

## Taking a landing back

| What is taken back | git's conflicts | The tree is the expected one |
|---|---|---|
| the landing of all four, at once | none | yes |
| #632 alone out of the four | Audit/InventoryExamples.lean, Cleap/Bridge/AuditAllImports.lean | yes |
| #634 alone out of the four | Audit/InventoryExamples.lean, Cleap/Bridge/AuditAllImports.lean | yes |
| #636 alone out of the four | Audit/InventoryExamples.lean, Cleap/Bridge/AuditAllImports.lean | yes |
| #639 alone out of the four | none | yes |
| the landing of the first three, after #639 has landed on it | Audit/InventoryExamples.lean, Cleap/Bridge/AuditAllImports.lean | yes |

## Seconds

One run of the generator with its checks and a second run: median 3.1, longest 3.1 of 5. The comparison with the reviewed heads, for four: 3.6.

## What must stay apart

| Change | Refused because | Would git see a conflict outside the lists | Would the generator complain after writing |
|---|---|---|---|
| an extra import written by hand | its own lists aren't what the generator writes | no | no |
| a reason altered in the list only | its own lists aren't what the generator writes | no | no |
| an entry whose lines were never generated | its own lists aren't what the generator writes | no | no |
| a module without its entry | the generator complains of its own head; its own lists aren't what the generator writes | no | yes |
| an entry for a module of another category | the generator complains of its own head | no | yes |
| one module and entry from two changes, byte for byte the same | two members change one path | no | no |
| the generator: `Audit/Inventory.lean` | it changes the generator; rule 5 tests it alone | no | no |
| the generator: `Cleap/Category.lean` | it changes the generator | no | no |
| an audit policy: `Cleap/Bridge/AuditAll.lean` | rule 5 tests it alone | no | no |
| a registration fixture, so the third generated list | it changes a generated list that isn't one of the two | no | no |
| two edits of one source that git merges | two members change one path | no | no |
| an edit of a module that the other change imports | one rebuilds a module that the other changes | no | no |

## The live tool

- `build` on #632 and #634: Conflict(pr=634, why='Audit/InventoryExamples.lean, Cleap/Bridge/AuditAllImports.lean')
- `exactly` on the joined commit: True
- `exactly` on the one whose theorem was renamed: True
- modules that an edit of `Cleap/Category.lean` rebuilds: 781; the live tool lands a change alone from 250

#633 as it was reviewed:

- #633: it changes the generator: Audit/Library.lean
- #633: rule 5 tests it alone: audit (Audit/Library.lean)
