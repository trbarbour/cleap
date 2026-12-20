# Step I4a: generated import blocks and the inventory's examples as data (20 December)

Source: thread "Cut integration cost per PR"; Fable's ruling of 20 December (I4 scope, and its addendum U′ on union merges). Rules: `doc/CHECKS.md`, "Integration rules", rule 4.

| Change | Requirement | Verified by |
| --- | --- | --- |
| `Cleap/Bridge/AuditAll.lean`: the hand import list replaced by a block generated from the inventory (`auditJobImports`) | integration rule 4: no hand list at a single append point; C2, C5 unchanged (the audit sees the same modules) | CI1 (`lake exe inventory` fails on a stale block); `lake build` (AuditAll's pinned verdicts) |
| `Cleap/Bridge/E5Fixtures.lean`: aggregator of `Cleap/Bridge/E5Fixtures/<Generator>.lean`, imported by `E9Tests` | CR1 (J3: `#registration_complete` sees every fixture); a new generator's fixture no longer edits `E5Registration.lean` | CI1; `#registration_complete` |
| `Audit/InventoryExamples.lean`: `exampleModules` alone, between entry markers; `lake exe inventory --write` sorts and drops exact duplicates | integration rule 4; CI1's H1/H2 unchanged | `#guard` self-tests of `replaceBlock`, `normaliseEntries`, `replaceEntries`; `Audit/InventoryTests.lean` (sorted) |
| `.gitattributes`: `merge=union` on those three files only | Fable U′: union only where a tool regenerates or normalises the result and a check fails on a bad union | demo below |

**Acceptance** (Fable's condition, run in a scratch clone). Two branches from one `main` each added a test module, its inventory entry and an E5 fixture module; after one merged, the other merged `main` with no conflict, and `lake exe inventory --write` (one re-run) made CI1 pass. The same held with an empty generated block (the first two fixtures adjacent). A branch that deleted a module, merged against one that added a neighbour, had the deleted lines brought back by the union; CI1 then failed with H2 ("listed but no such module exists") until they were removed by hand, as the ruling requires.
