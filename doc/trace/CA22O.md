# Step CA22O: one report, indexed keys and the shorter key list together (26 December)

Source: `doc/TASK-AGDA-CA22.md`, CA22O (PR 753). Starting commit `1a04decf47dc6f851fd29c010f96158c1f971e44`, which has CA20F, CA20H, CA21K and CA21L. Report `doc/reports/REPORT-CA22O.md`. New files only, under `agda/clients/CA22O/`, `agda/test/refused/CA22O/` and `agda/ca22o/`, with their lines in `agda/caf3/inventory/CA22O.tsv`. CA15E, CA19F, CA19G, CA20F, CA21K, CA21L, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Single report construction | `Use.quick-with`, on the data type `Search.Made`; `once` as in CA21K | The runner: one report, and one search, whatever is asked |
| Indexed gathering with CA20F's sum support | `Use.sum-keys`, CA21L's `distinct-indexed` on CA20F's `read` | `Right.same-sum-keys`, `same-draw-keys` |
| The solver's index | `Search.Walk` with CA19G's `Tools` | `SearchRight.walk-kept`, `Right.same-made` |
| The selected observation against CA20F | `Use.quick-by`, for every choice of the indexes, every evidence, route and offer | `Right.same-quick`, `same-ask`; settled `same-whole`, `same-outcome` |
| CA19F and CA20F aren't presumed to know the same | The theorems speak of CA20F only | `Controls.landed-says`; refused `SameKnowledge` |
| Gathering and solver indexing separately and together, for joint demand | `Use.Indexes`, two choices | The runner: the savings add up exactly |
| Hinted and ordinary routes, weak guards, small inputs | | `Controls`: `wider-says`, `others-say`, `small-says`; `run.py` |
| A deliberately duplicated report | `Controls.quick-twice`, with `twice-same` | The runner demands two reports and two searches |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA22O/{Search,SearchRight,Use,Right,Controls}` | Verified core | None |
| `clients/CA22O/Program` | Executable support | `Char`, `String` for requests |
| `ca22o/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA22O/*` | Refused | None |

## Decisions, and what was rejected

**The search is written once more.** CA15E's search takes no index, and CA19G's settles skipped subtrees on its way, so it can't tell why a status isn't known. `Search.walk` is CA15E's search with CA19G's tools, and leaves out the two counters that no user reads.

**A data type for the report, and no record.** A match on `made` is one step in the compiled program. This Agda reads a record field by field, and may write the call that makes it out for each.

**The sum's keys are handed on.** CA20F gathers them again for the evidence. Here the evidence and the solver share one list.

**Tools carry their list in their type.** `Tools Γ ks` belongs to the list `ks`. So an index of the keys of all draws can't be given to a solver that has the keys of the sum. The refused file `OtherIndex` shows it.

**CA22L's single test isn't used.** It wasn't on main when this step began. The two changes don't touch each other: CA22L changes how the status is read from a report, and this step how the report is made.

## Left open

Adoption in CA19F or CA20F.
