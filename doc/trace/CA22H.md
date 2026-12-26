# Step CA22H: the number of open requested keys (26 December)

Source: `doc/TASK-AGDA-CA22.md`, CA22H. Report `doc/reports/REPORT-CA22H.md`. Base `cf83846ae29528ce7e2e739ab03a8aba67974fe8`. New files only, under `agda/clients/CA22H/`, `agda/test/refused/CA22H/` and `agda/ca22h/`, and the step's own `agda/caf3/inventory/CA22H.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| An indexed representation of the still-open distinct keys, from a requested word and presets | `Index.Index`, `start` | `Exact.start-need` |
| Agreement with `need` initially and after each consistent draw | `start-need`, `draw`, `tracks-need` | Accepted for all requests; consistency isn't needed |
| Repeated, preset and unrequested keys | No condition on the key in `draw` | `repeated`, `preset`; `run.py` counts each kind |
| Use for weights on CA20C routes | `left-open` | `weighed`, against `Ends.ends` |
| Preserve first occurrence if exposing an enumeration | None is exposed | Report, section 3 |
| Compare full recomputation with updating | `run.py`, engines `u` and `r` | `recorded.txt`, `times.txt`, `raw.csv` |
| Construction, allocation, decisions under branch rollback | Loads with no draw, in a row, and in a full tree | As above |
| Detect accidental leakage between siblings | `Controls.leaking` | `not-one-index`, `LeakingSibling`; `run.py`, engine `x` |
| Long identifiers, a wide word with few distinct keys, an all-distinct control | Three loads of `run.py` | As above |

## Audit of the roots

`CA22H.Index`, `CA22H.Exact` and `CA22H.Controls`, each at `clients/CA22H/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA22H.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca22h/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA22H/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**A tree over digits, not a list of the open keys.** A list would keep the order of first occurrence, but each draw would compare the drawn key with every open one. The tree follows one key.

**The number at each node, not a count of the tree.** Reading the number then takes one step at an end of a path.

**A value, not a table that is changed and restored.** Restoring is where one side of a split could disturb the other. With a value that error can't be written unless the index is passed on, as `leaking` does.

**The invariant is about a set of closed keys.** `Stands` takes any set, because the proof about the word closes its keys one by one, and that is no list of decisions.

## Left open

An index that keeps first occurrence, for a selector. Shorter chains for long shared beginnings.
