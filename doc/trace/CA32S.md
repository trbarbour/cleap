# Step CA32S: clears that give places back, over a map and a table (28 December)

Source: `doc/TASK-AGDA-CA32.md` (PR 1315), CA32S, after K and L. Report `doc/reports/REPORT-CA32S.md`. Base `33ff65d11db3000fb0dd6d167f9bc39cef54593b`, which has CA32K and CA32L. New files only, under `agda/clients/CA32S/`, `agda/test/refused/CA32S/` and `agda/ca32s/`, and the step's own `agda/caf3/inventory/CA32S.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The reference-aware policy over the indexed pool | `indexed`, `on-together`, `given-back` | `act-same` |
| Where the required family information is available | `others-in` from the table, `given-up` from the map, families from the sessions | `others-right`, `all-counted` |
| Scan agreement under the same policy | `Same`, `Along` | `told-same`, `total-same`; `run.py`, both ways on 8,540 histories |
| Repeated clears | | `repeated`, `given-back-once`; `ClearedInVain`; two histories of `times.txt` |
| Last release | | `released-last`, `smaller-released`; `OthersForgotten`; one history of `times.txt` |
| Replies-only residency | `acts-by`, with CA32K's `onward` | the column "live MB" of `times.txt`, for replies only and with the charge |
| Budget, and CA31L's words | | `total-within`, `as-in-CA31L` |
| Independent model, compiled output, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `names-counted`, `alone-in-row`, `three` | the three refused files, each with its neighbour |

## Audit of the roots

`CA32S.Indexed`, `CA32S.Agree` and `CA32S.Controls`, each at `clients/CA32S/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA32S.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca32s/Main.agda` is the driver, with one postulate for input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA32S/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The keepers are computed from the row, by taking the named sessions off.** To look through the family's members was the other way. It needs a map for each family, which no landed step has. The row is there already, and taking off costs only the names.

**A name that was looked up is dropped from a temporary map.** The names could be sorted, or a set of seen names kept. Dropping needs no new structure, and CA32K's lemma on `drop` proves that the rest of the count is about the rest of the sessions. To ask callers for distinct names was rejected: then a mistake of a caller would take places from a session that wasn't named.

**The acts, and the decision when a clear is made, are CA32L's own** (`Act`, `clearing`). So both ways can't differ in the policy, only in how the keepers are found.

**The proof goes over CA32L's list and not over a new model.** So budget, words and soundness are had from CA31L and CA32L, and nothing is proved twice.

**`onward` stays.** Without it the table is put off if only replies are wanted, and it holds on to old sessions, which CA31S and CA31K had met.

## Left open

A map for each family, so that an index is handed out without a pass over all sessions. Wishes that are remembered (CA32L).
