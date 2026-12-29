# Step CA33K: a map from each family to its members (29 December)

Source: `doc/TASK-AGDA-CA33.md` (PR 1378), CA33K. Report `doc/reports/REPORT-CA33K.md`. Base `5a3df3da925f27308e7ec899c02aec2e32423e3e`, which has CA32S. New files only, under `agda/clients/CA33K/`, `agda/test/refused/CA33K/` and `agda/ca33k/`, and the step's own `agda/caf3/inventory/CA33K.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private membership index for each family | `Group`, `members-of`, `join`, `leave` | `Fits`; `joined-as-born` |
| Consistent with the session map after open, fork, release, extension and named clear | the cases of `by-family` | `join-fits`, `leave-fits`, `each-fits`, `always-fits` |
| Consistent with the charge table | `Ledger`, `new-entry` with `total-along` | `Alike`, `charge-same`; `GroupCounted` |
| Preserve replies | the decisions are CA32S's | `told-same`, `as-in-CA31L`; `run.py`, both ways on 8,540 histories |
| Avoid scanning unrelated families on extension | `along`, `total-along`, and the rows in a map | `walk-short`; the columns "handing out" and "rows" of `recorded.txt` |
| Duplicate names | `given-up` of CA32S, as it is | `named-again` |
| Stale members | `leave`, `keep-group` | `stale-names`, `no-empty-group`; `NameLeft` |
| Last release | the same | `last-one`, `beginner-goes` |
| One large family and many independent families | | the histories of `times.txt` |
| Maintenance cost on small histories | | 2 and 32 sessions in `times.txt`, with a fork and its release 2,048 times |
| Independent model, compiled output, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `come-and-go`, `handed-by`, `after-both` | the three refused files, each with its neighbour |

## Audit of the roots

`CA33K.Families`, `CA33K.Groups`, `CA33K.Agree` and `CA33K.Controls`, each at `clients/CA33K/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA33K.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca33k/Main.agda` is the driver, with one postulate for input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA33K/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The names of a family stand in a map with the paths of the sessions.** A list of names was the first idea. Then each member costs a search and a change in the map of sessions, a release passes over the list, and a name could stand there twice. With the same paths the two maps are walked together, and a name can't be there twice.

**The sessions stay in one map.** To keep each family's sessions in a map of its own was the other design. Then a command must first find the family of a name, by one map more, and CA32S's pool would be another one. Here the pool is equal to CA32S's, so its theorems hold without a new proof.

**The rows went into a map as well.** The brief asks for an extension that doesn't scan unrelated families. A list of rows has a row for each of them.

**Families are derived from the sessions, and that is proved, not assumed.** `Fits` is one equation, for each family and each path. It says both that nobody is missing and that nobody stale is there.

**Two passes when an index is handed out,** one to change and one to count. One pass that does both returns pairs, which a compiled program puts off. It was not tried, since the walk is short already.

## Left open

Wishes that are remembered (CA33L).
