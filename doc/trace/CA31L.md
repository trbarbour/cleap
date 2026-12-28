# Step CA31L: one common index for the forks of a request (28 December)

Source: `doc/TASK-AGDA-CA31.md` (PR 1259), CA31L. Report `doc/reports/REPORT-CA31L.md`. Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`, which has CA30K. New files only, under `agda/clients/CA31L/`, `agda/test/refused/CA31L/` and `agda/ca31l/`, and the step's own `agda/caf3/inventory/CA31L.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from CA31K, another sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Cold forks of one request have a common immutable index version | `Member.family`, `given` | `united`; `cold-family` |
| When one extension can serve every sibling | `served` | `grows`, `request-serves`, `cheaper`, `loses-nothing`, `united` |
| An older version that is still referenced is charged | `others`, `growth` | `given-charge`, `within`; `both-kept`; `OthersForgotten` |
| Two extensions conflict: keep both or rebuild | Both are kept in the pool. `rebuilt` for the other way | `conflict`, `rebuilt`, `rebuilt-few`; `NeitherServes` |
| Identical requests of forks | `run.py`, `loads` | `recorded.txt`, `times.txt` |
| Diverging ones | the same | the same; `goes-on` |
| Requests that look equal and were opened independently | `on-open` begins a family | `apart`, `Akin.one-family`; `recorded.txt` |
| No identity from an answer that happens to be equal | `served` looks at families and identities only | `same-so-far`; `AlikeSoFar` |
| Replies as before | `told`, `history` | `as-expected`, `as-in-CA30K` |
| Independent model, compiled output, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `taken-for-kin`, `with-0`, `forgets-others` | the three refused files, each with its neighbour |

## Audit of the roots

`CA31L.Cover`, `CA31L.Common`, `CA31L.Kept` and `CA31L.Controls`, each at `clients/CA31L/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA31L.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca31l/Main.agda` and `ca31l/Held.agda` are the drivers, with one postulate each for input and output. The second one's postulate also counts objects in memory. No module declares a primitive or binds a builtin. The files under `test/refused/CA31L/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**Who belongs together is known by forking.** A family is named by the session that was opened. Comparing requests was rejected: it costs a pass over both, and two trees can be told apart by their answers only if all are asked. Comparing answers is wrong (`same-so-far`).

**A longer index goes to the siblings at once.** Letting each one take it over when it next asks was rejected. Until then its older index is charged too, and with diverging sessions each of them would keep another one.

**Whom it serves is decided by identity, without a look at the index.** A sibling with the entry that was extended has the same places, and one without an entry has none. So neither loses a place, and that is proved. A test of two indexes for all their places was rejected, since it costs a pass over them and adds nothing if nobody clears (`united`).

**After a conflict both are kept.** It only comes from a member that cleared a part for itself. Rebuilding one index for both is proved to serve both and to need no more room, but it would give the member back what it cleared.

**A clear is for one member, as in CA30K.** A clear for the whole family would lower the charge more often. It would also take places from sessions that didn't ask for it.

**Nobody gives up places for another family.** CA30K's rules could be added. They were left out because its report advises against them where sessions share.

**CA30K's entries, charge and other commands are used as they are.** Without the families, each command but a lookup is CA30K's (`told-bare`), so its theorems are used and not repeated.

## Left open

A member that cleared doesn't come back to the family's index by itself. A clear for the whole family.
