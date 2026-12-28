# Step CA32L: a clear only if it gives places back (28 December)

Source: `doc/TASK-AGDA-CA32.md` (PR 1315), CA32L. Report `doc/reports/REPORT-CA32L.md`. Base `be9e3a710e05983cd126d2d6187236abf04083e6`, which has CA31L. New files only, under `agda/clients/CA32L/`, `agda/test/refused/CA32L/` and `agda/ca32l/`, and the step's own `agda/caf3/inventory/CA32L.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Clear an index only when it frees actual places | `clearing`, `given-back` | `gives-back`; `nothing-there`; `CopyFrees` |
| Use CA31L's family membership | `given`, `others`, `served`, as they are | `shared-charge`, `united` |
| Count references to the current version | `keeps`, `keepers` | `only-those-named`; `KeeperRobbed` |
| Budget preservation | no test is needed: the smaller index takes the larger one's place | `within`, `act-sound` |
| Observational reply agreement under the permitted policy changes | `as-command`, `thrifty` | `as-in-CA31L`, `thrifty-same`; `run.py`, the same words at another budget |
| A proper subset of a family | `together` | `proper-subset`; `SubsetFrees` |
| The last reference | the same | `last-reference` |
| Conflicting versions | the same, after CA31L's own clear | `conflict`, `no-conflict` |
| Extra work to choose victims | `keepers` | the column "choosing" of `recorded.txt` |
| A workload where preserving sharing hurts | | `hurts`, `one-by-one`; the third history of `times.txt` |
| Independent model, compiled output, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `two-share`, `three` | the three refused files, each with its neighbour |

## Audit of the roots

`CA32L.Thrift`, `CA32L.Kept` and `CA32L.Controls`, each at `clients/CA32L/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA32L.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca32l/Main.agda` is the driver, with one postulate for input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA32L/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**A clear names its sessions.** If each clear is for one session, a family with two members or more can never give anything back, whoever asks. Three ways out were weighed. The first is to name the sessions that agree. The second is to remember each wish until the last keeper goes. It needs a state for each session, a rule for wishes about different parts, and one for when a lookup takes a wish back. The third is to let one member clear for all. It takes places from sessions that didn't ask. The first was taken: it has no new state, and nobody loses anything without being named.

**Named sessions that don't have the index are passed over.** So a caller may name the whole family. Refusing such a clear was rejected, since after a conflict nobody could name the family any more.

**The smaller index goes to all of them, by CA31L's `given`.** So the family keeps one index, and CA31L's module on longer indexes (`Longer`) proves this case too: it never used that the new index is longer, only that it is right, honest and fits.

**The reply is CA31L's.** To tell that nothing happened would be useful, but then the words depend on the budget and on siblings, and no agreement can be stated. The charge says it.

**CA31L's own clear stays available.** It is needed for a member that wants an index of its own, and only by it can conflicting versions be tested.

**Keepers are counted, not only looked for.** The search could stop at the first keeper. The brief asks for the references, and CA31S's table has this number, so that CA32S can take it from there.

## Left open

Wishes that are remembered. The number of references from CA31S's table (CA32S).
