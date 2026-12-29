# Step CA33L: clears that are remembered (29 December)

Source: `doc/TASK-AGDA-CA33.md` (PR 1378), CA33L. Report `doc/reports/REPORT-CA33L.md`. Base `5a3df3da925f27308e7ec899c02aec2e32423e3e`, which has CA31L and CA32L. New files only, under `agda/clients/CA33L/`, `agda/test/refused/CA33L/` and `agda/ca33l/`, and the step's own `agda/caf3/inventory/CA33L.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Deferred individual clear requests, CA32L unchanged | `Wish`, `step`; `keepers` and `clearing` are CA32L's | `as-thrifty` |
| Bind each wish to a version | `Wish.version`, `askers`, `agreed` | `remembered`; `version-counts`, `StaleWish` |
| Cancel or expire it on use | `after-lookup`, `without` | `used-again`; `used-first`, `UsedAgain` |
| Cancel or expire it on replacement | `replaced-if`, `beyond` | `remembered`; `replaced` |
| A still-valid request reclaims places when the last blocking sibling leaves | `on-leave`, `settle` | `last-one-goes`, `given-back-when`; `early` |
| Without clearing an unrelated version | `given`, by CA31L's rule | `Given-back.spared`, `untouched`; `other-family` |
| Conflicting wishes | `common` | `agreed-inside`, `Given-back.asked`; `apart`, `nested`, `ApartFrees` |
| Re-use before release | `after-lookup` | `used-first`; the fourth history of `times.txt` |
| A workload where remembering wishes costs more than it saves | | the third and the fifth history of `times.txt` |
| Compare actual reclaimed places with both landed policies | `Program`, ways `o`, `t` and `w` | "places given back" in `recorded.txt`; `not-always-less` |
| Independent model, compiled output, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `two-share`, `both-sides` | the three refused files, each with its neighbour |

## Audit of the roots

`CA33L.Wishes`, `CA33L.Bound`, `CA33L.Kept`, `CA33L.Reclaim` and `CA33L.Controls`, each at `clients/CA33L/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA33L.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca33l/Main.agda` is the driver, with one postulate for input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA33L/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**A version is an entry.** CA30K gives each new index a new identity, and no identity is used twice. So a wish that names an entry can't be mistaken for one about a later index, and nothing has to be compared. To bind a wish to the content was rejected: two versions can have the same places.

**Every lookup ends the wish of its session,** also one that adds nothing. To end it only if the index grows was weighed. But a session that uses its index shows that it wants it, and the brief asks for an end on use.

**A fork doesn't end the wish.** The new session has none, so the version is kept as long as it is there.

**Wishes about dead versions are dropped, though they would do no harm.** The version check alone makes them harmless (`by-version`). Dropping them bounds what is remembered by the number of sessions, and `remembered` states it.

**What goes is what all give up.** To take the newest wish, or the first one, clears places that somebody wants. To wait until all parts are equal gives back less. The common part of two ways is the longer one, if the shorter one is its beginning.

**One wish for each session.** With several, what a session gives up is a union of parts, and what goes is an intersection of unions, which can't be named by one way.

**The rest of a larger wish isn't carried over to the new version.** It would be safe, since the smaller index lies in the old one. But then a wish outlives its version, against the brief, and `remembered` would need a second reason for each wish.

**The smaller index is handed out in place, not from the front.** After a release no session asks, so none should be moved, and the names stay in order. The proof takes the clear for CA32L's own in a pool with one more slot, in which the first holder of the version stands once more in front. That costs nothing, since an entry is charged once. So `back-sound` of CA32L gives all that is needed.

**The wishes are made up after each command** (`with-wishes`). Compiled code put them off otherwise, and kept old versions alive.

## Left open

The index in place of the scans, and a count of wishes for each version (CA33S). A rule that tells when a granted clear isn't worth it.
