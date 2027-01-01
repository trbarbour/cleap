# Report: step CA38P (what the clients need to know about the selection)

1 January 2027 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA38.md` (PR 1701), CA38P · Trace [`doc/trace/CA38P.md`](../trace/CA38P.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38P/`](../../agda/clients/CA38P), [`agda/test/refused/CA38P/`](../../agda/test/refused/CA38P), [`agda/ca38p/`](../../agda/ca38p)

## 1. Answer

**Three public statements can replace every private name.** CA37A, CA37B and CA37Q reach 13 private definitions by reflection. Their route and reply theorems follow from one statement for each of three landed functions (`Facts`):

| Function | Statement |
| --- | --- |
| `names?` (CA35B) | it gives the list of the proposed answers if the proposal passes the test, and nothing otherwise |
| `from-plan` (CA36A) | after a refusal of names and of CA35B's guard it takes the request's first exclusion that works |
| `decide` (CA36A.Wider) | without names it takes the first unwanted pair that works |

- **Public types alone aren't enough.** They say that an answer is right, but there can be two right answers. For each of the three functions `Blocked` has another answer of the same type that gives another route.
- **CA37B needs no new statement.** Its three private lemmas follow again from CA35B's public ones (`Reply`).
- **In disposable copies** with the three statements beside their functions, the clients check unchanged, byte for byte, after every private name was changed and after the code was changed. Without the statements the new names break all three clients, and the changed code breaks CA37A and CA37Q.

Nothing is installed. Putting the statements beside the functions would change CA35B and CA36A, which this package may not do.

## 2. The 13 private names

| Client | Private definitions reached | Now |
| --- | --- | --- |
| CA37A | `say`, `same?`, the last step of `names?` (CA35B.Language); `try` (CA36A.Select) | statements 1 and 2 |
| CA37B | `tested-rows`, `branches-ended`, `if-apart-ended` (CA35B.Run) | proved again in `Reply` |
| CA37Q | `up-to`, `try-pair` and its two steps, the last step of `decide` (CA36A.Wider); `unsaid` (CA37B.Choose) | statement 3; `unsaid` isn't needed |

**One of them runs.** CA37A's `agrees` uses `same?`, a test whether two truth values are equal, so the compiled selection depends on a private name too. In the copies CA37A has two clauses of its own for it.

## 3. What is proved

All of it takes `Facts` as an argument, and names no private definition.

- **The table gives what `names?` gives** (`from-the-table`).
- **The cheap routes are the landed ones:** `quick-is` for CA37A, `wide-is` for CA37Q.
- **The replies are the same at every fuel** (`cheap-reply`, `wide-reply`), for every strategy. CA37B's promises and its bound on fuel carry over (`kept`, `settles`), and no route still means a proof of refusal (`refusal-of`).
- **The statements hold of the landed code** (`facts`). Only this module uses the private names.

**In the repository, `Route` still imports landed modules that read private names,** because the running code of CA37A stands in the same modules. Only the copies show that the dependence is gone.

## 4. The copies

`ca38p/copies.py` makes them. The seconds are for checking the changed files again and all that reads them, on a machine with 4 cores and nothing else large running.

| Copy | The three landed files and their readers | CA37's callers and controls | CA38P | Result |
| --- | --- | --- | --- | --- |
| landed, with one more comment | 23 s | 44 s | 12 s | checks |
| private names changed | 23 s | | | all three clients fail |
| code changed | 24 s | | | CA37A and CA37Q fail |
| statements beside the functions | 24 s | 46 s | 11 s | checks |
| the same, private names changed | 24 s | 46 s | 11 s | checks, clients unchanged |
| the same, code changed | 24 s | 48 s | 11 s | checks, clients unchanged |
| the same, with a fault | 14 s | | | CA36A.Wider fails, at its statement |
| the fault without that statement | 24 s | | | CA36A.Wider checks; the clients lack the statement |

- **With the code changed, the landed clients fail at the first change,** the test on two truth values. What the other changes alone would do to them wasn't tried.
- **The fault in the last two copies** is a loop that takes the later of two pairs. Its type is still right, so CA36A.Wider checks without the statement. With the statement the fault shows in the file that has it.
- **A change of the code can need a change in the proof beside it.** It did for the test on truth values and for the loop over numbers. No client file changed.
- **Four local functions had to get a name** in the copies: the last step of `names?`, the two steps of `try-pair` and the last step of `decide`. A proof outside can't name a function of a plain `where`, not even in the same file.

**Audit closure.** CA37Q's caller reaches 206 modules. Ten of them use reflection, and three of those are the `Hidden` modules. In the copy it reaches 209, and seven use reflection. These seven are the same in all clients (`Kics.Lift`, `CA19F.HandOver` and five of `Link`).

**Lines.** In the copy the three landed files grow by 229 lines. The client files of CA37A and CA37Q lose 357, and `Route` has 218. So the gain is not in length or checking time. It is that the proofs hold when the selection's code changes.

## 5. What still depends on the sources

- **Public names:** `names?`, `split`, `splits`, `plan`, `from-plan`, `select`, `without`, `guarded`, `decide`, `choose`, and the vocabulary of requests.
- **Public functions that the proofs compute with:** `meant`, `holds`, `split`, `plan`, `select`, `propose`, `keeps` and `every`. The statements say which answers are proposed in terms of `propose`. Another way to propose would be another statement.
- **`plan` has to compute** once `names?`, `split` and `splits` are known. The copies restructure it, and the proofs still hold.
- **The order of the answers** is part of the first statement, because a route has a list and the search asks in that order.

## 6. Limits

- **Smallest** means: one statement for each function, and none can go, by `Blocked`. It isn't proved that no weaker statement would do.
- **Replies need less than routes, perhaps.** A search in Python, by hand and not kept, went over every condition with x up to 3, targets up to 11, z up to 1 and fuel up to 6. It found no two working guards with different outcomes. That isn't proved, and nothing here uses it.
- **The changed code is one example,** with four changes: the test, the plan, the loop over exclusions and the one over numbers.
- **Two refused files,** each with an accepted twin: `TalkativeNames` and `LaterExclusion`.

## 7. Reproducing this

- **File roles:** `Statements` has the three statements, `Holds` their proofs for the landed code, `Route` the routes, `Replies` the replies, `Reply` CA37B's three lemmas, and `Blocked` the other answers of the same types.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca38p/roots.txt)`. Inventory: `agda/caf3/inventory/CA38P.tsv`.
- **The copies:** `python3 ca38p/copies.py DIR` in the toolchain's shell, by hand, about 18 minutes. Its output is in `agda/ca38p/recorded.txt`. CI doesn't run it.
- **The study's whole check:** `CLEAP_AGDA_BASE=ee6f58ca95016c5ff6ebb078d4919f7ee78657e3 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption.
