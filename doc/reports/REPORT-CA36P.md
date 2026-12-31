# Report: step CA36P (large amounts after answers that are taken first)

30 December 2026 · Claude for Timothy Barbour · Brief: CA36P in `doc/TASK-AGDA-CA36.md` (PR 1571) · Builds on [CA35A](REPORT-CA35A.md), [CA35P](REPORT-CA35P.md), CA34P and CA31B · Trace [`doc/trace/CA36P.md`](../trace/CA36P.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36P/`](../../agda/clients/CA36P), [`agda/test/refused/CA36P/`](../../agda/test/refused/CA36P), [`agda/ca36p/`](../../agda/ca36p)

## 1. Answer

**With 10⁹ due and answers taken first, a reply takes 5 ms, which is what starting the program takes.** CA35A's client needs 2.6 s for 10⁷ and was stopped after 10 s for 10⁹. The replies are proved to be the same.

**For CA35A's client one change is enough: the caller's number goes into the route.** That client counts only the keys that the sum reads, and the amount isn't among them. So CA35P's shorter list isn't needed there.

**For GivenAmount after answers the shorter list is needed, and it stays right.** Decisions never change a numeral.

This is a private study. `CA19F.GivenAmount` still takes no answers.

## 2. The caller

`Amount` is CA35P's: `number (n , proof)`, or `computed`.

| Function | What it is | With `computed` |
| --- | --- | --- |
| `settle` | CA31B's client, with a path | CA35A's client |
| `first` | What is known before anything is settled | CA28O's |
| `hunt` | CA31Q's client, which looks for a path | CA31Q's |
| `ask-after`, `quick-after` | GivenAmount's functions after decisions | The installed client after decisions |

## 3. Which lists must be the same

| Client | Keys it counts | Must they be the same? |
| --- | --- | --- |
| `settle`, `first`, `hunt` | Those of the sum | They are, by definition. Only the route changed |
| `ask-after` | Those of all draws, after the decisions | **Not for the settled outcome.** The solver may have any list, if the status is priced by a landed one (`any-list`) |
| `quick-after` | The same | **Yes.** What is said at once depends on how many keys there are |

**The list must be the one from after the decisions.** The list from before still has the decided keys. In the closed case `old-list` it tells "not known" where the right one tells "ended". The settled outcome is the same.

**The amount can be left out if it is a numeral after the decisions** (`list-if`). A number that the caller gives is one before and after (`list-after`).

## 4. What is proved

For every offer, supply, environment, amount, solver budget, fuel, path and all decisions:

| Statement | Name |
| --- | --- |
| **`settle` is CA31B's client, and gives the ordinary search's outcome:** rows, order, repetitions, status | `settle-same`, `settle-right` |
| `first` and `hunt` are the landed ones | `first-same`, `hunt-same`, `hunt-right` |
| **For `bundle` the outcome is what CA34A's loops describe,** for all answers | `bundle-right` |
| What is said at first has the final rows, and a status that is told is right | `first-rows`, `first-right` |
| `ask-after` gives the ordinary search's outcome after the decisions | `after-right` |
| `quick-after` says what the installed client says | `quick-after-same` |
| The two ways to settle agree for any path | `both-ways` |
| **Without decisions the replies are GivenAmount's** | `as-given`, `quick-as-given`, `settle-as-given` |

## 5. Closed cases

All hold by `refl`.

| Case | Result | Name |
| --- | --- | --- |
| 10⁹ due after "y isn't x" | Nothing, ended | `too-much` |
| The same with one unit of fuel | At first unknown, then cut | `too-much-cut` |
| CA35A's targets 5 and 7 | As there | `as-before` |
| 1 or 3 due, by a choice | The rows of both. After a decision only one amount's rows | `either` |
| 7 due, and the solver is told 8 | The row is lost. So the proof is needed | `wrong-number` |

**Refused:** 8 given where 7 is due (`WrongNumber`), 3 given where 1 or 3 is due (`OpenAmount`), and the list from before the decisions (`OldList`). Each has a passing neighbour. Three faults planted in `Caller.agda` were each refused by a proof.

## 6. Compared and counted

**19,602 questions agree with an account from the rows,** each in twelve ways. 14,496 of them are after decisions, 5,668 are cut, and 2,430 have no package. 6,336 requests about `bundle` after "y isn't x" agree with the loops, 288 of them with 10⁹ due. So do 45 open amounts, each before and after its decision.

**Nothing is entered more often for 3·10⁹ than for 10⁹,** for all ways with the number. As computed, for 3,000 instead of 1,000 due:

| Way | Read along the whole amount |
| --- | --- |
| CA35A's client | Once, by the route (`numeral?`) |
| GivenAmount after answers, as computed | Three times: route, decisions (`resolve`) and keys |

**On the common domain,** with 5 due and no answers, `ask-after` enters functions 8,395 times and GivenAmount 8,303 times. All that is more is the walk through the draws for decisions. `settle` enters 8,536, and CA35A's client 8,555.

## 7. Times

The median of seven rounds in mixed order after a warm-up, in ms for a whole process. An empty request takes 4.9 ms. Each run was limited to 10 s and 2 GB.

| Due, after "y isn't x" | CA35A's client | `settle` | `ask-after` | The same, as computed |
| --- | --- | --- | --- | --- |
| 5 | 4.5 | 4.8 | 4.5 | 4.4 |
| 10⁴ | 5.4 | 4.8 | 4.7 | 5.6 |
| 10⁶ | 242 | 4.8 | 4.5 | 248 |
| 10⁷ | 2,614 | 4.2 | 4.2 | 3,150 |
| 10⁹ | stopped after 10 s | 4.8 | 4.4 | stopped after 10 s |

**Below about 10⁴ there is nothing to gain.** Larger draws still cost what they did: with x up to 60 and 10⁹ due it takes 21 ms.

Without answers, `settle`, `ask-after` and GivenAmount can't be told apart: 4 to 5 ms at each amount.

[`times.txt`](../../agda/ca36p/times.txt) has the ranges and allocation, [`raw.csv`](../../agda/ca36p/raw.csv) the samples, and [`live.txt`](../../agda/ca36p/live.txt) the live data.

## 8. Limits

- Most of each short time is the start of the process. So differences below a millisecond can't be seen here.
- An amount that is a choice, and that a decision settles, still takes the computed way.
- `run.py` is run by hand. CI checks the modules and the three refused files.

## 9. Commands

| Command, in `agda/` | Result |
| --- | --- |
| `bash caf2/run.sh roots $(cat ca36p/roots.txt)` | Accepted |
| `python3 -B caf3/gate.py inventory --base 001d8780…` | Accepted |
| `nix-shell toolchain.nix --run 'python3 ca36p/run.py check'` | The recorded text. Building takes about six minutes, the comparison 15 s |
| `mypy --strict ca36p/run.py` | No issues |
