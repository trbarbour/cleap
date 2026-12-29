# Report: step CA33J (demands one at a time, in an opened session)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA33.md` (PR 1378), CA33J · Trace [`doc/trace/CA33J.md`](../trace/CA33J.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33J/`](../../agda/clients/CA33J), [`agda/test/refused/CA33J/`](../../agda/test/refused/CA33J), [`agda/ca33j/`](../../agda/ca33j)

## 1. Answer

**A caller can now demand units one at a time, and decide after each reply what to do next.** CA32J served demands in pieces, but all of them had to be in a list first. Here a session is opened with one comparison of the question's code. Then each demand gives a reply before the next one has to exist.

**What comes out is the list batch, at every point.** For each history of demands, pauses and a closing, the replies and the ticket are those of CA31J's batch for the demands so far. This is proved for every question, code and ticket. A longer history never changes an earlier reply.

**Another question needs another opening.** A session has the code of its question in its type, so using it for another one is a type error. After a pause the code is compared again, and a different one gets nothing: no unit is granted, and the ticket stays as the pause left it. A wrong code is refused also without any demand, and also if the caller only wants to close.

**Memory is far below a batch's, but it isn't level** (corrected on 29 December, see section 5). With 16,384 demands of one unit the most live data is 779 kB one by one and 769 kB listed first. A batch holds 2,168 to 2,469 kB. Each demand of a unit leaves about 30 bytes behind, because the sum of the units granted is only worked out when somebody looks. CA34J, which follows, has a step that works it out, and with that the live data doesn't grow.

**It costs no time.** The work is the same count for count, and the times are the same within their ranges. A caller who sees that the answer is known can close early: after 128 demands instead of 16,384.

**A pause costs a comparison,** 0.01 to 0.03 ms for this code of 2,316 numbers. With one before every demand, 1,024 demands take 17 to 31 ms instead of 6 to 7.

**Recommendation:** use the session where demands come from a caller who looks at the replies, or where there are very many. For a short list that is known beforehand, CA31J's batch is simpler and just as good. This stays a study; the shared client is unchanged.

## 2. How it works

| Module | Content |
| --- | --- |
| `Session` | Histories, callers, the opening, and what a session does |
| `Exact` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

**A session** (`Session c`) holds a ticket and the evidence that its code was found equal to `c`. `opened` makes the only comparison. `grant` meets one demand, by CA31J's step, and gives a session for the same code.

**A history** is data: units, a pause, a pause and then an opening with some code, a closing, or "that is all so far". Nothing can stand behind a closing, so a demand there is a type error. The outcome is the list of replies and one of four ends:

| End | Who has the ticket |
| --- | --- |
| `still` | The open session |
| `waiting` | The caller, given back by a pause |
| `unopened` | The caller. Another code came after the pause |
| `closed` | Nobody |

**A caller** is the same with a function at each demand, from the reply to what comes next. Every caller comes to an end, because Agda only builds finite ones. The replies go to a function `use`, which decides itself when to go on. So nobody has to hold a list of demands or of replies.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **A history is the batch of its demands,** with the same refusals, replies and ticket | `HISTORY` |
| The first n moves are a history too, and all later replies come behind theirs | `never-revised`, `after-that` |
| Another code opens nothing, whatever the history is: no demand, or closing at once | `refuses` |
| Behind a pause, another code grants nothing and leaves the ticket as it was | `asks-again` |
| Behind a pause, the same code goes on as if there had been none | `pause-is-silent` |
| Closed before the first demand: no reply, but the code was compared | `cancelled` |
| Whoever has a session for a code has a ticket of that code | `whose` |
| **A caller who sees the replies has one of the histories,** and uses its replies in that order | `CALLER` |

`HISTORY` holds for every step, CA30J's plain one and CA31J's shorter one. `CALLER` holds for every `use` that goes on once with what it has made of the reply.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| Demands of 1, 0 and 4 units | Replies and units left, by hand | `plain` |
| The same with a pause and an opening between them, with a pause at the end, and closed | The same replies, and three different ends | `paused` |
| **Another code, without a demand, with a closing, and with demands** | Nothing | `codes` |
| Another code behind a pause, with four units | None is granted | `other-behind` |
| **A caller who stops when the reply is known** | Three demands instead of five | `as-many-as-needed`, `five-listed` |

| Wrong account | Refused file |
| --- | --- |
| A demand behind a closing | `BehindClose` |
| A session of one question where another one is asked for | `OtherQuestion` |
| A refused opening as a closing | `PauseIsNoClose` |

I also planted eight faults in copies of `Session` and `Exact`, such as the next demand on the old ticket, or a refused opening that closes. Agda refused all eight. Opening without a comparison can't even be written, because a session needs the evidence.

## 5. Compiled

[`agda/ca33j/run.py`](../../agda/ca33j/run.py) compares with CA31J's account, which has no state: each reply is worked out from the total of units so far.

**76,570 histories agree,** in each reply, the end, and the ticket's last reply. They are 12,771 histories of up to eight moves, with each of their prefixes. In 10,683 the first code is another one, and 1,612 of these have no demand. 670 go on after a pause, and 544 come with another code there, 410 of them with demands behind it. Then 4,257 callers look at each reply: 3,376 close when it is known, and 2,961 of these before their last demand.

**Thousands of demands.** The question is CA32J's: a full plan with 255 splits, and 128 of 256 rows are wanted. All ways get the same demands, made inside the program. "Listed" means that the whole list is made first.

| Way | Steps over codes | Demands met | Solver starts | Bounds added |
| --- | ---: | ---: | ---: | ---: |
| 4,096 demands of 1: one by one, listed, pieces of 16, batch used as it comes, batch kept | 2,317 | 4,096 | 128 | 16,641 |
| The same, closed when the reply is known | 2,317 | 128 | 128 | 16,641 |
| 1,024 demands of 1, with a pause before each | 2,372,608 | 1,024 | 128 | 16,641 |

**Time and memory.** Milliseconds for one request in a new process, starting included: median (least to most) of seven rounds after a warm-up, the order mixed. The live data is the most that a collection saw, in a run of its own where every collection is a complete one, after each 64 kB. A process without a request takes 3.3 (3.0 to 3.6) and holds 54 kB.

| Way, demands of 1 | 1,024 | 4,096 | 16,384 | Live, kB: 1,024 | 4,096 | 16,384 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| **One by one** | 7.2 (6.0 to 7.3) | 7.6 (6.1 to 8.3) | 9.8 (8.6 to 10.6) | 514 | 514 | 779 |
| Listed, then one by one | 7.0 (6.7 to 8.5) | 8.1 (6.8 to 8.5) | 10.3 (10.0 to 11.0) | 514 | 514 | 769 |
| Listed, pieces of 16 | 7.1 (6.9 to 7.4) | 7.8 (6.8 to 8.1) | 10.7 (9.7 to 10.9) | 514 | 514 | 771 |
| Batch, used as it comes | 6.6 (5.9 to 7.4) | 8.0 (7.5 to 8.5) | 12.2 (10.7 to 12.7) | 569 | 939 | 2,469 |
| Batch, all replies kept | 7.1 (6.4 to 7.2) | 7.6 (7.4 to 8.3) | 12.5 (11.3 to 14.1) | 560 | 899 | 2,168 |
| One by one, closed when known | 6.8 (6.2 to 8.0) | 6.9 (5.5 to 7.6) | 6.7 (6.0 to 7.5) | 514 | 514 | 514 |

514 kB is the reading of the request. Demands of 0, and of one unit in every sixteenth, stay at that one by one at each size. A batch then holds up to 1,930 kB.

**Correction.** This report first said that the live data stays at 229 kB at every size, and that nothing is kept for the demands. That was wrong. The measurement was `+RTS -A64k`, where only a few collections in a run look at all data, and for the session none of them was near the end. With `-G1` every collection does. The live numbers above are from the same program, measured again that way. Those in `times.txt` are the old ones, and the times are not affected.

**What this says:**

- **The replies are the large part,** and only a batch keeps them. The listed demands themselves cost about as much as the sums that stay behind without a list.
- **The sum of all units grows with each demand of a unit or more.** At 4,096 demands that still hides below the reading of the request. A demand of 0 adds nothing.
- **A caller who stops when the reply is known** doesn't need more than the request.

Four processors, and nothing else ran beside it. All cases are in `times.txt`, all rounds in `raw.csv`, and the counts in `recorded.txt`.

## 6. Limits

- A ticket lives in one process. CA32I and CA33I store places of a reader, not tickets.
- Agda values can be used twice. Somebody who keeps an earlier session can demand from it again, and gets the replies from that point. Closing gives no ticket back, but it can't take away one that the caller kept.
- A caller is finite. An endless one would need another kind of proof.
- The whole request is read before the session is opened.
- The outcome says how a history ended, not how much time went by in a pause.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=5a3df3da925f27308e7ec899c02aec2e32423e3e agda/scripts/check.sh` | Passed for every part that reaches this step: `modules`, `studies1` with the files of CA33J, `clients`, `generator`, `collision`, `routes` and `roots`, and also `studies2`, `studies3`, `studies7` and `studies8`. This was on the base with CA33I, CA33J and CA33G together. The parts `studies4` to `studies6` have landed files only, which this step does not change, and are left to CI |
| `agda/caf2/run.sh roots` with the three modules named in `agda/ca33j/roots.txt` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca33j/run.py record'`, and `time` | As in section 5. By hand, not in CI |
| `python3 -m mypy --strict run.py` | Passed |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the counts. **Measured:** times and live data. **Trusted for section 5 only:** the program's `use`, which works out its sums before it goes on, the parts that read a line and print, Agda's compiler, GHC and the Python account.
