# Report M224: what a refusal costs

Task: `doc/TASK-LEAN-AFTER-1702.md`, M224. Base: main ab819a02. A study: no public command changes. Module: `Cleap/Bridge/M224Reason.lean`. Tests: `Cleap/Tests/M224Tests.lean`. Trace: `doc/trace/M224.md`. Rules, programs and data: `scripts/m224`.

**Since step [M224A](REPORT-M224A.md)** `#logic_neg_confirm` is what the private command here was. "Now" in this report is the command before, which is `#m224_before` today, and "private" is `#logic_neg_confirm`.

## 1. Result

**Most of a refusal's time goes into finding the reason, after the kernel has already refused.** `#logic_neg_confirm` finds it by reduction in `Meta`, which works out every line before the wrong one again, and far more slowly than the kernel. With ten exams and a wrong last line that is 8.1 of 9.6 s, and the kernel's check is 1.3 s.

**And there it finds nothing.** Under Lean's ordinary limits the reduction goes too deep, and the user is told "this evidence is refused, but the reason can't be read". Steps M206 and M215 timed this request and compared the messages, and didn't notice that they name no line. Without limits the command takes 13 s and names line 144.

**A private command reads the request and the evidence as data, and runs the command's own check on them as a compiled program.** It names the line in every request here:

| `#logic_neg_confirm`, ms, and the private command | Now | Private | Paired difference | Now names the line |
| --- | ---: | ---: | ---: | --- |
| 10 exams, middle line wrong | 5,810 | 1,281 | −4,547 | yes |
| **10 exams, last line wrong** | **9,537** | **1,618** | **−7,919** | **no** |
| 100 days, last line wrong | 3,566 | 572 | −2,974 | no |
| 300 days, last line wrong | 3,763 | 3,918 | +116 (open) | no |

With 300 days today's command gives up at once, so there is nothing to save, and the private one spends about 0.1 s more and names the line.

**Recommendation**: put this reading into `#logic_neg_confirm`. What the kernel checks, what is accepted, and what is said after a stop all stay. That is a change to a public command, so it is Tim's decision.

## 2. How it works, and what is proved

- `refusalOf` is the command's own function for a refusal (`M107Read.refusalAt`), applied to data. **`refusalOf_eq` proves that they are equal** wherever the table has the rule, from `propext` and `Quot.sound`. So the compiled program isn't a second definition of what is wrong.
- **Not proved**: that the data is what the terms say. The readers are ordinary programs, as today's are. What they say becomes a message, and nothing else: the kernel has refused before.
- **Evidence** is data if it is written out with numbers. **The query** is data if it is written with constructors under its name, as the generators write it. For anything else, such as evidence that is a function's result, the command's own reading follows.
- **Only a rejection uses it.** After a stop the kernel has decided nothing. There the command's reading and its proof (`proves`) stay, and so does the second try after a stop at the depth.
- An interruption is thrown on. A limit on the way leads to the command's own reading.

## 3. The stages

Medians of eight rounds, ms, each observation from its own process, evidence on one line of text:

| 10 exams | Text | Evidence | Kernel's check | **Reason** | Freeing memory | Message as text | Sum | Without a clock |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| right | 64 | 146 | 1,394 | | 3 | 112 and 237 | 1,955 | 1,948 |
| first line wrong | 64 | 148 | 266 | 129 | 7 | 0 | 624 | 620 |
| middle line wrong | 65 | 149 | 954 | **4,301** | 243 | 0 | 5,745 | 5,819 |
| last line wrong | 67 | 150 | 1,321 | **8,139** | 408 | 0 | 10,451 | 9,622 |
| last line wrong, private | 69 | 152 | 1,313 | **90** | 4 | 0 | 1,626 | 1,618 |

- The median difference between a run's sum and the same process's run without a clock is at most 89 ms for ten exams. (The sums' own medians differ more, as 10,451 and 9,622 do, since single runs scatter by seconds.)
- Putting the reason into words takes less than 1 ms. For right evidence the message takes longer: 112 ms with the theorem, and 237 ms as text.
- The layout of the text makes no difference in Lean's own process.

**The reason, taken apart**, without limits, ms:

| Piece, by the wrong line | First | Middle | Last |
| --- | ---: | ---: | ---: |
| now: work the lines out by reduction | 124.5 | 4,268.8 | 12,144.8 |
| now: read the reason from that | 0.8 | 0.9 | 0.7 |
| private: the evidence as data | 30.5 | 27.2 | 27.7 |
| private: the query as data | 28.8 | 27.3 | 31.5 |
| private: the check, compiled | 17.8 | 24.0 | 35.0 |

A first version read the request's rows by reduction too. That took 0.5 s for seven exams, and would have made a wrong first line slower. Reading the query itself is what makes it cheap.

## 4. In an editor

Lean's server, a new one for each way and round, six rounds, from an edit to the answer, ms:

| 10 exams | Now | Private | Paired difference |
| --- | ---: | ---: | ---: |
| one line of text: right | 2,884 | 2,707 | −96 |
| first line wrong | 1,436 | 1,518 | +14 |
| middle line wrong | 6,567 | 2,200 | −4,225 |
| last line wrong | 10,260 | 2,448 | −7,876 |
| a line of text for each line: right | 2,188 | 2,087 | −94 |
| first line wrong | 845 | 806 | −2 |
| middle line wrong | 5,917 | 1,447 | −4,410 |
| last line wrong | 9,925 | 1,843 | −8,194 |

The editor's own part is 0.2 to 0.8 s: smaller with a line each, as step [M216](REPORT-M216.md) found. I asked Lean's server as an editor does, and didn't look at an editor's window.

## 5. Held-out requests, and every loss

Five requests that I hadn't timed before the rules were fixed, four rounds, ms:

| Paired difference | Right | First line | Middle line | Last line | Now names the line |
| --- | ---: | ---: | ---: | ---: | --- |
| 100 days | −36 | −77 | −1,324 | −2,974 | all but the last |
| 56 unknowns, 40% dense | −17 | −254 | −857 | −1,295 | yes |
| 90 unknowns, 95% dense | +14 | −331 | −336 | −358 | never |
| 60 unknowns, 14 lines | −8 | −71 | −281 | −561 | yes |
| 12 exams | +4 | +56 | +91 | +32 | never |

**Where today's command can't read the reason, it often fails at once.** Then the private one costs the time that it takes to find it: 40 to 74 ms more with 12 exams, and 20 to 100 ms more with 300 days, in that stage.

**Medians over 100 ms slower in the counted rounds**, with the additional rounds that I ran for them afterwards:

| | Counted rounds | By the rule | Additional rounds |
| --- | ---: | --- | ---: |
| 10 exams, right, one line of text | +138, 6 of 8 slower | open | −56, 4 of 16 slower |
| 300 days, right, one line | −184, 1 of 4 | | −75, 4 of 12 |
| 300 days, right, a line each | **+481, 4 of 4** | **loss** | not run again |
| 300 days, first line wrong | +190, 3 of 4 | open | −33, 5 of 12 |
| 300 days, last line wrong | +116, 2 of 4 | open | not run again |

Right evidence runs the same code in both commands, and the stages show it: for 300 days with a line each they add up to 6,029 and 6,035 ms. So I read that loss as scatter between processes, as the control there goes from −1,480 to +179. But by the rule it stands, and I don't take it back.

`data/summary.md` names every single round over 100 ms, 35 of 300, with its control. The largest: +2,416, +1,968, +1,362, +890 and +870 ms, all with right evidence. Rounds 0 over 100 ms: one, +393, right evidence of ten exams with a line each.

## 6. Claims fixed before the runs

| | |
| --- | --- |
| 1. the stages are the whole, within 5% or 100 ms | held for ten exams; **failed twice** with 300 days, in the private command: +704 and −640 ms over four rounds, where single runs scatter by up to 2.4 s |
| 2. the reason is the largest stage, and over half, with a wrong middle or last line of ten exams | held: 74 to 75% and 79 to 85% |
| 3. the private command refuses sooner there, by over 100 ms and in seven of eight rounds | held, in all eight |
| 4. no case over 100 ms slower | **failed** as the rule is written: one loss, and three medians open, in section 5. In the additional rounds no median is slower |
| 5. the same words wherever today's command gives a reason | held in every process: 6 of 8 cases of ten exams, 2 of 8 of 300 days, 13 of 20 held out. In the other 15 today's command says that the reason can't be read, and the private one names the line |
| 6. the reason is the command's own | held: five requests with every fault, without limits and without falling back, say the same; and so do step M139A's 37 requests, twice |

The first run of the 37 broke its time claim: 13 requests took over 100 ms longer, right evidence too. The second run, later the same day, holds every claim. I keep both.

`tables.py` had to be repaired after the runs: it required a time for the words of every reason, and today's command had none. No record changed.

## 7. First unmet obligation

What is read is not proved to be what the terms say. A reader with a mistake would give a wrong reason for evidence that is rightly refused. The tests compare it with today's reading on 21 small cases, and part `same` on 15 large ones without limits, where today's takes up to 95 s for 300 days.
