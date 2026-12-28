# Step M143A: the changed commands against what they were, fixed before the run

`doc/DECISION-M143-M146.md` asks for a combined rehearsal and isolated timings before the four changes land. The briefs are M152, M153 and M156 of `doc/TASK-LEAN-AFTER-1201.md`. M153's part is `Cleap/Tests/M143ATests.lean` and `Cleap/Tests/M144Tests.lean`.

**The sides** (`Trial.lean`). For `#logic_neg_find`: `before`, each change alone (`totals` M143, `reasons` M144, `limits` M145), `four`, with these three together, and `now`, the command itself. `again` is `before` a second time, for the noise. For `#logic_neg_show`: `last` and `first`, by where the names are read (M146). Every side has the new check by the kernel, which tells a stop from a refusal. `before.jsonl.xz` has what the command said before any change, so `before` is compared with that.

**Changed during the runs.** Step M155 found that 1,024 bits for every number can lose settled answers of made-up requests. So the longer limits left the change until Tim decides, and `now` became the command without them. The sweep and the first quiet runs, of the sums and the clients, had been made with all four changes. They are kept as `four`. Then `now` had a sweep of
its own, and quiet runs of the matrix and of all requests that stop twice, in place of every request above a second.

## 1. Sweep: what is said

432 requests for values of sums (step M143, with the right answer known for some), step LU4's 78 weeks, 333 closed or failing requests of clients and 20 hard inputs, step M135's 77 hard requests, and `thick:119` of step M145's second seed. Each side once, on a thread of its own, so that no check depends on the commands before it. Three files at a time.

- **No settled answer is lost or changed** by any side.
- Known answers are right.
- Every other change of stage, reason, cut or witness is listed with the change that alone makes it. Where `now` has an outcome that no change alone has, the smallest set is named.
- `before` says what was recorded, except where the kernel stopped.

## 2. Quiet: what it costs

One process at a time and nothing else on the machine. Five rounds, in which the first side changes. The requests: every one whose reply changed, every one that took `now` at least 50 ms longer in the sweep, every one that takes `before` a second or more, and `digits` 9, 14, 17, 22, `thick` 9 and 119. The sides `before`, `again`, `now`.

- Every request whose median is more than 100 ms higher is named, with its heartbeats. Tim allows one, `digits:17`, 246 to 361 ms (step M145).
- **How noise is told from work**, fixed now: the heartbeats of `now` against `before`, and the difference between `before` and `again` for the same request. A higher median with the same heartbeats, within 0.1%, is called noise only if `again` differs by as much somewhere among requests of like length. It is named all the same.

## 3. Files: the names, as a user has them

Six requests for `#logic_neg_show`: `digits:0`, `strip:5`, `purse:0`, `circle:0`, `digits:14`, and `digits:9`, which uses nearly all its heartbeats. Each in a file of its own, then all in one file, then in the other order, on the file's own thread. Five rounds, one process at a time. The kernel counts its heartbeats by the thread, so what a thread used before is recorded.

- A reply that `last` has, `first` has too, byte for byte.
- Where a side stops, the part in which it stopped is named.
- Medians more than 100 ms higher are named. None is allowed.
