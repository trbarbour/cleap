# Protocol of step M102: the one-pass search in the real command

Brief: `doc/TASK-LEAN-AFTER-867.md`, M102. Fixed before the first run.

## What is compared

Two full builds that differ in the search only.

- **Before:** main a5558f9c, with step M81A (PR 913, d8c4d7a9) and step M67's shorter search (442bfa26).
- **After:** the same, with `searchLast` going through the points once. All users of the search have it: `settled`, the displayed reason, the proposals for a witness.

`refuteOnce` of step M84 is the shorter search, so it is in both builds. Its effect is step M82's result and isn't counted here again. `verdict` would answer two questions of a rule from one search. The
command asks them in two places, and the kernel keeps the result of a term that it meets again. So the question here is whether one pass saves anything beside that.

## Measures

One process at a time on an otherwise idle machine, the two builds in turn.

1. **Client:** step M33's 216 requests, three rounds. For each the command itself (time, small objects), and step M81's copy of its route (elaborating, reading, evidence, kernel). A request counts with its median.
2. **Generated:** the 44 requests of step M65's sample that step M81 could show, a new process each, twice.
3. **By kind of reply:** with a certificate, a tree of cases, a result, and no answer. Requests decided at the first point have nothing to gain and are among the first and third.
4. **The compiled search** alone is step M84's measurement (`scripts/m84/recorded.txt`). It isn't repeated: the new `searchLast` is that step's `searchOnce`.

## Limits

- **The message must be the same** on every request.
- **No client request loses more than 100 ms.** One that does in the three rounds is timed eight more times, and those decide.
- **At least 5% less time in all on one of the two sets**, and no more on the other. Otherwise speed is no reason to land the change, and Tim decides.

## Changes after this was fixed

- The requests that were timed again got six more rounds each, not eight. The run had a time limit of 25 minutes. All nine runs count in the tables.
- `Reuse.lean`, the question to the kernel alone, was added when the client requests showed no gain.
