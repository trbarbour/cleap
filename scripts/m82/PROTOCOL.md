# Protocol of step M82: the command before and after the shorter search by cases

Brief: `doc/TASK-LEAN-AFTER-754.md`, M82. **Before**: main `ebae4568` with step M67 (PR 804) joined. **After**: the same with `scripts/m67/shorter.patch`. Each is a full build of its own.

## The question

`refute?` searches for a tree of cases, and then tried numbers four times where it found none. Those trials can't give a tree (`refuteOnly_eq`), and the patch leaves them out. Step M67
only estimated the gain. How long does the whole command take before and after, on the same requests?

## Measures

One process at a time on an otherwise idle machine, the two builds in turn. The command is step M47's copy of `#logic_neg_show` with a clock: all, reading in `Meta`, everything after it, and
the kernel's part of that.

1. **Client:** step M33's 216 requests, three rounds. The median of a request counts.
2. **Generated:** the 44 requests of step M65's sample that the command shows, and `wide:80` (any result), each in a new process, once. `wide:80` five times.
3. **Immediate successes:** the client requests whose reply is a tree, or that no search by cases touches. They can't gain.

## Before it lands

- **The message must be the same** on every request that both show, and what one shows the other shows.
- **No request loses more than 100 ms.** One that does in the three rounds is timed eight more times, and those decide.
- The total must fall on both sets. If it falls by less than 5% on both, the change isn't worth a landing, and Tim is asked again.

Failure certificates (REPORT-M67, P2) stay off.

## Changes after this was fixed

- The one request with a large gain, `M13Client.round3H() 5`, was timed again too. For the four requests that were timed again all eleven runs count in the tables.
