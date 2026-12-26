# Report: step M72 (the search in a process of its own)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-726.md`, M72 (PR 726) · base: main e72041d2 with step M65 (PR 794), Lean 4.36.0 · an experiment in `scripts/m72` only, with the protocol that was fixed first in `PROTOCOL.md` · trace: `doc/trace/M72.md`

@HEAD@

## 1. How it works

1. The command elaborates the request as today. It writes its definitions and the request, as Lean's own compiled file, into a new directory.
2. It starts a second Lean process there, under limits. That process runs the whole search in the interpreter and writes the reply as text.
3. The command reads the text. It accepts only numbers, constructors and types.
4. It makes the message and one equation "the reply to *my* request is this record" (step M65). **The kernel checks the equation against the original definitions.** Without that, nothing is shown.
5. If any step fails, the command says why, and today's command answers.

The second process isn't trusted at all. Whatever it writes, a wrong record is refused.

## 2. Limits

| What | Limit | Enforced by |
| --- | --- | --- |
| Largest number written in the request | 1,000,000 | the command, before it starts a process |
| Nodes of the request's term | 100,000 | the same |
| Time | 20 s; 100 s for the generated requests | the command ends the whole process group; a processor-time limit is the second guard |
| Address space | 12 GB, of which Lean with the imported files reserves over 8 at once and uses under 1 | the operating system |
| Size of the reply | 4 MB, 400,000 nodes | the operating system and the decoder |
| The kernel | the command's heartbeat limit | the kernel |

**Not covered.** A number hidden in a constant isn't seen by the first limit. The other limits hold then.

## 3. It fails safely

15 faults, each on a request with a result and on one without:

| Fault | What the command says |
| --- | --- |
| no text of the format; an empty file; a wrong check sum; a constant that isn't allowed | the reply is malformed, and where |
| the reply to another request | the reply is to another request |
| a reply cut off | the reply is truncated |
| 50 MB of text | the reply is too long |
| a wrong status; wrong private numbers | refused by the kernel |
| it sleeps; it computes without end | no reply within the limit |
| it takes memory without end; it aborts; it ends with a code; **its stack overflows** | the process ended, with its code |

After each of the 30 the same command gave the right message in the same process. The environment was as before, and no process was left. The stack overflow happens in the second process only.

Two more cases are in `Check.lean`. For a request that rests on an axiom there is no code, and the command says so. For a number over the limit no process is started.

## 4. Cost

@COST@

## 5. What I suggest

@ADVICE@

## 6. Checks, trusted inputs, and what is open

| What the brief asks | Evidence |
| --- | --- |
| Input limits, resource enforcement, timeout | section 2 |
| No-code fallback, checked decoding | `Check.lean`; `Frame.lean` |
| Malformed, stale and truncated replies, a failure of the worker | section 3; `controls.tsv` |
| No stack overflow in the editor | the faults run in the worker only |
| Confirmation against the original declarations, with normal kernel limits | section 1, step 4 |
| Startup and total latency | section 4 |
| Failure leaves the parent usable | section 3; `large.tsv` |

**Commands:** `scripts/m72/run.sh DIR`. **Raw data:** the `.tsv` files and `summary.txt` in `scripts/m72`.

**Only on Linux.** The limits come from the shell's `ulimit`. macOS doesn't enforce the one on address space, as far as I know, and Windows has no `ulimit`. I tested neither.

**Machine:** a cloud container with 4 processors and 15 GB, Intel Xeon at 2.60 GHz, with nothing else running while times were taken, except an editor.

**Axioms:** the equation's proof is a computation in the kernel, as in step M65.

**Trusted:** Lean's kernel and the command that asks: its elaborator, and the function that turns a confirmed record into a message. **Not trusted:** the second process, its files and its text.
