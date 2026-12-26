# Report: step M72 (the search in a process of its own)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-726.md`, M72 (PR 726) · base: main e72041d2 with step M65 (PR 794), Lean 4.36.0 · an experiment in `scripts/m72` only, with the protocol that was fixed first in `PROTOCOL.md` · trace: `doc/trace/M72.md`

**It works, and it fails safely.** The search runs in a second Lean process, and nothing that it says is shown before the kernel has confirmed it. After each of 30 faults, a stack overflow among them, the first process went on and answered.

**It shows every request.** Of 63 difficult generated requests today's command shows 44, and 42 under Lean's default heartbeat limit. The second process shows all 63, with or without that limit.

**It costs about 0.9 s for each request**, almost all of it the start of a Lean process. So it is a fallback for requests where today's command gives up, and no first choice.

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

After each of the 30 runs the same command gave the right message in the same process. The environment was as before, and no process was left. The stack overflow happens in the second process only.

A whole reply can also be too deep for the first process to read. It then says so (section 4, large inputs). Two more cases are in `Check.lean`. For a request that rests on an axiom there is no code, and the command says so. For a number over the limit no process is started.

## 4. Cost

Seconds. A client request counts with the median of three runs.

| 216 client requests | Median | 95 of 100 within | Slowest | All |
| --- | --- | --- | --- | --- |
| today's command | 0.27 | 3.9 | 20.8 | 185 |
| one equation (step M65) | 0.19 | 3.2 | 23.7 | 167 |
| a second process, and the equation | 1.06 | 2.5 | 10.7 | 279 |

- The message was the same in all arms and runs.
- **The start is the cost.** A process that imports the same files and does nothing takes 0.85 s. The search itself takes 0.07 s at the median, and the work before and after the process 8 ms.
- The second process is faster on 23 requests. All of them take over 1 s today.

| 63 generated requests | Shown | On the 44 that both show: median | Slowest | All |
| --- | --- | --- | --- | --- |
| today's command | 44 | 0.6 | 40.5 | 363 |
| a second process | **63** | 1.3 | 21.0 | 213 |

- **These runs had no heartbeat limit, as in step M65. Under Lean's default limit of 200,000 the second process still shows all 63, today's command 42.** Every client request is shown by each way then, and all messages stay the same. The kernel counts its own work for each theorem, and none of these checks reaches the limit.
- Without the limit, today's command stops at the recursion depth on 18 of the other 19, and one takes more than 150 s.
- The second process took from 18 to 78 s on those. Nearly all of that is the kernel's check, up to 75 s. The search took under 4 s on each of the 63.

**Large inputs** of the query `sum2`:

| Input | Today's command | The second process |
| --- | --- | --- |
| 1,000 | shown, 1.4 s | shown, 1.2 s |
| 3,000 | shown, 4.1 s | shown, 1.7 s |
| 10,000 and 30,000 | recursion depth | the reply is whole, but this process can't read it: recursion depth |
| 100,000 | recursion depth | the reply is over 4 MB |
| 1,000,000 | recursion depth | the second process dies |
| 10,000,000 | recursion depth | refused before any process starts |

The first process then answered a small request each time. Large inputs fail because the reply holds a value as nested successors, so this step doesn't help with them.

## 5. What I suggest

The rule was fixed first. The second process fails safely, and it shows 19 of the 19 requests that today's command can't, where half was asked for. **So it is worth a proposal as a fallback.** As a first choice it isn't: its median is 1.06 s against 0.27.

For Tim to decide:

- **P1. Use a second process where today's command gives up**, at the recursion depth or after a time that is still to be chosen. The gain is a reply instead of an error. The costs are a command that starts processes, limits that I tested on Linux only, and waits of up to 78 s, which the kernel's check causes. The reader of step M65 in this process gives up on the same requests, so it is no replacement.
- **P2. Or leave it** until somebody meets such a request. I know none from a real user.

I'd wait with P1 until step M81 has settled which equation the command confirms. Then both use the same one.

A process that is kept running would save the 0.9 s. I haven't tried it. It would need a way to give it new definitions, and it would lose the clean start that makes these failures harmless.

## 6. Checks, trusted inputs, and what is open

| What the brief asks | Evidence |
| --- | --- |
| Input limits, resource enforcement, timeout | section 2 |
| No-code fallback, checked decoding | `Check.lean`; `Frame.lean` |
| Malformed, stale and truncated replies, a failure of the worker | section 3; `controls.tsv` |
| No stack overflow in the editor | the faults run in the worker only |
| Confirmation against the original declarations, with normal kernel limits | section 1, step 4; section 4 for the default heartbeat limit (`limits.tsv`) |
| Startup and total latency | section 4 |
| Failure leaves the parent usable | section 3; `large.tsv` |

**Commands:** `scripts/m72/run.sh DIR`. **Raw data:** the `.tsv` files and `summary.txt` in `scripts/m72`.

**Only on Linux.** The limits come from the shell's `ulimit`. macOS doesn't enforce the one on address space, as far as I know, and Windows has no `ulimit`. I tested neither.

**Machine:** a cloud container with 4 processors and 15 GB, Intel Xeon at 2.60 GHz, with nothing else running while the client requests were timed. Builds ran beside most of the generated requests, at low priority, and beside the large inputs. So those times are rough, and what was shown isn't affected, with one exception: on `wide:140() 3` the second process was ended for lack of memory while a build ran, and I ran it again alone.

**Axioms:** the equation's proof is a computation in the kernel, as in step M65.

**Trusted:** Lean's kernel and the command that asks: its elaborator, and the function that turns a confirmed record into a message. **Not trusted:** the second process, its files and its text.
