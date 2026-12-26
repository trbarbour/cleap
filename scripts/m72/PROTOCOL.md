# Protocol of step M72: the search in a process of its own

Brief: `doc/TASK-LEAN-AFTER-726.md`, M72. Base: main `e72041d2`, which contains M47, with step M65 (PR 794) joined.

## The question

Step M47 showed that running the search as a program saves time and shows replies that reduction in `Meta` can't. It also showed that a run can overflow the stack, and then the
process ends, in an editor too. Can the run happen in another process, which may fail in any way, while the process that asked stays usable? What does that cost?

## Arms

| Arm | Reading | Confirmation |
| --- | --- | --- |
| `today` | `#logic_neg_show`, with step M65's clock | as today |
| `core` | step M65: `Meta` reduces one record | one equation in the kernel |
| `worker` | the interpreter, in a process that is started for this one request | the same equation, against the term of the process that asked |

## Limits, all fixed here (`Limits` in `Parent.lean`)

| What | Limit | Enforced by |
| --- | --- | --- |
| The largest number in the request | 1,000,000 | the parent, before any process is started |
| Nodes of the request's term | 100,000 | the same |
| Time of the worker | 20 s; 100 s for the generated requests | the parent ends the worker's process group; as a second guard `ulimit -t`, if the parent itself is gone |
| Address space of the worker | 12 GB. Lean with the imported files reserves over 8 of them before it does anything, and uses under 1 | `ulimit -v` |
| Any file that the worker writes | 4 MB | `ulimit -f`, just above it, so that the parent sees by the size that the reply was cut |
| Nodes of the reply | 400,000 | the parent's decoder |
| The kernel | the options' heartbeat limit | the kernel |

## Controls

Each of these on a request with a result and on one without, and after each one the same command must give the right message in the same process. The environment must be as
before, no process may be left, and no directory.

- **Replies:** no text of the format; an empty file; the reply to another request; a truncated one; one with a wrong check sum; a constant that isn't allowed; too long; a wrong status; wrong
  private numbers.
- **The process:** it sleeps, it computes without end, it takes memory without end, it ends with a code, it is ended by a signal, **its stack overflows**. The last one happens in the worker only.
- **Before it:** a number over the limit.
- **No code:** a request that depends on an axiom.

Each must give the reason and then today's answer. None may show a message that the kernel hasn't confirmed.

## Measures

1. The 216 client requests in one process, three times, with the order of arms turned by one each time; the median counts. The message must be the same in all arms.
2. The 63 generated requests of step M65, `today` and `worker`, each in a new process, once. 19 of them can't be shown today.
3. `sum2` with inputs from 1,000 to 10,000,000, in a parent with 50 s and 9 GB. After each request the same parent answers a small one.
4. The start alone: a process that imports the same files and does nothing, ten times.

## Rule for the advice

The worker **fails safely** if every control ends as required and no parent is lost in measure 3.

It is worth a proposal as a **fallback** (after reduction in `Meta` gave up) if it fails safely and shows at least half of the generated requests that today's command can't.
It is worth a proposal as a **first choice** if also the median over the client requests isn't above today's. I don't expect that, since the start alone may take longer.

## Changes after this was fixed

- After the first of the three rounds over the client requests: the worker couldn't write a reply with a text in it, such as the name of a rule that is left out. 20 of the 216 requests
  gave "the search didn't run" for that reason. The format now has texts, and `Check.lean` has such a request. That round isn't counted, and all parts started again. No limit, arm, request or
  rule changed.
- After the last measure: at inputs of 10,000 and 30,000 the parent couldn't read the whole reply, and Lean's error for the recursion depth ended the command without the reason that the
  protocol asks for. It now gives the reason (`Failure.unread`), like each other failure. The controls and the large inputs were run again. The client and generated requests weren't, since
  only the path after such an error changed.
- Builds of other steps ran beside most of the generated requests and beside the large inputs. The worker for `wide:140() 3` was ended for lack of memory then. It was run again alone, and that run counts.
- After the review of PR 850: the client and the generated requests ran without a heartbeat limit, as in step M65, although the brief asks for normal kernel limits. The part `limits` runs each
  once more under Lean's default of 200,000. It is for what is shown, not for times: three processes ran at once. Memory ran out once, beside a build. Three requests of the second process
  that ended at that moment were run again alone, and those runs count.
