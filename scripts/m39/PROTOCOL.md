# Step M39: what is compared, fixed before anything was timed

Brief: `doc/TASK-LEAN-AFTER-625.md`, M39. Base: main b28f1b61 (c353322b with the planning documents). The question: should the finder of step M30 be tried
before the command's costly replay, and where? This file, the requests and the rule for the advice were committed before any of them ran. Step M33's results were
known then, including the times of its sample. Later changes are listed at the end, with their reason.

## The plans

| Plan | What runs |
| --- | --- |
| `today` | the command's search reads its reply, by reduction in `Meta` as `#logic_neg_show` does; then the kernel repeats the search and confirms the answer, or that there is none |
| `after` | the same reading; if it has an answer, the kernel's replay as today. If it has none, M30 where the request is eligible; its evidence goes to the kernel **instead of** the replay. If M30 stops too, the replay as today |
| `late` | `today` complete, with its replay; then M30 on what is open |
| `first` | M30 where the request is eligible; its evidence goes to the kernel. If it stops, or the request isn't eligible, `today` unchanged |

`today`, `after`, `late` and `first` are private models of commands. No command is edited. The theorems, finders and limits are those of `scripts/m33` (M30: 8 rounds, 1,000
simplex steps, 60 facts), and `today` there is the way `table`. **Measured** are the whole plans `today` and `first`. **Simulated** are `after` and `late`: sums of
stages that were measured in those runs of the same request. `after` is also run whole on the client requests, to compare it with its sum.

**Eligible**, decided before M30 runs: every input is defined, the term is in the grammar where the rows leave nothing out (step M26), a value's equation is read, the request doesn't
ask for the list of all rules that apply, and it supplies no answer of its own.

## The stages

1. `eligible`: the test above, read by reduction in `Meta`.
2. `rows`: the rows for M30, read from the request by reduction in `Meta`. A command has a term and no numbers, so M30 can't start without this (step M19 measured it for M14's finder).
3. `search`: M30 in Lean's interpreter. The command's own search in the interpreter is timed beside `today`, since a command could decide by it instead of by `Meta`.
4. `read`: the command's reply by reduction in `Meta`.
5. `convert`: evidence as an expression, the statement and the proof term.
6. `kernel`: the time to add the theorem.

`#logic_neg_show` does more than `today`: it confirms the full status, the cuts and the reasons, and prints a text. So `today` is a lower bound for it, and a saving that is found here
is one too. The command itself is timed on the client requests.

## The requests

- **Client:** the 216 of step M33.
- **The sample of step M33:** its 171 requests, among them the 70 that both the command and M30 answer. It has the first two of each kind, so its percentiles describe the
  sample and not a set.
- **A draw** (`draw.tsv`, seed 3901): 60 requests each of `narrow`, `wide` and `equalities` that aren't in that sample, for percentiles at the frequency of each set.
- **Challenge** (`rows.py`, seeds 3911 to 3914): four new families that are meant to be hard for M30, each with a contradiction that a sum shows (`-sum`) and with the same
  rows moved until a drawn point satisfies them (`-near`). Only M27 and M30 run on them. **Nothing here counts as a client request.**

## The measures

1. **Answers and observables**, for each client and generated request of step M33 but E: whether the plans agree; and where the shown reply of `first` differs from today's: a result's value, its
   private numbers, the certificate.
2. **Cold**: for the sample and the draw a new Lean process for each request and plan, with its stages, the whole time and the peak memory. The sample three times, in turned order; the draw once, with
   the order changing from request to request. A process is stopped after 120 seconds. A request on which a run took more than 20 seconds isn't repeated.
3. **Warm**: all client requests in one process, by the three plans and by `#logic_neg_show` itself, three times in changing order.
4. **Challenge**: answers, work and compiled time of M27 and M30. Each request that only M27 answers is kept in `only-m27.tsv`.

Reported for each class: median, 95th percentile and the most, and for the paired differences to `today` the same with the worst loss. Classes: both answer; only M30 answers; only the command
answers, eligible or not; neither. Requests with choices, and those with a checker or hints of their own, are also reported apart. A stop at the time limit is counted, never dropped.

## The rule for the advice

1. If two plans contradict each other, or a plan loses an answer that `today` has, there is no advice.
2. `after` is worth trying if, over the open requests of the sample and draw that M30 answers, the median saving is at least a third of the time of `today`, and over the requests where M30 stops the 95th percentile of the loss is at
   most 5% of the time of `today`.
3. `first` is better than `after` only if it saves at least 100 ms at the median on the **client** requests that both answer, and if every observable that it changes is named for Tim to accept.
4. If one request of the challenge is answered only by M27, that reopens the question of M27 as a second stage. The report then says what such a stage costs.
5. The advice stays provisional: fewer than 50 client requests are eligible and open today, and no record of real users exists.

## Changes after this was fixed

Before any request but two was run, the stage `rows` was added, and `eligible` was given to `Meta`: the first draft let M30 run on numbers that no command has.
M27 runs only where M30 stops, and on the first 20 requests of each file for its time: on the family `loop` it needs up to 22 s for one request, and where M30 answers it can't be the only one.

**After the challenge had run**, the family `big` was added, because M30's time grows with the largest coefficient. The requests that `plans.py worst` runs were chosen by M30's time then.

A run in which reduction in `Meta` needs more than the recursion depth of `#logic_neg_show` has no reply. It is counted apart from the time limit.
