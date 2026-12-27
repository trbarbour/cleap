# Step M146: when `#logic_neg_show` reads the names, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1147.md`, M146. Tree: main 087b1f36.

**The question.** `#logic_neg_show` settles an answer (its test for total inputs is proved instead of computed), records the table's reply with the kernel's check, reads the names of the unknowns, and writes the text. Step M135 found that it can stop at Lean's heartbeat limit while it reads the names, after the reply was checked. What is
better if the names are read before the record, or before the settlement, and what is worse?

**The three orders.** `now` is the library's `#logic_neg_show`. `record` is `#m146_show_record` and `settle` is `#m146_show_settle` of `Names.lean`: the same functions, with the names read before the record, or before the answer is settled.

## The requests

- **sample**: the 77 of step M135's second part, written by its own `queries.py`. `digits:9` is among them. Their names are `x0`, `x1`, ….
- **places**, **hard**, **weeks**: step LU4's requests, by its own `measure.py`. They have named inputs and private unknowns of the checked-in clients.
- **Controls** in `Cleap/Tests/M146Names.lean`: a query that wasn't generated and brings no names; names that can't be read; an answer over another library, whose reply can't be read; both faults together; unusual names.

## The runs

One after another in one process for each file, on an idle machine. Each run has a thread of its own, because the kernel counts its heartbeats for each thread and goes on counting from check to check (step M116):

1. `m146_trace`: the parts of the command in today's order: taking the answer apart, settling, recording, naming, rendering.
2. `m146_time`: each request in each order at Lean's usual limit of 200,000. `places` and `hard` three times, the others once. Which order is first changes from request to request and from time to time.
3. `m146_edge`, for eight sample requests: for each order the least limit at which it has a reply, by bisection, and then what every order says at each of the three limits, at one less, and at one more. This needs no idle machine, since only heartbeats count.

**Changed during the run:** first `m146_trace` had no limit at all. The first `thick` requests then took minutes, as step M135 had seen, and I had overlooked that. Now the record has the usual limit there, counted from its own start. The run was stopped and begun again from nothing. No rule was changed.

## The rules

- **The same bytes**: wherever `now` has a reply, both other orders have the same text. Where `now` has an error that isn't Lean's limit, the others have an error too, and its text is compared.
- **No answer is lost** at 200,000. Each request where `now` stops and another order replies is named.
- Each difference at an edge is named, with the part that stopped.
- Every request whose median is more than 100 ms higher than with `now` is named.
- **The failures that move earlier** are stated: which part can fail after which other one in each order.

**Known before this was written.** The programs were tried on the first eight sample requests, on `hard`, and at the edge of `twos:10^308`. No text differed. That request needs a limit of 6,284 today and 4,018 in both new orders. On the file's own thread the least limits rose from run to run, so each run got a thread of its own.

**Expected.** Names cost less than a millisecond. No text differs. `digits:9` has a reply in the two new orders and none today. Both new orders have the same least limits, or nearly, since the settlement is short.
