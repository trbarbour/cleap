# Step M89: what is compared, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-811.md`, M89. Tree: 01be3ec8 with `Cleap/Bridge/M89Stop.lean`. Nothing had been measured when this was written.

**The questions:** how many orders that ended with a refusal now end with "no solution", and what does looking for such a row cost, before or after the cleaning?

## The ways

| Way | Step M52, with the cleaner `around` | Step M53 |
| --- | --- | --- |
| `driver` | as it is | as it is |
| `end` | as it is, and then one look at the last rows if it completes | the same at every end, since its outcome has the rows |
| `made` | this step, each list looked at before it is cleaned | this step, there is no cleaning |
| `cleaned` | this step, each list looked at after it is cleaned | - |

`end` needs no new driver. So the gain of this step is what `made` has beyond `end`. The limit is 200 rows, for a list as it is made.

## The requests

All unknowns but the first are taken out, in every order.

| Set | What |
| --- | --- |
| `m52.known`, `fresh`, `unit`, `sparse`, `difference` | the requests of steps M35 and M52 |
| `m52.held` | 2,000 new ones, half in the shape of `fresh` and half of `sparse` (seeds 89 and 90) |
| `m53.known`, `fresh`, `wide` | the requests of steps M44 and M53 |
| `m53.held` | 2,000 new ones in the shape of `fresh` (seed 91) |

## The measures

1. **Replies**, for each order: how the driver ended before, whether the new one says "no solution", and after how many links. `check.py` runs both eliminations again with its own code and compares each reply of each way. A request with the new reply must have no solution among small numbers.
2. **Requests** where some order gets the new reply, and those of them where no order was complete before.
3. **Time** for all orders of a request: five runs in one process, every second one with the ways in reverse order, the median for each request. All overhead of looking is in it. The requests with the reply and those without it apart, and the requests that got slower.

**The rule:** the reply is recommended for a driver if it settles orders that `end` doesn't, and if the time on the requests without it grows by less than 5% on each set. `made` or `cleaned` is chosen by the total time.

One container, compiled Lean, nothing else running.

## Changes after this was fixed

- **The new driver was repaired and all times were taken again.** In the first run `made` needed up to 1.8 times the time of `driver` on requests without the reply. The compiled driver
  cleaned each list a second time, only to store it in the chain (`M89Stop.linked`). The replies of both runs are the same in every line. No time of the first run is used.
