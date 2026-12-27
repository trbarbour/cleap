# Step M133: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-1017.md`, M133. Tree: d6dcdf9a with `Cleap/Bridge/M133First.lean`. When this was written `M133Tests` had passed, and no request below had been run in any order.

**The question:** step M51's finder makes the lines of the archive for a divided row, and then asks if an active fact implies the row. What does asking first save, if nothing else changes?

## The requests

| Set | What | Size | Edits |
| --- | --- | ---: | --- |
| `near`, `near2`, `crowded` | step M41's and M51's sets, used in step M119 | 114, 54, 200 | all |
| `coupled`, `small` | step M34's sets, the first ones of each, used in step M119 | 1,000, 1,000 | one |
| `units` | **new, no divisions among the guards**: 3 to 5 unknowns, 4 to 7 guards, coefficients up to 1, constants up to 5 (seed 1331) | 1,000 | one |
| `twos` | new, the same with coefficients up to 2 (seed 1332) | 1,000 | one |
| `nines` | new, 3 or 4 unknowns, 3 to 5 guards, coefficients up to 9, constants up to 40 (seed 1333) | 1,000 | one |
| `sixties` | **new, many attempts**: coefficients up to 60, constants up to 200 (seed 1334) | 300 | one |

Each request goes through step M51's rounds (8 rounds, 2,000 simplex steps, 1,000 lines, dominance and eviction on), with 60 and with 15 active facts. Then it is edited as in step M119:
a guard goes (`drop`), its constant is 1 smaller or larger (`looser`, `tighter`), a coefficient is 1 larger (`coefficient`), or a derived fact goes (`leave`). With `one`, the number of the
request says which. **A case** is an edited state, and every case counts, also those without divisions.

## The ways

All go on from the same edited state, with the same limits. None remembers a division.

| Way | What |
| --- | --- |
| `line` | the lines first, then the question, then the place |
| `look` | the question first, then the lines, then the place. **The same work in another order, and none of it twice** |
| `twice` | the question first, and then step M51's `State.add`, which asks again. This is what a patch of one line would do. For comparison only |
| `m51` | step M51's own rounds. It should be like `line`, and shows how much the comparison can be trusted |

## The measures

1. **Agreement**, in every case: the same reply with the same derivation, the same rounds and simplex steps left, and the same state (archive, facts, counters, flags) as `m51`. The divisions of
   each round by themselves give the same states too. Step M23's check must accept the archive. A failure ends the run.
2. **Counts:** divisions, those whose row wasn't new (**vain**), and the lines made for them. By `vain` in the module each makes a copy of the archive with one or two lines more, and
   `first.py` checks the sums against that.
3. **Time** of the compiled code, median of five, the ways in turn: the whole search from the edited state on, and all its divisions by themselves (**pass**).
4. **Small objects**, once, for the same two.

## The rules

For each limit and each set, on the sums over its cases:

- **R0, the comparison is fair:** `m51` takes 0.97 to 1.03 of the time of `line`. A set that fails this is reported, and no claim is made about its time.
- **R1, no loss:** `look` takes at most 1.01 of the time of `line` in every set, and makes no more objects.
- **R2, worth it:** `look` takes at most 0.95 of the time of `line` in at least half of the 18 combinations of set and limit.
- **R3, the tail:** among the cases in which `line` takes 0.1 ms or more, the 95th percentile of `look`/`line` is at most 1.05.
- **R4, the patch of one line is enough** if `twice` is within 0.01 of `look` in every set.
- **Expected:** the more lines the archive has when a vain division is made, the more is saved. The divisions are grouped by that number: below 10, below 50, below 200, more. The ratio of
  `look` to `line` for the pass should fall from group to group.

`look` is recommended for step M51's finder if R1, R2 and R3 hold. Whether anything adopts that finder isn't decided here.
