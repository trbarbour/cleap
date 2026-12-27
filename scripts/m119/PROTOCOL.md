# Step M119: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-976.md`, M119. Tree: d4b040b4 with `Cleap/Bridge/M119Retry.lean`. When this was written `M119Tests` had passed, and `rounds` had run on no request below.

**The question:** step M51's search ends, and one guard or one fact changes. How many of the divisions that were tried needn't be tried again, by which rule, and what would go wrong without
one?

## The requests

| Set | What | Size |
| --- | --- | ---: |
| `near`, `near2` | step M41's and M51's neighbours of hard exclusions, all of them | 114, 54 |
| `coupled`, `small`, `crowded` | step M34's and M51's sets, the first ones of each | 1,000, 1,000, 200 |
| `later` | drawn for this step (seed 119): 3 or 4 unknowns, 3 to 5 guards, coefficients up to 9, constants up to 40 | 1,000 |

Each request goes through step M51's rounds (8 rounds, 2,000 simplex steps, dominance and eviction on), without step M30's finder before them. **There are two limits of active facts:** 60, as
step M51 recommends, and 15, so that evictions happen. **A case** is a request whose table isn't empty at the end, with one of these edits:

| Edit | What |
| --- | --- |
| `drop` | one guard goes |
| `looser`, `tighter` | the constant of one guard is 1 smaller or larger |
| `coefficient` | one coefficient of a guard is 1 larger |
| `leave` | one active fact goes that was derived, if there is one. The guards stay |

The guard, the fact and the coefficient are the ones with the number of the request, modulo how many there are.

## The ways

All go on from the same edited state (`edited`, `leave`).

| Way | What |
| --- | --- |
| `m51` | step M51's rounds, which know no table |
| `clear` | this step's rounds with an empty table |
| `named`, `exact` | with the table settled by these rules |
| `unsettled` | with the old table as it was, a **wrong** use. For the count of mistakes only |
| `place` | with a table that goes by the place of a guard or the number of a line, a **wrong** use. For the count of mistakes only |

## The measures

1. **Agreement.** `clear`, `named` and `exact` must have `m51`'s reply, facts and archive in every case. Step M23's check must accept the archive after each edit, and each active fact must be
   in it. `retry.py` works out without Lean which attempts stand after the edit, and must count as many as `exact` keeps. It also tries all small numbers that satisfy the edited guards on
   every active fact. Any failure ends the run.
2. **Attempts** before the edit, and how many `named` and `exact` keep. The others are the invalidations. `clear` keeps none.
3. **Divisions** that each way looks at until its end, and those left out. Attempts lost to evictions during the search.
4. **Mistakes:** in how many cases `unsettled` and `place` end with another reply, or with other facts.
5. **Time** of the compiled code from the edited state on, the settling of the table included: median of three, the ways in turn. Small objects once.

**The rules**, for each limit and each set with 100 cases or more:

- **Keeping attempts is worth it** if `exact` looks at 25% fewer divisions than `clear` (sums over all edits).
- **`named` is recommended before `exact`** if it keeps at least 95% of the attempts that `exact` keeps.
- **It is recommended for a finder** if the better of the two takes at most 95% of the time of `clear` in each set.
