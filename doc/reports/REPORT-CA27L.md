# Report: step CA27L (the least state for inserting new payments in order)

27 December 2026 · Claude for Timothy Barbour · Brief: CA27L in `doc/TASK-AGDA-CA27.md` (PR 1016) · Builds on [CA24H](REPORT-CA24H.md) · Trace [`doc/trace/CA27L.md`](../trace/CA27L.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA27L/`](../../agda/clients/CA27L), [`agda/test/refused/CA27L/`](../../agda/test/refused/CA27L), [`agda/ca27l/`](../../agda/ca27l)

## 1. Answer

**For `x + y = t` a client needs one of three names: none, ends or whole.** With that and a new absolute limit it is told one block of new rows and the place where they go. This is proved for every target, both bounds and every sequence of limits that don't fall (`Right.all-updates`), for CA23N's generated query.

**The place is 0 or 1.** All new rows come together, before the old ones, after the first one, or behind it.

**Nothing less will do.** Any memory from which the right insertions can be computed tells the slices apart (`Right.needed`). The number of rows received does so as well (`count-enough`), since two different slices never have the same length.

**Appending isn't enough.** For 3 = x + y with bounds 4, fuel 6 gives (3,0) and (0,3), and fuel 7 puts (2,1) and (1,2) between them. No list appended to the old rows, and none put before them, gives the new ones (`Controls.append-only`, `prepend-only`).

## 2. The slices

With `t > 0`, `x` up to `b` and `y` up to `c`:

| Rows with a 0 | From ends to whole | The new rows go |
| --- | --- | --- |
| both, `t ≤ b` and `t ≤ c` | the `t - 1` rows between them | after the first |
| (t, 0) only, `c < t ≤ b` | the `c` rows with `y` above 0 | behind it |
| (0, t) only, `b < t ≤ c` | the `b` rows with `x` above 0 | before it |
| none, `t` above both | the whole line | anywhere |

**How many slices there are:**

| | Slices | Proved by |
| --- | --- | --- |
| `t > b + c` | 1: no solution | `never-any` |
| `0 < t ≤ b + c` | none, ends and whole all occur | `occurs-none`, `occurs-ends`, `occurs-whole` |
| `t = 0` | none and whole; `ends` doesn't occur | `occurs` |

Two of the three can be the same list. With no row that has a 0, `ends` is empty. With `t = 1` or a bound of 0, `ends` is the whole line, and the last insertion is empty (`Controls.no-interior`). So a query has one, two or three slices. Of 640 small lines 129 have one, 308 two and 203 three.

**The three names are a fixed size but can be one more than needed, and the row count is exact but grows with the list.** I would keep the name.

## 3. The status

It comes fresh with each update from CA20M's rule, `b + c ≤ limit`. It is no part of the memory. In the example it changes at limit 8, after the last row came at 7.

## 4. Keeping a slice and checking one

**Keeping needs no look at the rows. Checking goes through all of them.** They are two operations.

- **Kept:** if the client's list came from these updates, it is the search's list. The theorem assumes a right start.
- **Supplied from elsewhere:** `recognise` compares the rows with the slices and names the one that fits, or refuses. What it names may be updated (`recognised`), and every slice of the search is recognised (`all-recognised`).

**The right length isn't a check.** (2,1) and (1,2) are as many as the two ends. The insertion takes them, and the client then has both rows twice (`Controls.count-is-no-check`; refused `CountIsNoCheck`).

## 5. Compiled

ms, collections included, median of seven rounds (range):

| Client | 1,001 rows, 2 limits | 1,001 rows, 20 limits | 200,001 rows, 2 limits | 200,001 rows, 20 limits |
| --- | --- | --- | --- | --- |
| Insertions | 0.0897 (0.0716-0.1049) | 0.0993 (0.0819-0.1100) | 64.7 (57.8-81.7) | 58.5 (55.8-66.3) |
| The whole list each time | 0.0707 (0.0614-0.0991) | 0.44 (0.41-0.64) | 55.9 (52.8-74.9) | 551 (541-790) |

**The gain is in the later limits, which bring no row.** With two limits insertions save nothing, since almost all rows are new at the second one. That holds for this query in general: the rows come at two limits only.

The number of rows made confirms it ([`recorded.txt`](../../agda/ca27l/recorded.txt)): 200,000 in both cases with insertions, and 200,001 or 3,800,019 without. Live data are the same, 18 to 21 MB, because both clients keep the list ([`memory.txt`](../../agda/ca27l/memory.txt)).

## 6. How it was checked

- **12,832 compiled requests** agree with a model in Python that tries every pair and prices it. It knows no slices and no places. They cover all 640 lines with bounds up to 7 and targets up to two above both, with four sequences of limits each. The runner also tests that two slices never have one length.
- **Three faulty clients** are wrong: appending and prepending for 147 lines each, and always inserting after the first row for 56.
- **Counts** come from a program of its own (`-O0 -fhpc`), one process for each request.
- **Times** come from GHC's runtime with Agda's usual flags and `-rtsopts`, in the opposite order in every second round, after a warm-up. The start of the process, 0.29 ms, isn't counted. Limits of 60 s and 4 GB, not reached. Nothing else of mine ran.
- **Live data** are the most that a full collection found, one after each 256 kB of allocation.
- Intel Xeon at 2.1 GHz with four processors. Samples in [`raw.csv`](../../agda/ca27l/raw.csv), allocation in [`table.txt`](../../agda/ca27l/table.txt).

## 7. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27l/run.py check'` compares and counts, in about 4 minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca27l/run.py table agda/ca27l/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca27l/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions. Trusted besides: GHC, its counters, and the Python model.

No decision of Tim's is needed for this step to land.
