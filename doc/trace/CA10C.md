# Step CA10C: what the baseline search costs (24 December)

Source: `doc/TASK-CA10C.md` (PR 453). Report `doc/reports/REPORT-CA10C.md`.

## Predictions, committed before the first timed run

The hypothesis is that the lookups dominate, and in them the equal bits that `sameID` passes over. If so, on chains of 600 choices and more with the same lengths and outcomes:

1. The family `half`, which has half the equal bits of `prefix`, takes about half of the time that `prefix` takes for its lookups.
2. The family `scattered`, with fewer equal bits than comparisons, takes less than 5% of it.
3. The same query without lookups takes less than 5% of the baseline at 1500, and grows no faster than quadratically.
4. Rendering the answers adds less than 5% at 1500.
5. Asking for the status alone, or stopping with half the fuel, changes the time as the count of bits does: not at all, and to an eighth.

`measure.py` adds numbers. It fits the seconds for a binding and for a bit to `prefix` at 600 and 900 alone, and prints what follows for the other sizes and families before it runs them. The hypothesis falls if `scattered` or the query without lookups takes a time comparable to the baseline.
