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

### The second set, committed after the first run and before the second

The first run (`agda/ca10c/recorded/first.csv`, program of commit `5096822`) settled 3 to 5, and showed that the families of the first set are no fair test of 1 and 2. The query's words share their ends, so all of them take 2n+1 cells. In the first families each word was a list of its own, and all of them took n² cells. The same words then took 5.3 and 5.4 times as long at 1200 and 1500, though no count differs. The fitted numbers were useless: a binding came out at −4793 ns. So `nested` makes families with the query's own layout. They differ from it in the bits alone.

6. `g`, which has the query's words, takes the query's time for its lookups, within the spread of the samples.
7. `m`, with 25% of the calls at 1500, 33% at 1200, 38% at 900 and 52% at 600, takes that part of the time of `g`.
8. `r`, with 0.2% of the calls at 1500, takes less than 2% of the time of `g`. It should take more than its calls alone suggest, since a call that ends a comparison also fetches the next binding.
9. Separate words cost no more than shared ones while they fit in the processor's second-level cache (2 MB, which is reached at about 290 words), and more beyond.
