# Report: step CA34C (the repeated sum, made by halving)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA34.md` (PR 1439), CA34C · Trace [`doc/trace/CA34C.md`](../trace/CA34C.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34C/`](../../agda/clients/CA34C), [`agda/test/refused/CA34C/`](../../agda/test/refused/CA34C), [`agda/ca34c/`](../../agda/ca34c)

## 1. Answer

**The sum itself gets very short, and the search gets nothing from it.** CA33C writes a price y × q as q uses of y. Here the same sum is made by halving q, and both halves are ONE sum in memory. A million uses then take about 25 sums and no measurable memory. But the solver visits every use, so a call takes the same steps, the same time and nearly the same memory as before. **I'd keep CA33C's sum and its limit of about 20.**

**The outcome is the same,** for q = 0, any other q, any budget and fuel, and after any preset decisions (`balanced-right`, `balanced-after-right`, `as-right-growing-after`). The proof doesn't depend on halving. It holds for any way to put 3 + q uses of y together (`any-shape`).

## 2. The three costs

**Making the sum.** Entries of the function that makes it, and the most live memory:

| q | Balanced | CA33C | Balanced, live MB | CA33C, live MB |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 5 | 20 | | |
| 1,000 | 10 | 1,000 | 0.05 | 0.07 |
| 100,000 | 17 | 100,000 | 0.05 | 0.88 |
| 1,000,000 | | | 0.05 | 8.35 |

A million uses take 1 ms to make and 13 ms to visit once, against 39 and 64 ms for CA33C.

**What the solver visits.** One call for the tiny problem (run 4, up to 4 short and 2 long pieces). The two sums give the same numbers in every case that was counted:

| q | Uses listed | Entries that count a variable | Steps | Steps of the ordinary search |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 94 | 300 | 82 | 107 |
| 100 | 414 | 5,460 | 322 | 107 |
| 200 | 814 | 20,910 | 622 | 107 |
| 400 | 1,614 | 81,810 | 1,222 | 107 |

The landed `CA18B.Hints` first makes a flat list of all uses (`items`), and the sharing ends there. Then it counts each use's variable in that list, which is q² work. Sharing could only help a solver that knows how often a variable comes, without listing it. That would be a change to `CA18B`, or a package language with a multiple of a draw.

**Peak live memory of a call:** equal up to q = 20. At q = 1,000 it's 17 against 24 MB for run 100, and 68 against 62 MB for run 999.

## 3. Times

Medians of seven rounds in ms a call, without the start of 4.3 ms:

| Problem | q | Balanced | CA33C | Product, ordinary search |
| --- | ---: | ---: | ---: | ---: |
| tiny: run 4, 4 short, 2 long | 3 | 0.046 | 0.045 | 0.024 |
| | 20 | 0.15 | 0.15 | 0.044 |
| | 1,000 | 2,078 | 2,088 | 0.9 |
| | 10,000 | stopped at 60 s | stopped at 60 s | |
| run 20, 10 short, 5 long | 20 | 0.066 | 0.070 | 0.19 |
| | 1,000 | 17 | 18 | 2.4 |
| run 100, 100 short, 30 long | 3 | 34 | 35 | 406 |
| | 20 | 28 | 28 | 395 |
| | 1,000 | 2,460 | 2,381 | 1,733 |
| run 999, 120 short, 60 long, fuel 60 | 3 | 2.4 | 2.4 | 466 |
| | 20 | 55 | 58 | 535 |
| | 1,000 | 478 | 460 | 4,392 |

- **The two sums never differ by more than the spread of the samples.**
- **Where the bounded expansion wins:** large problems with a small q. For run 100 with q = 3, either sum is about 12 times as fast as the ordinary search.
- **Where it loses:** the tiny problem, at every q. With q = 1,000 it takes 2 s instead of 1 ms.

## 4. The cap

`ask-capped` compares q with the cap before any sum is made, and above it takes the ordinary search. The cap never changes the outcome (`capped-right`, `capped-after-right`). For a million the count of sums made is zero, and the tiny problem takes 0.41 s with the cap and 0.38 s without it. That time is the ordinary search's own, which multiplies out y × 1,000,000 in unary.

**A short sum is no reason for a higher cap,** since what the cap bounds is the visits.

## 5. Controls

- **By hand:** the sums for 1 to 5 uses, 1,024 uses made with ten sums, q = 0, small charges, too little fuel, presets with contradicting decisions, a million behind the cap, and a sum with one use too few.
- **Compiled:** 66,502 searches, 52,836 of them after decisions, agree with CA33C's account in Python. So do 314 sums, for the number of their uses and of the sums on the way down.
- **Eight wrong programs,** all noticed: seven by 142 to 21,068 replies that differ, and the one that ignores the cap by the count of sums made.
- **Three refused files,** each with an accepted twin: `OneUseShort`, `ShortVisit` and `NotTheSameSum`.

## 6. Limits

- The theorem is about outcomes as values. That both halves are one sum in memory is a fact about GHC, seen in the counts and the memory, and not proved.
- Four problems on one host, whose rounds differ by up to a factor of two. The counts don't depend on the host.
- It's the shape of CA33C's problem: two draws up to a bound, and a price that is a multiple of one of them.
- Live memory is `max_bytes_used` with `-A64k -G1`, where every collection is complete. CA33C's figures were sampled with a larger nursery.

## 7. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca34c/run.py check'`, and `fault`, `memory`, `measure 7 raw.csv`. They take 5, 6, 9 and 13 minutes.
- Startup, ranges, allocation and all samples are in `agda/ca34c/recorded/`. The two runs with q = 10,000 were made once, after the rounds. Nothing in the rounds was stopped.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca34c/roots.txt)`. Inventory: `agda/caf3/inventory/CA34C.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=792233c37b65f754441c27bf58c994f6867b4e09 agda/scripts/check.sh`. CI runs all of it, but not `run.py`.
- Trusted: Agda and GHC of the pin, and the driver's one postulate for input and output. No unresolved assumption.
