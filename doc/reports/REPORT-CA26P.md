# Report: step CA26P (one report for the installed client)

27 December 2026 · Claude for Timothy Barbour · Brief [CA26P](https://github.com/trbarbour/cleap/pull/975) · Builds on [CA25C](REPORT-CA25C.md), [CA24P](REPORT-CA24P.md) and [CA19F](REPORT-CA19F.md) · Trace [`doc/trace/CA26P.md`](../trace/CA26P.md) · Base `1456731c` · Sources [`agda/clients/CA26P/`](../../agda/clients/CA26P), [`agda/test/refused/CA26P/`](../../agda/test/refused/CA26P), [`agda/ca26p/`](../../agda/ca26p)

## 1. Answer

**A handle answers every sequence of quick and final demands as `CA19F.Client` does, and makes one report for all of them.** The installed client makes one for each demand.

- **What was told at once stays.** After the outcome is settled, the quick reply still says "unknown" if it said so before. This is proved for any sequence of demands.
- **Quick, then final:** 19.1 ms instead of 24.7 for a partly refuted query, and 82 instead of 142 where there is no package. With a large frontier of skipped subtrees it is 512 instead of 597.
- **Final first holds no more memory:** 1.1 MB for 1,375 skipped subtrees. A version that keeps two values holds 16 MB.

The handle is private. `CA19F` isn't changed, and I don't propose an interface here.

## 2. The handle

It is CA25C's, with the installed client's keys: those of all draws, for the solver and for the status. What it tells has the installed type `Told`, without a reason.

The query, its supply and arguments, the solver budget and the fuel are in the type `Handle`. A handle keeps the results and a proof that they are what these inputs give. Indexes and evidence aren't in the type, because the installed client has no choice of them.

| For every handle | Name in `Right` |
| --- | --- |
| **Every sequence of demands gets the replies of the installed client, asked anew for each** | `same-replies` |
| **After any demands, the quick reply is the one of the start** | `quick-stays` |
| After any demands, settling gives the same outcome | `settles-alike` |
| The replies are right for the ordinary search | `answers-kept`, `told-kept`, `outcome-kept` |
| Two handles for the same inputs keep the same results | `any-handle` |

## 3. A wrong input

A report for another input can give a wrong reply. `Controls` has a case for the query, the fuel and the budget. For example, `wider 9 0 4 2` is cut with fuel 5 and exhausted with fuel 6.

Such a handle can't be made. Three refused files try it: `WrongQuery` packs the results of another query, and `WrongFuel` and `WrongBudget` use a handle for another number. Each has an accepted neighbour.

## 4. Reports are counted in the compiled client

GHC counts how often a function is entered. Each cell has the reports made and the nodes that settling visits:

| Case | Way | q | o | q o | o q | o o q | o q o q |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Partly refuted, 250 skipped | Handle | 1; 0 | 1; 10,630 | 1; 10,630 | 1; 10,630 | 1; 10,630 | 1; 10,630 |
| | Installed | 1; 0 | 1; 10,630 | 2; 10,630 | 2; 10,630 | 3; 21,260 | 4; 21,260 |
| Large frontier, 1,375 skipped | Handle | 1; 0 | 1; 141,325 | 1; 141,325 | 1; 141,325 | 1; 141,325 | 1; 141,325 |
| | Installed | 1; 0 | 1; 141,325 | 2; 141,325 | 2; 141,325 | 3; 282,650 | 4; 282,650 |
| Cut is told | Handle | 1; 0 | 1; 0 | 1; 0 | 1; 0 | 1; 0 | 1; 0 |
| | Installed | 1; 0 | 1; 0 | 2; 0 | 2; 0 | 3; 0 | 4; 0 |

Here q is a quick demand and o a final one. The gathering of the keys, the test of the status and the nodes of the pruned search follow the same pattern, and the script checks it for all eight cases. A handle that is only asked quickly doesn't settle. Without a package the ordinary search is done once.

## 5. Time and memory

Seven interleaved rounds after a warm-up. Median milliseconds, and the live memory in MB:

| Case | Demands | Handle | Installed, asked again | Two values |
| --- | --- | --- | --- | --- |
| Partly refuted | q | 11.5; 0.27 | 10.9; 0.27 | 11.4; 0.27 |
| | q o | **19.1**; 0.27 | 24.7; 0.27 | 19.5; 0.27 |
| | o q | **19.8**; 0.27 | 25.4; 0.27 | 19.5; **1.28** |
| | o o q | **19.2**; 0.27 | 39.1; 0.27 | 20.0; 1.28 |
| Large frontier | q | 94.2; 1.11 | 93.0; 1.11 | 93.9; 1.11 |
| | q o | **511.5**; 1.11 | 597.1; 1.11 | 515.6; 1.11 |
| | o q | **515.9**; 1.11 | 604.3; 1.11 | 502.9; **16.04** |
| | o q o q | **513.6**; 1.11 | 1,185.1; 1.11 | 514.2; 16.04 |
| Cut is told | q o | **15.4**; 0.35 | 23.5; 0.35 | 15.2; 0.35 |
| No package | q o | **81.1**; 0.10 | 141.6; 0.10 | 78.8; 0.10 |

**One demand costs the same with a handle and without.** The differences are within the ranges.

**Final first.** While the outcome is being settled, a quick reply that nobody has asked for yet must not refer to all skipped subtrees. CA25C's one value for the verdict and the settling does that here too. The control keeps two values. Its replies are proved equal (`Controls.apart-same`), and only the memory shows the difference.

[`measured.txt`](../../agda/ca26p/measured.txt) has all cases with their ranges, and [`raw.csv`](../../agda/ca26p/raw.csv) every sample.

## 6. What was checked

- **440,640 replies of the compiled program** agree with CA24P's account in Python: 8,640 queries, six sequences and three ways. The status isn't told in 1,163 of the queries.
- The counts are compared with a prediction for each case, sequence and way.
- Three refused files.

## 7. Limits

- That one report is made is a fact about the compiled program and not a theorem. Agda's equations don't say how often a value is computed.
- A handle is kept as long as someone refers to it. Its answers stay in memory, and its report until both parts have been asked for or settled.
- `keep-made` and the two views of the result are CA25C's, so this study depends on its module.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca26p/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26p/run.py check'`: about three minutes. `run.py measure 7 <raw.csv>` takes three, and `run.py table agda/ca26p/raw.csv` prints the recorded times.
- `python3 agda/caf3/gate.py inventory --base 1456731cf8223e33f5154ca02dba741b2117dc49`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else running.
