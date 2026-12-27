# Report: step CA29B (one report for the improved client)

27 December 2026 · Claude for Timothy Barbour · Brief [CA29B](../TASK-AGDA-CA29.md) (PR 1148) · Builds on [CA26P](REPORT-CA26P.md), [CA27O](REPORT-CA27O.md) and [CA25C](REPORT-CA25C.md) · Trace [`doc/trace/CA29B.md`](../trace/CA29B.md) · Base `b19ded70` · Sources [`agda/clients/CA29B/`](../../agda/clients/CA29B), [`agda/test/refused/CA29B/`](../../agda/test/refused/CA29B), [`agda/ca29b/`](../../agda/ca29b)

## 1. Answer

**CA26P's handle works for `CA19F.Improved` too.** It answers every sequence of quick and final demands as that client does when it is asked anew each time, and it makes one report for all of them.

- **The quick reply stays.** What was told at once is told again after the outcome is settled. This is proved for any sequence, and a case shows it where the default client's quick reply is "unknown".
- **The client is in the type.** A handle of the default client isn't accepted for the improved one, even where both give the same replies.
- **Time:** quick, then final takes 14.6 ms instead of 19.5 where only the improved client knows the status. For four demands with a large frontier it is 536 ms instead of 1,327. One demand costs the same with a handle and without, within the spread.
- **Memory:** the skipped subtrees are let go while they are settled, in any order of demands. A version with two values keeps all 1,375 until the end.

The handle is private. No installed module changes, and I don't propose an interface.

## 2. The handle

`Handle p k m o s γ` belongs to a client p, a solver budget k, a fuel m, and a query with its supply and arguments. `p` is `standard` for `CA19F.Client` or `improved` for `CA19F.Improved`. For `standard` it keeps what CA26P's handle keeps, and `adopt` turns such a handle into one of these.

For `improved` the solver gets the sum's keys behind the first key of all draws, and the status is judged by the sum's keys, as in the client.

| For every handle, of either client | Name in `Right` |
| --- | --- |
| **Every sequence of demands gets the client's replies, asked anew for each** | `same-replies` |
| **After any demands, the quick reply is the one of the start** | `quick-stays` |
| After any demands, settling gives the same outcome | `settles-alike` |
| The replies are right for the ordinary search | `answers-kept`, `told-kept`, `outcome-kept` |
| Handles of the two clients settle alike | `final-coincides` |
| What a handle of the default client tells at once, one of the improved client tells too | `nothing-lost` |

## 3. A handle of the other client

The final outcome is always the same for both clients. So it can't show that a wrong handle was used, and only the quick reply differs. In `Controls`, `wider 4 3 4 2` with fuel 6 ends. The default client tells nothing of the status, and the improved one tells "exhausted". With fuel 5 neither tells anything.

Four refused files, each with an accepted neighbour:

- `OtherClient` uses a default handle for the improved client, with fuel for all keys. There all replies are equal (`alike`), and it is refused all the same.
- `Repacked` packs what a default handle keeps into an improved one. The constructor asks for a proof, and there is none.
- `EarlierHandle` adopts a CA26P handle for the improved client.
- `WrongFuel` uses a handle for another fuel.

Where both clients keep the very same results, a user could pack them again with a proof. That is harmless, because then every reply is right for both.

## 4. Reports

GHC counts how often a function is entered. Each cell has the reports made and the nodes of the ordinary search that settling visits. Here q is a quick demand and o a final one:

| Query | Way | Nothing | q | o | q o | o q | o q o q |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Only improved knows | Handle | 0; 0 | 1; 0 | 1; 0 | 1; 0 | 1; 0 | 1; 0 |
| | Asked again | 0; 0 | 1; 0 | 1; 0 | 2; 0 | 2; 0 | 4; 0 |
| | Default client's handle | 0; 0 | 1; 0 | 1; 10,630 | 1; 10,630 | 1; 10,630 | 1; 10,630 |
| Neither knows | Handle | 0; 0 | 1; 0 | 1; 10,320 | 1; 10,320 | 1; 10,320 | 1; 10,320 |
| | Asked again | 0; 0 | 1; 0 | 1; 10,320 | 2; 10,320 | 2; 10,320 | 4; 20,640 |
| Neither, large frontier | Handle | 0; 0 | 1; 0 | 1; 139,800 | 1; 139,800 | 1; 139,800 | 1; 139,800 |
| | Asked again | 0; 0 | 1; 0 | 1; 139,800 | 2; 139,800 | 2; 139,800 | 4; 279,600 |

- A handle that nobody asks makes no report.
- A handle that is given up after each demand and opened again does what asking again does.
- The script compares every count with a prediction, for seven queries, five ways and seven orders.

## 5. Frontiers

A report holds a record for each skipped subtree, until the status is settled. GHC's heap profile counts them while the program runs, every 10 ms. The case has 1,375. Each cell has the most that were alive, and how many after three quarters of the samples:

| Demands | Handle | Asked again | New handle each time | Default client's handle | Two values |
| --- | --- | --- | --- | --- | --- |
| q o | 1,360; 134 | 1,373; 169 | 1,375; 230 | 1,374; 151 | 1,357; 135 |
| o q | 1,374; **118** | 1,374; 0 | 1,367; 0 | 1,374; 104 | 1,375; **1,375** |
| o q o q | 1,369; **119** | 1,374; 406 | 1,374; 463 | 1,370; 189 | 1,375; **1,375** |

**Final first.** With two values, one for what is told and one for the settled status, a quick reply that nobody has asked for yet still refers to all records. The one value of CA25C doesn't, also with the improved keys. The live memory says the same: 1.08 MB, and 15.80 with two values.

**Given-up handles** never hold two frontiers at a time.

The sampling is by the clock, so the second numbers change from run to run. "Asked again" makes its second report late, which is why it shows 0 there.

## 6. Time

Seven interleaved rounds after a warm-up. Median milliseconds and allocated megabytes, with about 5 ms for the start of the program:

| Query | Demands | Handle | Asked again | Default client's handle |
| --- | --- | --- | --- | --- |
| Only improved knows | q | 15.0; 12.5 | 14.7; 12.5 | 15.6; 15.3 |
| | q o | **14.6**; 12.6 | 19.5; 25.0 | 22.0; 19.5 |
| | o q | **12.1**; 12.6 | 20.7; 25.0 | 24.6; 19.5 |
| | o q o q | **13.1**; 12.6 | 31.3; 49.8 | 24.4; 19.5 |
| Neither knows | q o | 24.1; 16.6 | 27.1; 28.9 | 21.6; 19.4 |
| | o q o q | **23.1**; 16.6 | 53.5; 57.8 | 23.1; 19.4 |
| Neither, large frontier | q | 96.6; 156.6 | 107.9; 156.6 | 100.5; 172.0 |
| | q o | 631.7; 212.6 | 656.4; 369.0 | 558.3; 228.0 |
| | o q o q | **536.4**; 212.8 | 1,326.7; 737.8 | 664.6; 228.2 |
| No package | o q o q | **117.5**; 341.0 | 333.6; 1,363.6 | 106.3; 341.0 |

Bold marks where the ranges of the handle and of asking again don't overlap. **For one quick and one final demand with a large frontier the time gain is within the spread.** Settling is most of that work, and both do it once. The allocation shows what is saved: 157 MB.

[`measured.txt`](../../agda/ca29b/measured.txt) has all cases, with their ranges, and [`raw.csv`](../../agda/ca29b/raw.csv) every sample.

## 7. What was checked

- **380,820 replies of the compiled program** agree with the accounts of CA27O and CA24P in Python: 17,310 queries and eleven pairs of way and order. The default client doesn't tell the status in 2,847 of the queries, and the improved one in 1,893.
- Seven malformed lines are refused.

## 8. Limits

- That one report is made is a fact about the compiled program and not a theorem. Agda's equations don't say how often a value is computed.
- A handle that is asked quickly and then kept holds its frontier until it is settled or given up.
- The study rests on CA25C's `keep-made` and CA26P's replies, and on CA27O's proofs through `CA19F.ImprovedRight`.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca29b/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca29b/run.py check'`: about eight minutes, most of it for compiling. `run.py measure 7 <raw.csv>` takes about ten, and `run.py table agda/ca29b/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base b19ded70933e805712f383c5b68402905aaaf960`: passed.
- `CLEAP_AGDA_BASE=b19ded70933e805712f383c5b68402905aaaf960 agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else of mine running.
