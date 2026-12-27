# Report: step CA27K (updates over a line that loses, repeats and reorders replies)

27 December 2026 · Claude for Timothy Barbour · Brief: CA27K in `doc/TASK-AGDA-CA27.md` (PR 1016) · Builds on [CA25M](REPORT-CA25M.md) · Trace [`doc/trace/CA27K.md`](../trace/CA27K.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA27K/`](../../agda/clients/CA27K), [`agda/test/refused/CA27K/`](../../agda/test/refused/CA27K), [`agda/ca27k/`](../../agda/ca27k)

## 1. Answer

**Three labels on a reply make CA25M's updates safe: the query, the number of answers it starts after, and its limit of fuel.** Whatever arrives, in whatever order and however often, the rows that the client hands on are exactly the answers under the greatest limit it has accepted (`Safe.exact`). One retry fills any gap (`Safe.retry`).

**The client keeps two numbers and a status, and no rows.** It has to know which query it asked, too.

| For 20,001 rows in 100 updates | Rows sent | Time | Live data |
| --- | --- | --- | --- |
| Labels, every reply arrives once | 20,001 | 3.3 ms | 0.10 MB |
| Labels, a bad line, one retry | 51,800 | 5.8 ms | 1.3 MB |
| All answers each time, and the client keeps them | 1,009,952 | 114 ms | 3.6 MB |

## 2. The rule

A client that has handed on `n` rows and knows all limits below `k` decides in this order (`Accept.accept`):

| Test | If it fails | What the client does |
| --- | --- | --- |
| Is it for my query? | `other` | nothing |
| Is the limit at least `k`? | `stale` | nothing |
| Does it start at `n` or earlier? | `gap` | nothing; it may ask again from `n` |
| Does it start at `n` or later? | `partly` | `strict`: nothing. `trimming`: pass over the rows that are here |
| | `taken` | hand the new rows on, and take over the limit and the status |

The server keeps nothing. All it needs is in the request (`Paid.serve`).

## 3. What each label is for

| Label | Without it | Faulty client is wrong in |
| --- | --- | --- |
| Query | a row of another query fits by its number | 8,786 of 193,280 scripts |
| Start | rows twice, or a hole | 96,482 |
| Limit | the status falls back | 10,595, but **never in the rows** |

**The limit isn't needed for the rows.** An honest reply for a limit that is known already has nothing new after the rows that are here (`Safe.stale-adds-nothing`).

**It is needed for the status.** Limits 5 and 6 of the example have the same three answers. Only 6 ends the search. The two replies differ in nothing but limit and status, and if they are exchanged the client that believes the last one says "cut" (`Controls.falls-back`). The limit also tells the client whether a retry is still needed when the count hasn't changed.

## 4. The assumptions

**Each reply tells the truth about its own label** (`Safe.Honest`). It may have been made for any query, start and limit. So every reply that a right server ever sent to anyone is covered, and the network may lose, repeat and reorder them (`Safe.arrives`). It may not alter them.

**The labels don't check the rows.** A reply with a wrong row and a right label is taken (`Controls.wrong-row`).

**For progress one reply has to arrive.** The client asks from its count `n` for a limit. Other replies may come first and afterwards. When the answer arrives, the client has everything up to that limit.

- With `trimming` nothing else is assumed.
- With `strict` no row may arrive between the request and its answer. Otherwise the answer begins too early and is refused (`Controls.overtaken`).

**Both rules are safe. I recommend `trimming`,** because an answer to an older request is still of use. The two end differently for 10,232 of the scripts.

**One exchange stops a stream of updates.** If update 2 comes before update 1, it is refused, and then every later one leaves a gap. Nothing wrong is handed on, but nothing new either until the client asks. Keeping early replies would avoid that, at the price of storage. It isn't tried.

## 5. Coverage

| | |
| --- | --- |
| The rule (`Safe`) | every search whose answers only go on at the end when fuel is added |
| The queries (`Paid`) | `x + (p + 2)·y = t`, for every `p`, target, bounds and fuel |
| The generated program | CA11H's `change`, with `p = 0` (`change-served`, `Client.change-before`) |
| Order and multiplicity | equality of lists |
| Status | equal to that of a new search under the accepted limit |

It doesn't hold for two coins of equal worth, whose new answers come between old ones. That is CA27L.

## 6. How it was measured

- **Correctness first.** 433,212 compiled requests agree with a model in Python that tries every payment, prices each, and whose client keeps all rows. They cover every script of up to three replies for two queries (172,160) and 21,120 random scripts for 528 queries, with both rules.
- **The bad line** loses every fifth update, brings the others twice and exchanges neighbours. The client asks once at the end.
- **Counts** ([`recorded.txt`](../../agda/ca27k/recorded.txt)) come from a program of its own (`-O0 -fhpc`), one process for each request. With labels the program makes 20,101 steps along rows, and 1,010,052 without.
- **Rows sent** are computed by the model. In the compiled program server and client are one process, so the rows of a refused reply are never made. Over a real line they would be paid for.
- **Times** come from GHC's runtime with Agda's usual flags and `-rtsopts`: seven rounds after a warm-up, in the opposite order in every second one. The start of the process, 0.31 ms, isn't counted. The limits of 60 s and 4 GB weren't reached.
- **Live data** are the most that a full collection found, one after each 256 kB of allocation. With labels that is the reply in work, not something kept: 2.0 MB for updates of 20,000 rows.
- Intel Xeon at 2.1 GHz with four processors. Nothing else of mine ran.

ms, collections included, median (range):

| Client | 1,001 rows, 10 updates | 20,001 rows, 100 updates | 200,001 rows, 10 updates |
| --- | --- | --- | --- |
| Labels, all arrive | 0.0967 (0.0870-0.1316) | 3.30 (2.95-4.92) | 33.2 (29.0-42.7) |
| Labels, a bad line, one retry | 0.0968 (0.0907-0.1377) | 5.84 (4.14-6.27) | 58.6 (51.6-73.8) |
| All answers each time, labels | 0.28 (0.23-0.35) | 63.2 (47.7-106.9) | 131 (125-159) |
| All answers each time, the client keeps them | 0.32 (0.27-0.37) | 114 (108-157) | 257 (243-333) |

Allocation is in [`table.txt`](../../agda/ca27k/table.txt), live data in [`memory.txt`](../../agda/ca27k/memory.txt), samples in [`raw.csv`](../../agda/ca27k/raw.csv).

## 7. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27k/run.py check'` compares and counts, in about 4 minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca27k/run.py table agda/ca27k/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca27k/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions. Trusted besides: GHC, its counters, and the Python model.

No decision of Tim's is needed for this step to land.
