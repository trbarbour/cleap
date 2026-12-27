# Report: step CA28T (insertions over a line that reorders them)

27 December 2026 · Claude for Timothy Barbour · Brief: CA28T in [`doc/TASK-AGDA-CA28.md`](../TASK-AGDA-CA28.md) · Builds on [CA27K](REPORT-CA27K.md) and [CA27L](REPORT-CA27L.md) · Trace [`doc/trace/CA28T.md`](../trace/CA28T.md) · Base `733a0b44388a09675337d61efdf6c5faa5c8f197`, which holds both · Sources [`agda/clients/CA28T/`](../../agda/clients/CA28T), [`agda/test/refused/CA28T/`](../../agda/test/refused/CA28T), [`agda/ca28t/`](../../agda/ca28t)

## 1. Answer

**Insertions are safe over a line that loses, repeats and reorders them, if each one names its query, the slice it starts from, the slice it leads to, and its limit of fuel.** For the generated query x + y = t, whatever arrives, the rows after all insertions are exactly the answers under the last limit accepted, and so is the status (`Safe.exact`). That holds for every target, both bounds and every list of messages.

**A client that asks again needs two tries at most** (`Safe.Try.two-tries`), whatever arrives in between.

**CA27K's rule isn't right here.** It passes over as many rows as the client has and appends the others. For x + y = 3 it gives (3,0), (0,3), (1,2), (0,3): one end twice and (2,1) never (`Controls.trimming-fails`).

| For 200,001 rows and ten limits | ms |
| --- | --- |
| Patches | 16.0 |
| Patches, a bad line and one more request | 17.0 |
| All rows each time | 321 |

## 2. The patch and the client

CA27L found that a client of x + y = t has one of three slices: `none`, `ends` (the pairs with a 0), or `whole`. A patch is `patch query base new limit change end`: the insertion `change` leads from `base` to `new`, and `end` is the status under `limit`.

The client keeps the name of its slice, a number and a status. Whoever holds the rows makes the insertions. The tests, in this order (`Accept.accept`):

| Test | If so | What the client does |
| --- | --- | --- |
| Another query? | `other` | nothing |
| A limit that is known already? | `stale` | nothing |
| Does it lead to the slice that is here? | `no-rows` | takes over the limit and the status, and no rows |
| Does it start from the slice that is here? | `taken` | hands the insertion on, and takes over all three |
| Otherwise | `gap` or `overtaken` | nothing; it may ask again |

**The result slice does two things.** A patch can still tell the status when its rows are here already. And it is the reason why two tries are enough.

**The number of rows can't replace the limit.** For x + y = 3 with bounds 4, fuels 7 and 8 give the same four rows, and only 8 ends the search (`Controls.status-alone`).

## 3. The limit protects the rows, too

In CA27K the limit was needed for the status only. **Here a client without that test goes wrong in the rows as well.** An old patch can lead back to a smaller slice, with nothing to insert. The client then believes that it has less, and takes the same rows a second time.

| Faulty client | Wrong, of 20,440 scripts | In the rows |
| --- | --- | --- |
| Without the test of the base | 6,058 | 4,903 |
| CA27K's rule: pass over and append | 5,941 | 5,451 |
| Without the test of the limit | 2,052 | 392 |
| Without the test of the query | 1,542 | 1,372 |

## 4. The assumptions

**Safety: each patch is right about its own labels** (`Safe.Honest`). It may have been made for any query, base and limit. So every patch that a right server ever sent to anyone is covered (`arrives`, `serve-honest`). The network may not alter it.

**A forged row under right labels is taken** (`Controls.forged-row`). `Accept.vouched` tells such a patch: it makes the insertion itself and compares. What passes is honest (`Safe.vouched-honest`), so a client that lets nothing else through needs to trust nobody. But it goes through all new rows and could have made them itself.

**Progress: the answer to a request has to arrive.** The client asks from the slice it has. Other messages may come first.

- The first answer is refused in one case only: the client had nothing when it asked, and the two ends came before an answer that has all rows (`one-try`).
- Then it asks again from `ends`. That answer is always of use, because after `ends` there is one more slice only.
- Nothing is assumed about the other messages except that they are honest.

## 5. Compiled

**Counted** ([`recorded.txt`](../../agda/ca28t/recorded.txt)): over the ten limits each row is made once with patches, on the bad line as well. Refused patches cost no rows here, because the program makes them only when they are used. A real server would have made and sent them.

**Measured**, median of seven rounds (range), in ms with collections:

| Client | 2,001 rows | 20,001 rows | 200,001 rows |
| --- | --- | --- | --- |
| Patches, all arrive | 0.09 (0.09-0.10) | 3.4 (2.6-4.0) | 16.0 (15.3-18.1) |
| Patches, a bad line, one more request | 0.09 (0.09-0.10) | 3.3 (2.7-3.4) | 17.0 (15.7-18.6) |
| Patches, each one vouched for | 0.27 (0.25-0.29) | 7.1 (6.4-7.9) | 54 (51-56) |
| All rows each time, the client keeps them | 0.46 (0.41-0.84) | 16.7 (15.9-21.4) | 321 (306-352) |

Allocation is 51 MB for patches at 200,001 rows, 104 MB with vouching, and 285 MB for all rows each time ([`table.txt`](../../agda/ca28t/table.txt)). Live data are 4.7, 15.5 and 40 MB ([`memory.txt`](../../agda/ca28t/memory.txt)). The middle column is one run in a fresh process, so it carries more of the fixed costs than the first, where a request is repeated 100 times.

**A trap in CA27L.** Its comparison of two numbers counts both down to 0. My first version used it for `vouched`, and the comparison hadn't finished after ten minutes. The work grows with the square of the target. CA27L's `recognise` has the same weakness for large targets. I left it as it is, since this step owns new files only.

## 6. How it was measured

- **Correctness first.** 46,753 compiled requests agree with a model in Python. It tries all pairs, prices each, and its client takes over whole lists and never inserts a block. 10,440 scripts are all those of up to three messages for two queries, with every base and the limits around the change. 10,000 are random ones for 250 queries, with patches lost, repeated and exchanged, and 5,000 have forged rows.
- **Tries:** by the model, in 3,768 cases with up to two messages before the answer 3,688 are done at once, and the other 80 with a second try, whatever comes in between again.
- **Counts** come from a program of its own (`-O0 -fhpc`), one process for each request.
- **Times** come from GHC's runtime with Agda's usual flags and `-rtsopts`, in the opposite order in every second round, after a warm-up. The start of the process, 0.24 ms, isn't counted. Every output was compared. The limits of 60 s and 4 GB weren't reached, and nothing else of mine ran.
- Intel Xeon at 2.1 GHz with four processors. Samples in [`raw.csv`](../../agda/ca28t/raw.csv).

## 7. Limits

- Two numbers of equal worth, where there are three slices. With more slices the argument for two tries changes.
- One exchange can stop a stream of patches until the client asks, as in CA27K. No patch is kept for later.
- No real network, and no format for the messages.

## 8. Recommendation

**Use these labels where answers can come in the middle,** and CA27K's where they only follow at the end. For a sender that isn't trusted, add `vouched`.

No decision of Tim's is needed for this step to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca28t/run.py check'` compares and counts, in about 4 minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca28t/run.py table agda/ca28t/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca28t/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions. Trusted besides: GHC, its counters, and the Python model.
