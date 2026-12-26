# Report: step CA25M (changes between successive fuel limits)

26 December 2026 · Claude for Timothy Barbour · Brief: CA25M in `doc/TASK-AGDA-CA25.md` (PR 927) · Builds on [CA13D](REPORT-CA13D.md) and [CA24G](REPORT-CA24G.md) · Trace [`doc/trace/CA25M.md`](../trace/CA25M.md) · Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84` · Sources [`agda/clients/CA25M/`](../../agda/clients/CA25M), [`agda/test/refused/CA25M/`](../../agda/test/refused/CA25M), [`agda/ca25m/`](../../agda/ca25m)

## 1. Answer

**When more fuel is granted, the new answers and the new status follow from one number: how many answers were received before.** For the generated `change`, `x + 2 y = t`, an update costs at most 49 operations on numbers and then only its own rows. The earlier answers are neither made nor kept.

**It is proved for every target, both bounds, every fuel and every list of grants.** What was received and what is new are together the answers of a new search, in order, each once, with its status.

| After 900,000 answers, one more unit of fuel | New answers alone | All answers by arithmetic, less those received |
| --- | ---: | ---: |
| One update | **0.004 ms** | 177 ms |
| Ten updates | **0.009 ms** | 1,846 ms |
| Live data | **0.05 MB** | 52 MB |

**An empty update says nothing about the end.** Only the status does. For `t = 4`, four ones and two coins, fuel 4 brings nothing, fuel 5 two answers at once, and fuel 6 only the end.

## 2. Why

CA13D gives the affordable answers as a span: the first number of coins, and how many follow. With more fuel the span begins at the same number and is no shorter. So the new answers begin at *first + received*, and there are *new count - received* of them (`Updates.new-coins`).

The status is CA13D's comparison of `b + c` with the fuel. It asks for no answer.

**A session is one number.** `Updates.follow` takes the number received, the fuel and a list of grants, and gives a reply for each. It computes one span for each grant.

## 3. What is proved

For a second coin worth 2 or more. The last two rows connect it to the generated program.

| Statement | Where in `Right` |
| --- | --- |
| Received and new together are the new search's answers | `news-joined` |
| The new answers are ordered, and each comes after all earlier ones | `news-ordered`, `news-later` |
| No answer comes twice | `not-again` |
| They are the solutions whose price lies above the old fuel and within the new one | `news-to`, `news-from` |
| Their number | `news-size` |
| Every list of grants: the replies are those of a search that starts anew each time | `follow-right` |
| Every list of grants: all rows together are the answers for the whole fuel | `all-joined` |
| The same for the generated `change` | `change-news`, `change-follow` |
| At most 49 operations for an update, apart from its rows | `Work.update-cost` |

The 49 are CA13D's 45 for the span and 4 more. A row costs a few more operations, and is made when it is read.

## 4. Cases

All by `refl` in `Controls`: `t = 4`, up to four ones and two coins, from fuel 2.

| Fuel | New | Status |
| ---: | --- | --- |
| 3 | (4, 0) | cut |
| 4 | none | cut |
| 5 | (2, 1), (0, 2): the same price | cut |
| 6 | none | **exhausted** |

Also: all four in one grant, a grant of 0, grants after the end, a target without a solution, a target of 0, a coin worth 3, and three late answers with 399,998 before them.

| Faulty rule | Refuted by | Passes for |
| --- | --- | --- |
| No new answer, so nothing more | `empty-is-end`; refused `EmptyIsEnd` | the last grant |
| A new status needs a new answer | `status-needs-news` | `same-status` |
| One unit of fuel, one answer | refused `OneAtATime` | fuel 3 |
| The number received is enough for a coin worth 1 | `worth-one` | a coin worth 2 or more |

**The last row is a real limit.** With two coins worth 1 the search finds the middle solution last. Dropping the number received would repeat one answer and lose another.

## 5. Work

Counted by GHC. *Spans / steps along rows*, where each list has one step more for its end. One span is for the opening. For the search, nodes.

| Query: `t`, `b`, `c`; fuel; grants | New answers | New answers alone | All by arithmetic | All by the generated search |
| --- | ---: | ---: | ---: | ---: |
| 60, 60, 30; 30; 60 times 1 | 31 | **61 / 91** | 61 / 1,426 | 1,366,542 |
| 60, 60, 30; 60; 1: a tie | 2 | **2 / 3** | 2 / 32 | 24,149 |
| 60, 60, 30; 70; 1: nothing new | 0 | **2 / 1** | 2 / 32 | 29,454 |
| 60, 60, 30; 89; 1: the status alone | 0 | **2 / 1** | 2 / 32 | 35,431 |
| 20,000, 20,000, 10,000; 10,000; 100 times 100 | 9,999 | **101 / 10,099** | 101 / 505,000 | |
| 2,000,000, 2,000,000, 1,000,000; 1,900,000; 1 | 1 | **2 / 2** | 2 / 900,001 | |
| The same; ten times 1 | 10 | **11 / 20** | 11 / 9,000,055 | |

## 6. Time

ms for one request with all its updates, collections included. Median of seven rounds, and the range.

| Query | New answers alone | All by arithmetic | All by the generated search |
| --- | ---: | ---: | ---: |
| 60 times 1, 31 answers | **0.051** (0.046-0.067) | 0.085 (0.068-0.106) | 2,078 (2,021-2,685) |
| The tie | **0.0028** (0.0027-0.0039) | 0.0039 (0.0034-0.0050) | 37.8 (35.4-64.2) |
| Nothing new | **0.0031** (0.0022-0.0038) | 0.0041 (0.0030-0.0053) | 45.3 (44.5-59.5) |
| The status alone | **0.0031** (0.0021-0.0039) | 0.0042 (0.0030-0.0043) | 57.0 (54.9-62.5) |
| 100 times 100 more | **0.79** (0.68-1.37) | 32.8 (22.8-40.5) | |
| One more after 900,000 | **0.0038** (0.0034-0.0063) | 177 (170-204) | |
| Ten times one more | **0.0085** (0.0083-0.0114) | 1,846 (1,755-1,989) | |

- **For 31 answers the two ways by arithmetic are close,** and their ranges overlap. The gain is in late updates of long lists.
- **Allocation** for ten late updates: 0.03 MB against 2,462.
- **The search was run on the small query only.** One update there takes 38 to 57 ms, whether it brings an answer or not.

## 7. How it was measured

- **Correctness first.** 36,780 compiled requests agree with a model in Python that draws number by number, and takes as new what wasn't there before: 6,000 small queries and 126 larger ones for each of the three ways. The queries with bounds above 1,000 are compared with a price for each pair instead.
- **Four faulty clients** differ from the model on 63 to 2,994 of the small queries.
- **Counts** come from a program of its own (`-O0 -fhpc`), one process for each request ([`recorded.txt`](../../agda/ca25m/recorded.txt)). The runner fails if an update makes a row that it doesn't show.
- **Times** come from GHC's runtime, with Agda's usual flags and `-rtsopts`: 18 requests, in the opposite order in every second round, after a warm-up. Quick requests are repeated within one process, up to 3,000 times. The start of the process, 0.35 ms, isn't counted. Every output was compared. The limits of 60 s and 4 GB weren't reached, and nothing else of mine ran.
- **Live data** are the most that a full collection found, one after each 256 kB of allocation ([`memory.txt`](../../agda/ca25m/memory.txt)).
- Intel Xeon at 2.1 GHz with four processors. Samples in [`raw.csv`](../../agda/ca25m/raw.csv), tables in [`table.txt`](../../agda/ca25m/table.txt).

## 8. Recommendation

**Use this for a client that follows this query while its fuel grows.** The client keeps one number. Another query needs the same two facts: more fuel only adds at the end, and the count is known without the rows. Without the first, compare the price with both limits, as `news-to` and `news-from` say.

No decision of Tim's is needed for this step to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca25m/run.py check'` compares and counts, in about 15 minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca25m/run.py table agda/ca25m/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca25m/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its eight parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions. Trusted besides: GHC, its counters, and the Python model.
