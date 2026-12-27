# Report: step CA30C (a path tested with one walk)

27 December 2026 · Claude for Timothy Barbour · Brief [CA30C](../TASK-AGDA-CA30.md) (PR 1202) · Builds on [CA29S](REPORT-CA29S.md) · Trace [`doc/trace/CA30C.md`](../trace/CA30C.md) · Base `087b1f36` · Sources [`agda/clients/CA30C/`](../../agda/clients/CA30C), [`agda/test/refused/CA30C/`](../../agda/test/refused/CA30C), [`agda/ca30c/`](../../agda/ca30c)

## 1. Answer

**A path can now be tried at almost no cost beside the evidence.** The test follows the path once, marks the keys that it meets in an index, and looks up the keys of the evidence. For `weighed` with 120 keys:

| | CA29S | Here | Without a test |
| --- | --- | --- | --- |
| The test alone | 416.5 ms | 43.7 ms | |
| The client that tries the path | 553.9 ms | 178.5 ms | 230.1 ms, evidence alone |

The last two times differ by less than their spread. The answer is the same as CA29S's, proved for every path and route. The client's whole reply is the same too, so CA29S's theorems hold for it.

**The repeated walks were not what made the old test slow.** By the account they compare 0.6 million bits of keys. The other 72.6 million came from making the list of the evidence again, with walks along that list. The client here uses the list that the solver has already.

I propose no adoption. CA30Q can compare this client with the others.

## 2. What runs

- **`Once.walk`** goes through the numbers of the sum along one assignment, and marks each key in CA19G's index. A failure ends it. A key has one bit wherever it comes, because the path is a function of the key.
- **`Once.met?`** looks up each open key of a list, and stops at the first that is missing. It gives a proof or a refutation.
- **`Path.follow`** is a path given by decisions, by an index of them. It goes on at every other key.
- **`Use.tried`** is the client. It gives one list of keys to the solver, the status and the path.

## 3. The theorems

| Statement | Name |
| --- | --- |
| What is marked in the end was marked before or is met on the path, and all of that is marked | `walk-met`, `walk-keeps`, `walk-marks` |
| **The test decides CA29S's witness,** for any path, decisions and numbers | `Once.once?` |
| **The answer is that of CA29S's test,** for any path and route | `Use.same-answer` |
| The index of decisions gives the path of their list, and the same answer | `Path.same-path`, `Use.same-answer-path` |
| **The client's reply is CA29S's:** list, order, repetitions and what is told of the status, for any solver budget, fuel and decisions | `Use.same-ask`, `same-ask-path` |

None has a premise. They say nothing about cost, which section 5 counts.

## 4. Closed cases and comparison

- **A missing last key.** `weighed` with two keys: a path that says no at the last key is a witness, and one that says no at the first isn't.
- **Opposite occurrences.** `crossed` needs both bits of one key. No path is accepted (`Controls.never`). A walk that marks both sides of a choice would accept it (`why-one-path`).
- **A failure on the way** ends the walk, and what was met before it stays.

Two refused files claim that `crossed` and the path with the missing key are accepted. Each has an accepted neighbour.

**236,280 replies of the compiled program** agree with an account in Python, 146,712 of them after decisions. They cover all paths for queries with up to five keys, and for the others each path that says no once. In 2,761 of 13,132 cases the path is no witness but meets some of the keys, and in 1,586 of these it misses only one. Twelve malformed requests are refused.

## 5. Work

GHC's counts. The constructors are exactly those of the account, and so are the steps of one walk without decisions. The steps and bits are of the whole request, so for a client the solver's are in them.

| Query, path that goes on | Constructors on the path: CA29S; here | Steps in an index: test here; this client; evidence alone | Bits of keys compared: CA29S; here |
| --- | --- | --- | --- |
| `weighed` up to 40 | 820; 125 | 77,400; 80,680; 73,840 | 1,010,320; 0 |
| `weighed` up to 120 | 7,260; 365 | 1,845,000; 1,874,040; 1,815,120 | 73,219,760; 0 |
| The same, last key missed | 7,510; 370 | 1,916,394; 3,731,511; 3,630,240 | 73,895,445; 0 |
| The same, path as 120 decisions | 7,260; 365 | 3,718,320; 3,747,360; 3,630,240 | 90,793,680; 0 |
| `change` up to 120 and 60 | 16,350; 243 | 40,860; 76,980; 36,120 | 2,048,860; 0 |
| `kept-and-read` up to 120 | 7,381; 364 | 73,569; 102,613; 43,684 | 1,757,646; 0 |
| `crossed` | 10; 10 | 32; 52; 23 | 36; 0 |

- **The path is now a small part.** In `weighed` up to 120 the test adds 58,920 steps to the client: to mark the keys, to look each up once, and one step for each bit of the path.
- **The test alone looks up 14,760 keys,** because it takes them as the sum reads them, with repetitions. The client has a list of 120.
- **The keys are long.** The key of the hundredth draw has more than a hundred bits. So the index's steps grow with the square of the number of keys, although the walk doesn't.
- In the third and fourth line the program also reads the decisions of the path, with an index, in every column.

## 6. Time

Median milliseconds, with 4.4 ms for the start, of seven interleaved rounds after a warm-up:

| Query | Test: CA29S; one walk; path by index | Client: CA29S; here | Evidence alone | Second search | Ordinary search |
| --- | --- | --- | --- | --- | --- |
| `weighed` up to 40 | 11.5; 6.4; 6.7 | 18.2; 13.9 | 13.1 | 14.5 | 6.0 |
| `weighed` up to 120 | 416.5; 47.8; 43.7 | 553.9; 178.5 | 230.1 | 188.2 | 29.0 |
| The same, last key missed | 442.0; 19.5; 20.0 | 555.9; 182.6 | 179.0 | 193.9 | 38.7 |
| The same, path as 120 decisions | 523.9; 77.9; 92.5 | 649.4; 187.8 | 186.4 | 204.3 | 39.7 |
| `change` up to 120 and 60 | 15.5; 6.6; 6.0 | 19.8; 9.5 | 8.8 | 103.4 | 188.4 |
| `kept-and-read` up to 120 | 18.0; 7.3; 6.6 | 17.9; 11.5 | 8.6 | 28.9 | 30.8 |
| `crossed` | 5.3; 4.3; 4.2 | 4.1; 4.9 | 4.2 | 4.2 | 4.1 |

- **To try a path now beats a second search in `change` and `kept-and-read`,** and about equals it in `weighed`.
- **For `weighed` the ordinary search is still far quicker** than any client with evidence. Its numbers repeat 14,760 keys, and to gather them is most of the time.
- **An index of the path's decisions brings nothing here that I can measure,** though it compares no keys. With 120 decisions the spreads overlap.

[`measured.txt`](../../agda/ca30c/measured.txt) has the ranges and allocations, [`recorded.txt`](../../agda/ca30c/recorded.txt) the counts and [`raw.csv`](../../agda/ca30c/raw.csv) every sample. No request was stopped by a limit. The spreads are wide, up to 2.3 times the median. I didn't measure live memory.

## 7. Limits

- **The path must be given.** The test doesn't look for one.
- **With decisions that aren't taken into the query, each open key still goes through their list.** The clients take them first, so their list is empty.
- **There is no proved bound on the work.** The counts are of these seven requests.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca30c/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca30c/run.py check'`: a few minutes, nearly all of it for compiling. `run.py measure 7 <raw.csv>` takes as long, and `run.py table agda/ca30c/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 087b1f369ed54d39dcb70968ec6951830119a4de`: passed.
- `CLEAP_AGDA_BASE=087b1f369ed54d39dcb70968ec6951830119a4de agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else of mine running.
