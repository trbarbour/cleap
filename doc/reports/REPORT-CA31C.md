# Report: step CA31C (hunting for a witness, with a limit)

28 December 2026 · Claude for Timothy Barbour · Brief CA31C in `doc/TASK-AGDA-CA31.md` (PR 1259) · Builds on [CA30B](REPORT-CA30B.md) and [CA30Q](REPORT-CA30Q.md) · Trace [`doc/trace/CA31C.md`](../trace/CA31C.md) · Base `c0e7d49f` · Sources [`agda/clients/CA31C/`](../../agda/clients/CA31C), [`agda/test/refused/CA31C/`](../../agda/test/refused/CA31C), [`agda/ca31c/`](../../agda/ca31c)

## 1. Answer

**A search with a given number of probes can find the path that proves "cut", and in all cases compared two probes were enough if there was one.** For CA30Q's long dependent draw, whose path had to be named by the user, the client now takes 40 ms instead of 362.

**Where there is no such path, the probes are lost.** Two probes cost at most a few milliseconds in the cases measured. 128 probes cost up to 44 ms, on a question that takes 30 ms without them.

**Three replies are told apart:** a path with its proof, a proof that there is none, and "stopped", which says nothing. The outcome of the client is the ordinary search's in every case, for all numbers of probes.

I propose no adoption. If CA31Q joins this with CA31B, I suggest starting from two probes, and from no key decided at once.

## 2. What runs

The hunt goes through CA30B's tree, the guard alone. It has a line of open parts of the tree, at first the whole tree.

1. **One probe** takes the first part and follows one path in it. At each open key it goes where the guide says. By default that is the path that always goes on. The other side joins the end of the line.
2. **If all keys have been met,** the path is a witness of CA29S, and the hunt ends.
3. **If only a few keys are left,** no more than a given number, one ordinary search with fuel for all of them but one decides everything below at once. This is CA30B's decision on a small query.
4. **If the line is empty,** there is no witness. **If the probes are used up,** the hunt has stopped.

So all paths that leave the guide once are tried before those that leave it twice. I chose this over going back to the last choice first, because one wrong early choice would then hide the path behind all others below it.

The client asks the hunt only if the pruned search doesn't know the status. A path that is found says "cut". Otherwise the original search settles it, from the start. CA30C's test isn't used, since what is found comes with its proof.

## 3. The theorems

| Statement | Name |
| --- | --- |
| **What is found keeps to the decisions and is a witness; "none" is a proof that there is no witness** | The type `Reply (A-witness δ P)` of `Look.look` |
| With as many probes as the guard has ways, the hunt knows | `Look.look-enough`, from `Hunt.enough` |
| If the guide is a witness, the first probe finds one | `Look.look-guide` |
| If no more keys are open than are decided at once, one probe knows | `Look.look-few` |
| Whenever the hunt knows, it says what CA30B's decision says | `Look.look-as-CA30B` |
| What the client tells before settling is right | `Right.ask-hunted-right`, `ask-hunted-list` |
| **Once settled, the outcome is the ordinary search's:** answers, order, repetitions and status | `Right.settle-hunted-right` |
| Without a probe the client is the pruned search alone | `Right.no-probe` |

They hold for every offer, solver budget, fuel, number of probes, number of keys decided at once, guide and earlier decisions. None has a premise about the query.

**The number of probes is a formal bound,** because `hunt` recurs on it. How long one probe takes has no theorem. It follows one path, and then the search in step 3 can visit up to twice as many nodes for each key that is left.

## 4. Closed cases

- **A witness that the usual path misses** (`bundle 0 1 0`): one probe stops, and two find it. So does one that decides two keys at once.
- **Branches that exclude each other** (`crossed`): three probes stop, and four know that there is no witness. That says nothing about the status. With 2 units of fuel this search ends, and with 1 it is cut.
- **`both-after`:** the search is cut with fuel for two of its three keys, and still no path is a witness. The hunt says so after four probes. If one draw has no key, there is a witness, and the second probe finds it.
- **Two wrong readings** are refused, each with an accepted neighbour: "stopped" as "there is none", and "there is none" as "the search ends".

## 5. Comparison

**146,764 replies of the compiled program** agree with an account in Python, 69,796 of them for the hunt alone and 50,288 after decisions. The account has another form than the program: each step goes from the start of the numbers with a table of bits, and small rests are decided by trying all completions. Each path that is printed is checked by itself.

How many probes were needed, with the usual path as the guide:

| Question | Arguments | Found by the first probe; by a later one; there is none | Most probes to find it; to know that there is none |
| --- | --- | --- | --- |
| Change, weighed, kept-and-read, kept-only | 162 | 162; 0; 0 | 1; – |
| Bundle | 54 | 18; 18; 18 | 2; 12 |
| Crossed | 5 | 0; 0; 5 | –; 4 |
| Both-after | 31 | 9; 7; 15 | 2; 6 |
| One-after | 31 | 9; 7; 15 | 2; 6 |

These are small arguments. For larger ones it takes long to know that there is none: 366 probes for `bundle` with draws up to 2 and 60. **I have no query whose path needs three probes or more from the usual guide.**

## 6. Work and time

GHC's counts of calls: the choices that the hunt passes, then the ordinary search. The search with a solver is the same in all columns.

| Question | At once | 1 probe | 2 probes | 16 probes | 128 probes | 16 probes, 8 keys at once |
| --- | --- | --- | --- | --- | --- | --- |
| Computed, up to 120, cut | 0; 3,781 | 120; 0 | 120; 0 | 120; 0 | 120; 0 | 112; 1,639 |
| The same, with a guide that misses | 0; 3,781 | 3; 3,782 | 122; 1 | 122; 1 | 122; 1 | 114; 1,640 |
| Dependent, long, cut | 0; 29,906 | 453; 29,907 | **607; 1** | 607; 1 | 607; 1 | 292; 4,432 |
| Dependent, up to 2, no path, cut | 0; 9,068 | 186; 9,069 | 372; 9,070 | 740; 9,084 | 8,432; 9,196 | 360; 11,770 |
| Dependent, no answers, ends | 0; 38,861 | 90; 38,862 | 162; 38,863 | 1,170; 38,877 | 4,758; 38,989 | 1,170; 38,877 |
| Dependent, no answers, cut | 0; 7,439 | 90; 7,440 | 162; 7,441 | 1,170; 7,455 | 4,758; 7,567 | 1,170; 7,455 |
| Dependent, 62 answers, cut | 0; 35,559 | 90; 35,560 | 162; 35,561 | 1,170; 35,575 | 4,758; 35,687 | 1,170; 35,575 |
| Both-after, ends | 0; 163 | 41; 164 | 81; 165 | 81; 179 | 81; 245 | 81; 179 |
| Both-after, cut | 0; 119 | 41; 120 | 81; 121 | 81; 135 | 81; 201 | 81; 135 |

Median milliseconds of seven interleaved rounds after a warm-up, with 4.2 ms for the start. "A path tried" is CA30Q's indexed policy with the same guide:

| Question | At once | 1 probe | 2 probes | 16 probes | 128 probes | 16 probes, 8 keys | A path tried | CA29Q | Ordinary |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Computed, up to 120, cut | 211.8 | 191.5 | 192.1 | 193.5 | 191.7 | 237.6 | 190.4 | 171.8 | **28.9** |
| The same, with a guide that misses | 657.4 | 655.4 | 637.5 | 639.5 | 646.9 | 685.0 | 658.1 | 621.4 | **478.5** |
| Dependent, long, cut | 361.7 | 384.6 | **40.1** | 39.5 | 40.0 | 217.5 | 357.3 | 327.4 | 356.9 |
| Dependent, up to 2, no path, cut | 30.5 | 31.7 | 33.3 | 34.5 | 74.6 | 51.6 | 31.2 | **23.3** | 30.2 |
| Dependent, no answers, ends | 37.0 | 38.6 | 38.2 | 37.9 | 43.4 | 38.1 | 38.6 | **20.1** | 36.2 |
| Dependent, no answers, cut | 11.9 | 11.3 | 13.4 | 12.1 | 17.4 | 12.8 | 11.1 | **8.4** | 11.7 |
| Dependent, 62 answers, cut | 104.0 | 105.0 | 106.4 | 106.6 | 113.6 | 108.0 | 105.1 | 76.4 | **33.0** |
| Both-after, ends | 4.7 | 5.0 | 5.2 | 5.3 | 5.1 | 5.2 | 4.6 | 5.0 | 4.0 |
| Both-after, cut | 4.4 | 4.5 | 5.0 | 5.0 | 5.1 | 5.1 | 4.5 | 4.7 | 3.9 |

- **One probe can lose the most.** On the long dependent draw it costs 23 ms and then the whole search as well. The second probe saves both.
- **To decide 8 keys at once never helped.** When such a search is cut, `cut-path` builds the path by asking for the status of a side again at each key, so 8 keys cost 1,639 calls. Without a path, CA29Q's client is still ahead, because it settles from its own report. That is CA31B's subject.
- **For computed numbers a path saves only about 20 ms,** and the ordinary search is still much faster.
- In the second line the test program itself takes about 450 ms to read the names of the keys, in every column.
- Differences of a few milliseconds are within the spread.

[`measured.txt`](../../agda/ca31c/measured.txt) has the ranges and allocations, [`recorded.txt`](../../agda/ca31c/recorded.txt) the counts and [`raw.csv`](../../agda/ca31c/raw.csv) every sample. No request was stopped by a limit. I didn't measure live memory.

## 7. Limits

- **The guide matters.** The queries here miss it by one choice at most. A query that has to leave it several times needs many more probes.
- **"None" isn't used by the client.** It says nothing about the status. It only tells a user that more probes are useless.
- **A decided key is looked up in a list,** so a path with n open keys compares up to about n²/2 keys. CA30C's index would avoid that. I didn't try it.
- **What is counted and timed is these nine questions.** What is proved is about the model.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca31c/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca31c/run.py check'`: a few minutes, nearly all of it for compiling. `run.py measure 7 <raw.csv>` takes about as long, and `run.py table agda/ca31c/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`: passed.
- `CLEAP_AGDA_BASE=c0e7d49f9158c8249a417565d5e62a1fa2ca18a7 agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else of mine running.
