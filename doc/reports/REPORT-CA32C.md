# Report: step CA32C (an index of decided keys in the hunt)

28 December 2026 · Claude for Timothy Barbour · Brief CA32C in [`doc/TASK-AGDA-CA32.md`](../TASK-AGDA-CA32.md) (PR 1315) · Follows [CA31C](REPORT-CA31C.md) and [CA31Q](REPORT-CA31Q.md) · Trace [`doc/trace/CA32C.md`](../trace/CA32C.md) · Base `be9e3a71` · Sources [`agda/clients/CA32C/`](../../agda/clients/CA32C), [`agda/test/refused/CA32C/`](../../agda/test/refused/CA32C), [`agda/ca32c/`](../../agda/ca32c)

## 1. Answer

**The index makes a long probe much cheaper, and the hunt says the same.** The hunt alone, in median milliseconds with 3.3 ms for the start:

| Hunt | Choices passed | List | Index | Calls to look up: list | Index, with making it |
| --- | --- | --- | --- | --- | --- |
| CA31Q's long probe that finds nothing | 453 | 26.2 | **6.8** | 3,421,357 | 91,813 |
| Twice as long | 903 | 145.8 | **13.4** | 27,182,707 | 363,613 |
| No path, 128 probes | 8,432 | 40.1 | **8.1** | 6,131,706 | 423,149 |
| Very short, 9 probes | 23 | 3.2 | 3.2 | 194 | 198 |

**So CA31Q's guess was right:** most of what its lost probe cost was looking up decided keys in a list, about 19 of 23 ms.

**Proved: for every tree, guide, number of probes and earlier decisions** the outcome is the old hunt's, with as many probes left, and a path is the one that the old probe finds first.

**Proved in the model: the index reads at most three times the longest key, in bits, for each choice that is passed.** For the list the limit also grows with the number of decisions.

**For very short hunts the index reads slightly more.** I saw no difference in time there.

I suggest that CA32Q use this hunt. No adoption is proposed.

## 2. What runs

`Indexed.hunt` is CA31C's hunt without the small search that decides several keys at once. That search is off, as the brief asks. Each open part of the tree has CA19G's index of its decisions instead of the list. A new decision makes a new index that shares all but one path with the old one, so the two sides of a choice can decide a key differently.

`Look.look` runs this in the guard and starts with the index of the earlier decisions. Its reply has the proof with it: that the path is a witness, or that there is none. The proofs mention CA31C's hunt. The compiled program doesn't enter it (section 5).

## 3. The theorems

| Statement | Name |
| --- | --- |
| One probe comes to the same end, and leaves the same parts in the same order, each with an index that agrees with its list for every key | `Same.probe-same` |
| **The hunt has the same outcome and the same probes left,** and its path is one of the line | `Same.hunt-same` |
| The path is the one that CA31C's probe finds first, key by key | `Same.first-found`, `Look.same-first` |
| In the guard: the same outcome as CA31C's hunt, for every number of probes and all earlier decisions | `Look.same-outcome` |
| So CA31C's theorems hold: enough probes always know, a guide that is a witness is found at once, and what is known agrees with CA30B's decision | `Look.look-enough`, `look-guide`, `look-as-CA30B` |
| Both probes pass the same number of choices | `Cost.same-passes` |
| **The index reads at most three times the longest key for each choice,** for a probe and for a whole hunt | `Cost.spent-low`, `hunt-spent` |
| One lookup in the list reads at most the key's length for each decision | `Cost.list-low` |

The counts are of the model's functions. Of the three readings, one is the lookup and two make the new indexes, one for each side.

I state the path as the one that the old **probe** finds, and not as the first part of CA31C's reply. CA31C carries a path outwards through functions that are private there. The compiled comparison checks the printed paths of both replies.

## 4. Closed cases

- **A key that comes twice** is decided the second time: three choices for two open keys, and nothing more joins the line.
- **Two sides that decide a key differently:** in `apart` the first probe takes b to the right, below a to the right. The only path is below a to the left, with b to the left. The fourth probe finds it.
- **Decisions from before:** with a decided to the left the second probe finds that path. If a key was decided twice, the newest decision counts.
- **The three outcomes** on CA31C's own examples, beside the old hunt's: stopped, a path and none, each at the budget where it changes.
- **A wrong hunt with one index for all parts,** as if it was changed in place, says for `apart` that there is no path. The proof excludes that, and a refused file shows it.
- **Bits read on a line of n choices with n-bit keys that share a long beginning:** list 84 and index 156 for 8 choices, 680 and 632 for 16, 5,456 and 2,544 for 32. The second refused file says that the index always reads less.

## 5. Comparison and work

**145,168 replies of the compiled program** agree with an account in Python, and the paths in them do too. 128,000 are after decisions, and in half of these the decisions are in the index or in the list from the start. A path is found 104,268 times, there is none 16,442 times, and 24,458 hunts stop.

GHC's counts of calls. Both programs make the same list of keys, which looks up keys too, so these are differences between the two programs:

| Hunt | Says | Choices | List: `sameID` | Index: `find` | `insert` | If every index was made completely |
| --- | --- | --- | --- | --- | --- | --- |
| Long, 1 probe loses | stopped | 453 | 3,421,357 | 68,710 | 23,103 | 46,206 |
| Long, 2 probes find a path | path | 607 | 4,546,926 | 91,228 | 46,210 | 92,414 |
| Twice as long, 1 probe loses | stopped | 903 | 27,182,707 | 272,410 | 91,203 | 182,406 |
| Half as long, 1 probe loses | stopped | 228 | 433,807 | 17,485 | 5,928 | 11,856 |
| Computed, up to 120, 1 probe | path | 120 | 575,960 | 14,400 | 14,640 | 29,280 |
| No path, 2 probes | stopped | 372 | 448,135 | 22,617 | 7,701 | 15,396 |
| No path, 128 probes | stopped | 8,432 | 6,131,706 | 392,373 | 30,776 | 46,124 |
| Short, no path, 2 probes | stopped | 162 | 21,059 | 2,979 | 1,183 | 2,360 |
| Short, no path, 128 probes | stopped | 4,758 | 366,645 | 66,049 | 18,646 | 32,520 |
| Both-after, 2 probes | stopped | 81 | 42,803 | 3,206 | 3,127 | 6,810 |
| Very short, 9 probes | path | 23 | 194 | 124 | 74 | 142 |

- **The numbers for the list and for `find` are exactly the account's.** The account works them out from the common beginnings of the keys.
- **The index of the other side is made only if a later probe comes to it,** so about half of the calls of `insert` don't happen after one probe. The proved limit counts all of them.
- The old hunt's step isn't entered in the new program, nor the new one's in the old.
- In the small comparison most hunts are shorter than that. Of 23,639 that pass a choice, `find` has fewer calls than the list in 3,357, as many in 1,557, and more in 18,725.

## 6. Time

Median milliseconds of seven interleaved rounds after a warm-up, then allocated megabytes. The hunt alone, without a search. The list of keys and the index are made in the time. The start is 3.3 ms:

| Hunt | List | Index |
| --- | --- | --- |
| Long, 1 probe loses | 26.2; 8.6 | **6.8**; 4.3 |
| Long, 2 probes find a path | 40.6; 8.8 | **12.0**; 6.1 |
| Twice as long, 1 probe loses | 145.8; 35.3 | **13.4**; 15.9 |
| Half as long, 1 probe loses | 6.2; 2.5 | **4.1**; 1.3 |
| Computed, up to 120, 1 probe | 368.4; 82.2 | 363.7; 81.9 |
| No path, 2 probes | 6.3; 1.9 | **3.9**; 1.3 |
| No path, 128 probes | 40.1; 9.1 | **8.1**; 7.0 |
| Short, no path, 2 probes | 3.9; 0.9 | 3.8; 0.7 |
| Short, no path, 128 probes | 10.3; 5.9 | **5.6**; 4.2 |
| Both-after, 2 probes | 3.8; 0.9 | 3.3; 0.7 |
| Very short, 9 probes | 3.2; 0.2 | 3.2; 0.2 |

- **The index allocates less too,** also where it isn't faster.
- Where a path is found, the program also prints it, and looks up each key of the query for that. In the computed case nearly all the time is for the names of these keys.
- Differences under a millisecond are within the spread.

[`measured.txt`](../../agda/ca32c/measured.txt) has the ranges, [`recorded.txt`](../../agda/ca32c/recorded.txt) the counts and [`raw.csv`](../../agda/ca32c/raw.csv) every sample. No request was stopped by a limit.

## 7. Limits

- **Only the hunt is measured here.** What the joined client gains is for CA32Q.
- **I didn't measure live memory.** Each open part keeps its index, and these share their paths. How much stays alive after many probes I can't say.
- **The number of open keys is still counted with the list** when a hunt starts with earlier decisions. That happens once.
- The small search that decides several keys at once isn't in this hunt. It never helped in CA31C.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca32c/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca32c/run.py check'`: a few minutes, nearly all of it for compiling. `run.py measure 7 <raw.csv>` takes about as long, and `run.py table agda/ca32c/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base be9e3a710e05983cd126d2d6187236abf04083e6`: passed.
- `CLEAP_AGDA_BASE=be9e3a710e05983cd126d2d6187236abf04083e6 agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.30 GHz, nothing else of mine running.
