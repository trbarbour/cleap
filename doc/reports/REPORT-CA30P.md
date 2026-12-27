# Report: step CA30P (the first side made once in two selections)

27 December 2026 · Claude for Timothy Barbour · Brief: CA30P in `doc/TASK-AGDA-CA30.md` · Trace [`doc/trace/CA30P.md`](../trace/CA30P.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30P/`](../../agda/clients/CA30P), [`agda/test/refused/CA30P/`](../../agda/test/refused/CA30P), [`agda/ca30p/`](../../agda/ca30p)

## 1. Answer

**Yes: both selections can make the first side once, and each copy is equal to its original** (`row-same`, `mark-same`). How much this saves depends on which side the row is on.

**Making it once pays when the row is on the first side, and only then.** For such a key it is one side made instead of two. For a row on the other side it is two either way: the first side to count it, and the other one to go on with.

**Stopping early is a different gain, and mostly a larger one.** 256 keys, 256 crossed paths, none fails, medians in ms:

| CA28H's selection | First row | Middle row | Past the end |
| --- | --- | --- | --- |
| As it is | 603 | 623 | 621 |
| Made once | 292 | 306 | 613 |
| Made once, and the adding stops, but the list is still read | 227 | 308 | 591 |
| Made once, and the adding and the reading stop | **6.4** | **18.7** | 591 |
| Made twice, and both stop | 7.4 | 18.9 | 552 |
| Made once, numbers capped at k + 1 | 301 | 291 | 574 |

So once the reading stops, it hardly matters whether the side is made once or twice, because only its beginning is made. **CA25F gains much less from the sharing alone, 3,120 ms instead of 3,565,** because it scans the whole request for every path's number of rows, and that is most of its time.

The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. What was built

A copy of CA25F's `pick`, which finds an open key by looking it up, and one of CA28H's `picked`, which has marks. Each copy has three switches:

1. **Sharing.** The first side is made twice, as in the original, or once. "Once" is one more function: it gets the first side as an argument and uses it both to count and to go on.
2. **Adding.** `whole` adds up all rows of the first side. `stopped` is CA29H's way: it adds path by path and ends when the number is passed. `walked` stops adding at the same place, but reads the list to its end.
3. **Numbers.** Exact, or capped at k + 1 as in CA29H.

**Why `walked` is needed.** Compiled Agda makes a list only as far as it is read. A sum that stops early also leaves the rest of the list unmade. `walked` reads as much of the list as the whole sum does. So `whole` against `walked` is the arithmetic, and `walked` against `stopped` is the reading.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **Each copy is its original,** with every switch, for any list of paths, any earlier bits and any number | `row-same`, `mark-same` |
| From the search, with exact or capped numbers, for every plan, request, fuel and earlier decisions: CA25F's `selected`, and CA28H's `chosen` | `by-lookup-is`, `by-marks-is` |
| With coverage: the k-th success, or nothing past the end | `by-lookup-exact`, `by-marks-exact` |
| The three ways of adding agree on the side and on the number that is left | `judge-is` |
| **The boundary.** A number equal to the size of the first side is row 0 of the other side, and the number before it is on the first side | `at-boundary`, `last-on-side` |
| In general: size + r is row r of the other side, for the verdict and for the selection | `after-side`, `other-side` |

## 4. Controls

All 24 selections, with results written by hand: every number of a request with six rows, whose first side has three (`all-ranks`), and the verdict at each number around that boundary (`boundary`); a key decided before, a key requested twice, a drawn key that isn't requested (`others`); 64 keys with a boundary at 2^62 (`wide-ends`).

**Two wrong ways to divide,** each with a passing neighbour and a file that Agda must refuse:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| **Sharing too much:** the second side is what isn't on the first. A path that didn't draw the key belongs to both, so its rows are lost | `parted-fails`, `Parted` | Every path draws the key |
| **The boundary on the wrong side:** row k is looked for on a first side with k rows | `tied-fails`, `Tied` | The number is below every boundary |

**Tested by hand, not in CI.** Seven faults were put into copies of `Shared`, and Agda refused the proofs each time: a size too large by one, a walk that goes on adding, the number not reduced on the other side, the whole list given as the first side, the first side chosen but not used, a cap of k, and a bit forgotten on the other side.

## 5. Compiled

[`agda/ca30p/run.py`](../../agda/ca30p/run.py) compares the program with an account in Python that makes every assignment and follows it on its own. **21,683 numbers of 4,525 queries agree** for the two originals and all 24 selections. 2,089 queries have rows on both sides of the first open key. Without coverage, 21,048 numbers agree with CA25F's own. The two wrong ways are noticed at 8,512 and 10,595 numbers.

**What one request does,** with 256 keys and 256 crossed paths, none of which fails, by GHC's own counting. No path draws the first requested key, so the middle row is exactly at its boundary. "Halved" are paths looked at to make a side, and "judged" are paths of a first side that are counted or only read. The counts of both copies are the same here.

| Way | First row: halved | judged | Last before the middle: halved | judged | Middle: halved | judged | Past the end: halved | judged |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Original, and twice, whole | 127,995 | 63,999 | 127,996 | 63,999 | 127,995 | 63,999 | 127,996 | 63,999 |
| Once, whole | 63,998 | 63,999 | 127,740 | 63,999 | 64,254 | 63,999 | 127,996 | 63,999 |
| Once, walked | 63,998 | 63,999 | 127,740 | 63,999 | 64,254 | 63,999 | 127,996 | 63,999 |
| Twice, stopped | 512 | 256 | 127,996 | 63,998 | 767 | 512 | 127,996 | 63,999 |
| Once, stopped | 256 | 256 | 127,740 | 63,998 | 512 | 512 | 127,996 | 63,999 |

- **The two rows next to each other at the boundary cost very different amounts.** The last row before the middle is on the first side at the first key and on the other side at all later ones, so there each first side is made, counted and left. The middle row is on the first side at all later keys.
- **The width of the numbers.** The largest number of rows of a path has 249 bits, and the first side's sum has 256. For the first row, the cap brings them to 1 and 9. For the other rows, k itself is that large, and the cap changes nothing.
- **If a quarter of the paths fails, stopping saves less** (192 paths, first row: 47,879 halved instead of 48,062). An empty first side can only be recognised by making it to its end.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time. Medians in ms for the whole process, exact numbers.

| Paths | Row | CA25F as it is | Once, whole | Once, walked | Once, stopped | CA28H as it is | Once, whole | Once, walked | Once, stopped |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 12 | first | 256 | 259 | 69.9 | 69.5 | 15.3 | 11.1 | 11.1 | 10.7 |
| | middle | 256 | 258 | 261 | 259 | 15.2 | 10.2 | 10.7 | 10.3 |
| | past the end | 255 | 256 | 256 | 254 | 15.0 | 14.9 | 15.3 | 15.8 |
| 192 | first | 2,741 | 2,368 | 241 | 263 | 460 | 248 | 193 | 175 |
| | middle | 2,582 | 2,390 | 2,426 | 2,350 | 428 | 238 | 200 | 216 |
| | past the end | 2,600 | 2,572 | 2,639 | 2,639 | 429 | 448 | 377 | 375 |
| 256, none fails | first | 3,565 | 3,120 | 286 | 43.4 | 603 | 292 | 227 | 6.4 |
| | middle | 3,564 | 3,225 | 3,011 | 2,697 | 623 | 306 | 308 | 18.7 |
| | past the end | 3,520 | 3,589 | 3,265 | 3,272 | 621 | 613 | 591 | 591 |

- **For CA25F's first row, stopping the adding saves more than the additions.** A path that isn't counted never needs its number of rows, and CA25F scans the request to find that number. So `walked` against `whole` is 286 ms against 3,120, and almost all of it is this scan. CA28H has these numbers from its index, and there the same step is 227 against 292.
- **The cap has no effect that is larger than the noise.** With identical sharing and reading, the capped medians are between 7% below and 7% above the exact ones.
- **Differences below about 10% mean nothing here.** The originals and their copies with "twice, whole, exact" do the same steps, with the same counts, and their medians still differ by up to 8%.

Starting and stopping alone take 0.58 ms. No run was stopped or skipped. All 18 selections that were timed, with ranges, allocation and live memory, are in [`times.txt`](../../agda/ca30p/times.txt), the counts in [`recorded.txt`](../../agda/ca30p/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca30p/raw.csv). A few short commands that asked GitHub for a state ran during the rounds.

## 6. Limits

- **The sharing is a fact about compiled code.** Agda proves the results equal, and the counts show that the side is made once.
- **Stopping and capping together weren't timed,** only compared for their results. CA29H timed that.
- **A side is still made twice in one respect:** the other side goes through all the paths again. Making both in one pass is possible, but not by taking what is left over (`parted-fails`).

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca30p/run.py record'`, then `measure 7 agda/ca30p/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca30p/run.py` | Passed |
| `agda/caf2/run.sh roots $(cat agda/ca30p/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 087b1f369ed54d39dcb70968ec6951830119a4de` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **For one selection, use CA29H's.** It has the index, the marks, the side made once and the early stop.
2. **If CA28H or CA25F is changed for another reason, make the side once.** It is one function more, and the proof is short. Alone it isn't worth a change to CA25F.
3. **Leave the cap out.** It has now shown no gain in two studies.

No decision of Tim's is needed for this step to land.
