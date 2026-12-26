# Report: step CA24B (a stored number checked without keeping answers, on both stores)

26 December 2026 · Claude for Timothy Barbour · Brief CA24B in `doc/TASK-AGDA-CA24.md` (PR 866) · Trace [`doc/trace/CA24B.md`](../trace/CA24B.md) · Base `01be3ec847ba15075c2f918e327ed5881e20bc81` · Sources [`agda/clients/CA24B/`](../../agda/clients/CA24B), [`agda/ca24b/`](../../agda/ca24b), [`agda/test/refused/CA24B/`](../../agda/test/refused/CA24B)

## 1. Answer

**Yes, on both stores.** A stored number can be checked in bounded calls that keep none of the old answers, with the list and with compressed paths. After every call the check is exactly CA22M's client, which makes CA11J's counted requests: the same session, the same number missing, the same refusal. This is proved for every tree, first limit, number and list of allowances.

**The memory between calls is the same as with counted requests whose answers are dropped.** The new check is better *during* a call. With 65,535 different answers in one call it peaks at 0.04 MB, and counted requests at 6.3 MB. With 1,000 calls there is no difference.

**A wide frontier costs what it costs.** With rounds from limit 0 the waiting choices take 14 MB with the list and 30 MB with compressed paths, whatever the check does.

## 2. How it works

With the list it is CA23B's check as it stands. With compressed paths, `Checking.walkᶜ` makes CA17D's transitions, drops each answer when it comes to it, and gives nothing if the search is over too early. So it needs no look at the status before its last transition, as CA23B's stretch does.

The store is in the type of a check (`Verified h first t T`). A pause can't go on with the other store.

## 3. What is proved

In `CA24B.Exact`:

| Statement | Name |
| --- | --- |
| For *any* session of either store, a stretch of n transitions is the counted request for n answers within n, without its answers. It gives nothing just when the request made fewer | `stretch-is` |
| After every call the check is CA22M's client: session, missing number and refusal | `same` |
| What is said after each call follows from the number and the length of the search alone, so it is the same on both stores | `says`, `says-overrun` |
| After the calls, all later pages and numbers are those of the search that never stopped | `goes-on` |
| On either store it is CA23B's check of the list, at corresponding sessions | `as-the-list` |
| It makes as many transitions as CA23B's: at most the allowances, at most T, and at most the whole search | `same-work`, `all-calls` |

A check doesn't restart here. A move to the other store in the middle of one is CA22M's `move-to`, which begins again.

## 4. Controls

By computing, each on both stores (`Controls`): zero; one transition short; the last transition in one call, in two and alone; one past it; a number of 31 digits; what is said call by call.

**Accepting one past the end is detected.** `Wrong.clamped` takes 10 for a place of a search with 9 transitions. `says-overrun` is refuted for it (`clamped-wrong`), `ClampedRefuses` is a refused file, and 38 of 770 compiled requests tell it.

**Keeping the tree is detected, but only by memory.** `Wrong.Holding` is the right check beside a function that begins again. All its verdicts are right. The function holds the tree, and with it all that was looked at. At the last of ten pauses it has 2.9 MB in use where the right check has 0.02 MB (`run.py check`, part 4, with a threshold of 1 MB). No type says this.

Two more refused files: a check that changes its store, and a pause with answers.

## 5. Compiled

`run.py check`, against CA23B's model in Python:

- **Verdicts.** 6,181 runs, by four clients on two stores, printed what the model expects.
- **Work, counted by GHC.** For two trees, three numbers and three allowances each client made just the transitions of one go, all by its own store's machine.
- No proof is compiled into the client.

`run.py measure`, seven interleaved rounds after a warm-up, one process a run, nothing else running. Median milliseconds with the least and the most. The peaks come from runs of their own.

| Load, 65,535 answers | Store | Calls | Check | ms | Allocated MB | Peak MB |
| --- | --- | --- | --- | --- | --- | --- |
| Different, depth first | list | 1 | CA24B | 113 (108 to 136) | 41.5 | 0.04 |
| | | | counted, dropped | 137 (132 to 182) | 76.7 | 6.25 |
| | compressed | 1 | CA24B | 52 (48 to 63) | 161.1 | 0.04 |
| | | | counted, dropped | 96 (69 to 106) | 194.6 | 6.29 |
| | | 1000 | CA24B | 54 (46 to 69) | 161.6 | 0.04 |
| | | | counted, dropped | 54 (53 to 79) | 195.3 | 0.04 |
| | | | keeps the tree | 76 (72 to 106) | 161.6 | 12.56 |
| Different, cheapest first | list | 1000 | CA24B | 186 (163 to 216) | 44.2 | 14.08 |
| | compressed | 1000 | CA24B | 237 (227 to 312) | 163.7 | 30.62 |
| | | | counted, dropped | 247 (241 to 295) | 197.4 | 29.98 |
| Equal, depth first | compressed | 1 | CA24B | 28 (23 to 30) | 55.1 | 0.04 |
| | | | counted, dropped | 40 (30 to 43) | 77.2 | 1.57 |

All 54 rows and the raw times are in [`recorded/`](../../agda/ca24b/recorded). **Splitting a check into 1,000 calls costs nothing that can be measured.** The times overlap in many rows, allocation and live data hardly vary.

## 6. Limits

- Three loads, with paths of 16 choices. CA17D has the comparison of the stores for longer ones.
- To refuse a number that is too large takes the whole search, so a caller needs a limit on all calls too.
- The check says that a number is in range, and not that somebody's history had it (CA22B).

## 7. Recommendation

1. **With small allowances, keep counted requests.** The client of the stored format makes them, and gains nothing from this check as long as its caller allows little at a time.
2. **Where one call may be large, this check is better,** and it can take the place of CA22M's for `allow`. `same` says that nothing else would change: no text, page or status. That would be a change to the client of the stored format, and isn't made here.
3. Test every such check with a number just past the end and an allowance that reaches it, and look at the memory at a late pause.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca24b/run.py check'`, and `measure DIRECTORY`
- `agda/caf2/run.sh roots $(cat agda/ca24b/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 01be3ec847ba15075c2f918e327ed5881e20bc81`
- `CLEAP_AGDA_BASE=01be3ec847ba15075c2f918e327ed5881e20bc81 agda/scripts/check.sh` (its parts ran in CI only)

Trusted are Agda with its machine arithmetic, and for the measurements its compiler, GHC and the driver's four postulates.
