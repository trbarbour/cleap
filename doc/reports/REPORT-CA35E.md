# Report: step CA35E (a short reason why blocks have no tuple in common)

30 December 2026 · Claude for Timothy Barbour · Brief CA35E in [`doc/TASK-AGDA-CA35.md`](https://github.com/trbarbour/cleap/pull/1507) (PR 1507) · Builds on [CA13H](REPORT-CA13H.md), [CA24K](REPORT-CA24K.md) and [CA27F](REPORT-CA27F.md) · Trace [`doc/trace/CA35E.md`](../trace/CA35E.md) · Base `7e6261fa` · Sources [`agda/clients/CA35E/`](../../agda/clients/CA35E), [`agda/test/refused/CA35E/`](../../agda/test/refused/CA35E), [`agda/ca35e/`](../../agda/ca35e)

## 1. Answer

**A list of conditions is enough to show that a joint block is empty,** and a small checker accepts it. For x = 0, x = y, y = z and z = 1 in four blocks the list has the four conditions and five equations between positions. With z = 0 the search gives the tuple 000 instead. The two families have the same numbers for all singles, pairs and triples.

**Every empty block has such a certificate, and the search finds one.** This is proved. So the whole search never just fails: it ends with a certificate or with a tuple that all blocks show.

**A search with a limit can fail, and then nothing is claimed.** After three of the four conditions it has found no cycle, and yet the block is empty.

**Checking is cheap and finding isn't.** For four blocks with 813 conditions, reading apart, the check takes less than the noise of 1 ms, the usual count 22 ms and the search 56 ms. So a certificate pays if it is checked about three times or more. For one answer the count is better.

## 2. How it works

A condition of a block says that a name has a given bit, that two names are equal, or that they differ. With one point for the constant 0, each is an edge between two points, marked "same" or "different". A closed walk with an odd number of "different" can't be satisfied.

- **The certificate** is the list of the places of its conditions in the joint block. `tie`, `left` and `right` name a place by its block.
- **The checker** starts at one of the two ends of the first condition and walks. It reads nothing else.
- **The search** is CA13H's store, which already replaces each name by an older one. It now remembers the walk that this comes from. A condition taken there and straight back is dropped.

| Statement in [`Right`](../../agda/clients/CA35E/Right.agda) | Name |
| --- | --- |
| **An accepted certificate: no row satisfies the conditions** | `check-sound` |
| So the block shows no tuple, and CA27F's number of tuples is 0 | `refuted`, `refuted-count` |
| **For CA27F's joint block: no tuple is in both blocks.** Hidden names are kept apart by its renaming | `nothing-shared`, `none-in-both` |
| Every closed walk with an odd number of "different" is accepted | `check-complete` |
| The search has the same store as CA13H, or none if CA13H has none | `same-store` |
| **The search is right in both cases** | `empty-right`, `shows-right`, `shared-tuple` |
| **If the number is 0, the search gives a certificate** | `always-found` |
| With a limit, a certificate is still right | `try-right` |

A joint block is a block again, so all of this holds for three blocks and more.

## 3. Controls

- **The brief's family** in one block and in four, with the certificate written by hand, and its neighbour with z = 0. The 14 numbers of the smaller groups are the same.
- **Hidden names:** h = 1 in one block and h = 0 in the other is no contradiction. If each block ties its h to the visible name, it is one, and the walk goes through both.
- **Six certificates that the checker refuses:** empty, not closed, not a walk, a place that doesn't exist, an even number of "different", and the brief's cycle for the neighbour.
- **All 1,884 lists of one to three conditions** on two names, against a table of rows.
- **Two refused files,** each with an accepted neighbour: a cycle through two hidden names that only look the same, and a tuple claimed after a search that stopped early.
- **12,000 random families of one to four blocks,** compiled, against tables in Python. 6,402 have no common tuple, and all of these got a certificate. The Python account walks along it with its own names and agrees. It also agrees on 25,608 certificates, 13,930 of which are to be refused.

## 4. How long certificates are

- **No certificate repeated a condition,** and none had more than one condition more than there are names. This was seen in all 6,402 cases and isn't proved.
- **They aren't always the shortest.** 899 of the 6,402 weren't. With one wrong condition among 1,601 the search gave 31 conditions, where 7 are enough.

## 5. Compiled

Medians in milliseconds of seven rounds in mixed order after a warm-up, for a whole process. A process that does nothing takes 4.0. Reading and joining the blocks is part of each column.

| 800 names in all | Conditions | Certificate | Read only | Number of tuples | Search | Check |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Four blocks, the brief's conditions among others** | 813 | 9 | 11.8 | 33.6 | 67.4 | **11.8** |
| The same with z = 0 | 813 | A tuple | 11.5 | 34.9 | 68.2 | |
| One block, one wrong condition among many | 1,601 | 31 | 66.7 | 121 | 207 | **67.5** |
| A chain through all names, in order | 801 | 801 | 34.1 | 59.5 | 207 | 56.1 |
| The same, mixed | 801 | 801 | 34.8 | 51.6 | 158 | 49.1 |
| The same, backwards | 801 | 801 | 34.4 | 52.5 | 62.3 | 45.5 |

- **The check's cost grows with the certificate, not with the block.** But each condition is looked up from the start of the list. For a certificate as long as the block the check costs nearly as much as the number.
- **The search pays for the walks that it keeps:** 2.5 times the number in the first and third row, and up to 7 times for a chain.
- **Memory:** for the four blocks the most live data is 2.3 MB for the check, 2.6 MB for the number and 16 MB for the search. For the chain in order the search needs 62 MB.

## 6. For CA35R

A certificate for four blocks refers to the places in `joint (joint (joint a b) c) d`. An accepted one gives `refuted-count`, the 0 for that intersection. Since every empty intersection has one, no quadruple that is empty has to stay open. For an intersection that isn't empty there is none, by `check-sound`.

## 7. Limits

- Conditions are CA13H's: a bit, equal, different. Conditions between three names have no such cycles.
- The places depend on the order of the conditions and on how the blocks are joined. A certificate for one order isn't one for another.
- I made no attempt at shortest certificates. They need a search from each point.

[`recorded.txt`](../../agda/ca35e/recorded.txt) has the comparisons, [`measured.txt`](../../agda/ca35e/measured.txt) all ranges, allocation and live data, and [`raw.csv`](../../agda/ca35e/raw.csv) every sample. No run was stopped by the limits of 120 s and 4 GB. Live data was measured apart, with `-A64k -G1`.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca35e/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca35e/run.py check'`: about two minutes, most of it for compiling. `run.py measure 7 <raw.csv>` takes about as long, and `run.py table agda/ca35e/raw.csv` prints the recorded times. I measured with the functions of `run.py` on a build of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 7e6261fac493e606c37f0c6597398a549b8a5fa4`: passed.
- `CLEAP_AGDA_BASE=7e6261fac493e606c37f0c6597398a549b8a5fa4 agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else of mine running.
