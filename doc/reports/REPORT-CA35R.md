# Report: step CA35R (four blocks that share nothing, though each three of them do)

30 December 2026 · Claude for Timothy Barbour · Brief CA35R in [`doc/TASK-AGDA-CA35.md`](https://github.com/trbarbour/cleap/pull/1507) (PR 1507) · Builds on [CA35D](REPORT-CA35D.md) and [CA35E](REPORT-CA35E.md) · Trace [`doc/trace/CA35R.md`](../trace/CA35R.md) · Base `846e85ef` · Sources [`agda/clients/CA35R/`](../../agda/clients/CA35R), [`agda/test/refused/CA35R/`](../../agda/test/refused/CA35R), [`agda/ca35r/`](../../agda/ca35r)

## 1. Answer

**With CA35E's certificates the exact number is reached wherever the formula of pairs and triples is allowed.** CA35D stops at four blocks of which each three share a tuple. Now a cycle of contradicting conditions can show that all four share nothing, and the test goes on. For x = 0, x = y, y = z, z = 1 it says 8. CA35D has no number there, and the client's limits stay at 7 to 8.

**Four blocks with a tuple in common still block it, whatever the certificate says.** This is proved. With z = 0 all pairs and triples have the same numbers, but 000 is in all four blocks. The formula would say 8, and there are 7.

**Such families are rare.** Of all 292,825 families of four blocks on three bits, 23,129 stop CA35D. Only 24 of these share nothing.

**For one use, solve the fourfold intersection instead.** It is simpler, and making a certificate costs three to four times as much. A certificate pays if it is checked about four or five times or more. Neither is a large part of the work: for my large families the direct solves add 12 to 21%, and checking adds 1 to 2%.

## 2. How it works

1. The certificate of a family is a list. Each entry has four blocks and the places of the conditions of a cycle in their joint block.
2. [`verdict`](../../agda/clients/CA35R/Quadruples.agda) is CA35D's test. Each group of four that it names is looked up in the list, and left out if CA35E's checker accepts the entry for these blocks.
3. `prepare` makes the list for a ledger. It stops at the first four blocks that share a tuple, and gives the tuple. Then no certificate can help.

An entry is only a hint. A wrong, missing or old one leaves the four in place.

## 3. What is proved

| Statement in [`Right`](../../agda/clients/CA35R/Right.agda) | Name |
| --- | --- |
| **If the verdict on a sound ledger is a number, the union has that number,** with any certificate | `verdict-right` |
| Then no tuple is in four different blocks | `number-shows` |
| **If some four different blocks share a tuple, no certificate and no sound ledger give a number** | `still-blocked` |
| Where CA35D has a number, this one is the same, with any certificate and for any ledger | `suffices` |
| What `make` gives is right: with its list no four are left, or its tuple is in all four blocks | `make-right` |
| **If a certificate was made and the questions have answers, there is a number** | `prepared` |
| Limits that were safe are safe after the verdict | `closed-inside` |

So once the questions have answers, this test decides exactly if some tuple is in four blocks. The first theorem holds for any way to leave out groups of four that share nothing, also for the direct solve (`Leaving.with-right`).

## 4. Controls

All hold by `refl`.

- **The brief's four in a row:** the certificate has 9 places, the number is 8, and limits of 7 to 9 close to 8.
- **The neighbour with z = 0:** `prepare` gives 000, and the certificate from before isn't accepted.
- **Certificates that don't fit:** the four in another order, no places, one condition less, and a bad entry before the good one. The four stay in place each time. An entry for other blocks does no harm.
- **A triple that isn't solved** is still lacking, with the certificate too. The number needs its answer.
- **The same block four times** gets no certificate.
- **Two refused files,** each with an accepted neighbour: the number 8 for the neighbour with z = 0, and the number with pairs only.

## 5. Compared with tables

[`run.py`](../../agda/ca35r/run.py) lists the rows of each block. Half of the blocks got further names that they hide.

| Families | Asked | CA35D stops, and four do share a tuple | CA35D stops, and none do: a certificate gives the number |
| --- | ---: | ---: | ---: |
| **Four blocks on three bits,** all where CA35D stops, and some others | 28,470 | 23,105 | **24** |
| Five to seven blocks, chosen around such a family of four | 1,500 | 329 | **1,171** |

- **Every verdict was as predicted,** also for the direct solve and for the tuple that is given.
- **Each certificate was given back** as it was, with one entry spoilt, and with one left out. The Python account walks along them with its own names and agrees.
- **They were short:** 15 places at most, and all were the shortest ones.

## 6. Compiled

The large families consist of groups of four in a row. Fixed bits keep the groups apart, so each group needs its own entry of 9 places. All questions about pairs and triples are answered in each column. Medians in milliseconds of seven rounds in mixed order after a warm-up, for a whole process.

| Blocks | Conditions | Entries | CA35D's verdict, no number | Each four solved | Certificate given | Certificate made and used |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 128, no hidden names | 896 | 32 | 189 | 201 | **190** | 228 |
| 128 with 60 hidden names | 8,576 | 32 | 595 | 667 | **608** | 881 |
| 32 with 240 hidden names | 7,904 | 8 | 1,223 | 1,482 | **1,250** | 2,077 |

- **Size:** 14 numbers for each group of four, 448 in all for 32 groups. It doesn't grow with the conditions.
- **Checking includes reading the certificate.** Its extra time is within the ranges. The extra allocation is 10 MB of 1,910 in the second row, where the direct solves add 393.
- **Four blocks that share a tuple are found early or late.** If they come first in the test's order, `prepare` ends after 274 ms, since it never needs the other sums. If they come last, it takes 879.
- **Memory:** the most live data is the same for all, 18 to 33 MB, but for making certificates. That needs 87 MB in the second row and 222 in the third.

## 7. Limits

- **The number still needs all pairs and triples of blocks that aren't apart.** They are most of the cost. The client's limits should go first, as CA35D says.
- **A certificate belongs to its blocks.** If the order of the conditions changes, it must be made again.
- **Entries are used in the order of the test.** One that comes too early is passed over. For the list of `prepare` this is right (`make-right`).
- The large families are made for this test. I know of no real query with such groups.

[`recorded.txt`](../../agda/ca35r/recorded.txt) has the comparisons, [`measured.txt`](../../agda/ca35r/measured.txt) all ranges, allocation and live data, and [`raw.csv`](../../agda/ca35r/raw.csv) every sample. No recorded run was stopped by the limits of 120 s and 4 GB. Live data was measured apart, with `-A1m -G1`. With `-A64k` one run took longer than 120 s.

## 8. Recommendation

1. **Keep the certificate as a study.** The direct solve gives the same numbers, and it is cheaper for one use.
2. **In a client, solve a fourfold intersection when CA35D names four.** `Leaving` has the theorem for it.
3. **Change nothing shared.**

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca35r/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca35r/run.py check'`: about two and a half minutes, most of it for compiling. `run.py measure 7 <raw.csv>` takes about as long, and `run.py table agda/ca35r/raw.csv` prints the recorded times. I measured with the functions of `run.py` on a build of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 846e85ef02c25b8d459e6995ec02a05f7ff2c82a`: passed.
- `CLEAP_AGDA_BASE=846e85ef02c25b8d459e6995ec02a05f7ff2c82a agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon, nothing else of mine running.
