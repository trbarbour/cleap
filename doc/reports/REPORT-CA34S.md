# Report: step CA34S (the exact number without classes, inside the resumable client)

29 December 2026 · Claude for Timothy Barbour · Brief: CA34S in `doc/TASK-AGDA-CA34.md` (PR 1439) · Builds on [CA33R](REPORT-CA33R.md), [CA34H](REPORT-CA34H.md) and [CA34K](REPORT-CA34K.md) · Trace [`doc/trace/CA34S.md`](../trace/CA34S.md) · Base `81f6c2a6d571fc130c07a547b13e870471102925` · Sources [`agda/clients/CA34S/`](../../agda/clients/CA34S), [`agda/test/refused/CA34S/`](../../agda/test/refused/CA34S), [`agda/ca34s/`](../../agda/ca34s)

## 1. Answer

**The resumable client now ends with the exact number without being given classes,** if of any four blocks two share nothing. CA33R's client needs a caller who sorts the blocks into three classes. This one finds the evidence while its solves come in.

| Blocks | CA33F's client | CA33R, classes given | This certificate |
| --- | --- | --- | --- |
| 14 + 13 + 13 planes | 4,006 to 4,078 | 4,078 | **4,078** |
| **The same planes beside a wheel** | 7,846 to 7,918 | No classes exist | **7,918** |
| An odd wheel alone, 39 blocks and a hub | 16,777,872 | No classes exist | 16,777,872 |
| 40 lines in five directions | 32 to 64 | Refused | 32 to 64, refused |

**All ways take the same solves in each row.** The gain is the number, not time.

**For an odd wheel alone the certificate isn't needed.** The limits of CA33F's client meet by themselves after 115 solves, when the certificate still lacks 38 triples. It counts when a part of the family has a wheel and another part leaves the limits apart.

**No solve is paid twice,** also with this certificate. That is proved with CA34K's law.

## 2. How it works

The test must not start again after each solve, and its list of questions can't be fixed in advance: a pair that turns out to be empty takes away all triples with it. So there are two walks.

1. **All pairs, the oldest blocks first.** When the pairs of a block with all earlier ones are known, the certificate looks for three earlier neighbours of it that are neighbours of each other. If it finds them, it is refused.
2. **The triples of three neighbours.** They are listed once, when all pairs are known.

Between two solves it stays where it is and keeps two sums, as CA33R's does.

| Certificate | When | Then |
| --- | --- | --- |
| `pairing`, `adding` | It waits for a pair, or a triple | If the client has no question of its own left, it asks for what is lacking |
| `counted u` | Both walks are over | Both limits are u, and the client is done |
| `refused f` | Any two of these four blocks share something | The client goes on as CA33F's does |

CA33R's client is used as it is ([`Stop.agda`](../../agda/clients/CA33R/Stop.agda)). It takes any certificate.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The number is between the limits** | `union-around`, `union-known` |
| A number of the certificate is that of the union | `number-right-after` |
| **It is refused only for four blocks of which any two really share something** | `refusal-right` |
| **With a number the limits meet,** and no more solves are taken | `stops-then`, `no-more-solves` |
| With a solve left over the number is known, or four such blocks are named | `known-or-refused` |
| **If there are no such four, the number is known** | `no-four-known`, `union-known-then` |
| That is so whenever CA33R's classes are right | `right-classes-enough` |
| **Parts with the same sum give the same client,** certificate included, with what is left | `any-parts` |
| More solves never widen the limits, and it is never behind CA33F's client | `ever-narrower`, `not-behind` |
| **No two questions that are paid have the same blocks,** in any parts and from any client on | `no-repeat`, `no-repeat-from`, `blocks-pay-once` |

These hold for members that each show finitely many things, not only for blocks. The names with `union` and `blocks` are the same for blocks.

**Tested, not proved:** that the certificate is always the same as one that is made again after each solve (section 5).

## 4. Controls

All hold by `refl`. No pair is known to be empty at the start. In brackets: solves given back.

| Blocks | Solves | Result | Name |
| --- | --- | --- | --- |
| **A wheel of five blocks and a hub** | 35 | 62 (15): 15 pairs and 5 of the 20 triples are paid | `six-in-a-wheel` |
| The same | 14, 15, 19 | Waits for pairs, then for 5 triples, then for 4 | `on-the-way` |
| The same with 3, 0, 11, 5 and 10 | 29 | 62 (9), as with 29 at once | `in-parts` |
| CA33D's six planes; CA33R's four blocks | 35; 11 | 58 (14); 8 (3), as with classes | `without-classes` |
| CA33R's five blocks | 20 | 9 (6). CA33F's client ends with 8 to 9 | `asks-for-more` |
| **Four blocks that share something** | 6, 11 | They are named after the 6 pairs. The formula would say 16, and 15 is right | `all-four` |
| **CA31D's families** with 7 and 8 tuples | 11 | 7 to 8 (1) and the four are named, for both | `two-alike` |
| The first four with a fifth nobody asked about | | The four are named | `before-the-fifth` |

**Refused:** 62 for the wheel after 19 solves (`OneLess`), 15 for the four blocks (`FourTogether`), and 20 paid triples for the wheel (`EmptyTriple`). Each has a passing neighbour. Nineteen faults planted in `Certificate.agda` were each refused by a proof.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca34s/run.py) lists the rows of 8,197 families of CA33R's and of 1,501 made from graphs. Both choices of CA33F and two settings of the looks were run, after every number of solves and once in random parts.

- **The number was always between the limits,** the parts didn't matter, and no client was behind CA33F's.
- **Each refusal named the four blocks that the account predicts,** and none was made where there are no such four.
- With a solve left over the number was known whenever there are no such four.
- **The certificate was always the same as one made again after each solve.**
- For the 7,313 families where three classes fit, it never paid a solve more or less than CA33R's client, 83,395 over the four settings.

With looks between the rounds and those that gain as the choice:

| | CA33R's families | From graphs | No three classes fit, no such four |
| --- | --- | --- | --- |
| Families | 8,197 | 1,501 | 9 |
| Solves, CA33F | 36,589 | 9,276 | 124 |
| Solves, with the certificate | 36,593 | 9,276 | 124 |
| **Done without the number, CA33F** | 437 | 157 | 5 |
| **Done without the number, with the certificate** | 370 | 102 | **0** |
| Certificates that are refused | 1,279 | 106 | 0 |

The nine are among the first two columns too. In most families the limits meet by themselves.

## 6. Counted and measured

Those that gain are the choice, with a look after as many solves as there are further blocks. "Cells" are looked up in the ledger, counted by GHC. Median of seven rounds in ms for the whole process.

| Blocks | Way | Limits | Certificate | Solves | Cells | ms |
| --- | --- | --- | --- | --- | --- | --- |
| **14 + 13 + 13 planes** | CA33F | 4,006 to 4,078 | | 2,899 | 1,382,817 | 800 |
| | Classes given | 4,078 | 4,078 | 2,899 | 1,358,071 | 773 |
| | **No classes** | 4,078 | 4,078 | 2,899 | 1,401,881 | 779 |
| | CA34H's whole verdict each time | 4,078 | | 2,899 | 5,782,979 | 1,551 |
| | No classes, made again after each solve | 4,078 | 4,078 | 2,899 | 143,690,664 | |
| One solve less | No classes | 4,006 to 4,104 | 182 triples to go | 2,898 | 1,367,977 | 805 |
| **The planes beside a wheel of 6** | CA33F | 7,846 to 7,918 | | 2,914 | 1,392,815 | 1,038 |
| | Classes given | 7,846 to 7,918 | Refused | 2,914 | 1,392,830 | 1,052 |
| | **No classes** | 7,918 | 7,918 | 2,914 | 1,428,650 | 1,016 |
| **A wheel of 39 and a hub** | CA33F | 16,777,872 | | 115 | 45,113 | 40.0 |
| | No classes | 16,777,872 | 38 triples to go | 115 | 50,499 | 40.4 |
| **The planes and a newer block across all** | CA33F | 4,024 to 4,126 | | 3,101 | 1,508,329 | 704 |
| | No classes | 4,024 to 4,126 | Refused | 3,101 | 1,533,084 | 776 |
| **The same with the block as the oldest** | CA33F | 4,024 to 4,126 | | 3,101 | 1,524,289 | 812 |
| | No classes | 4,024 to 4,126 | Refused | 3,101 | 1,528,057 | 919 |
| 40 lines in five directions | CA33F | 32 to 64 | | 2,717 | 867,866 | 429 |
| | No classes | 32 to 64 | Refused | 2,717 | 873,215 | 432 |

- **Going on from the last place matters.** Made again after each solve the certificate reads a hundred times as many cells for the planes. That way was counted, not timed.
- **Losing: a refused certificate costs up to 2% more cells** in the large cases, 24,755 for the newer block. The solves and limits stay as they were.
- **It reads 3% more cells than CA33R's certificate** for the planes. That is the price of finding the evidence, and of one last look at all pairs when the first walk ends.
- **No gain in time over CA33F's client is claimed.** The ranges overlap in each row. The whole verdict takes twice as long for the planes, by the medians.
- The client holds up to 1.15 MB for the planes with the wheel, where CA33F's holds 0.61. The walk is kept as a list.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.70 ms. Live data were measured in a further run with GHC's option `-G1` and frequent collections. Limits of 60 s and 2 GB weren't reached. Every number was checked against one worked out by hand. All rows and ranges are in [`times.txt`](../../agda/ca34s/times.txt), counts in [`recorded.txt`](../../agda/ca34s/recorded.txt), samples in [`raw.csv`](../../agda/ca34s/raw.csv).

## 7. Limits

- **Four blocks of which any two share something stop it,** though perhaps no tuple is in all four. In the first group of section 5, 370 families end without the number.
- **It needs all pairs before it adds the first triple.** A client that is cut off early has CA33F's limits and nothing more.
- **The surveys are repeated once at the end of the first walk,** so that CA34H's theorem can be used as it is.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca34s/run.py record'`, and `measure 7 agda/ca34s/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca34s/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca34s/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 81f6c2a6…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use this certificate in place of CA33R's** in the resumable client. It gives the same where classes exist, and nobody has to find them.
2. **Keep CA33R's** for a caller who knows the classes and counts each read of the ledger.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
