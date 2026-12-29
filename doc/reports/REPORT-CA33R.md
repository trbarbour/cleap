# Report: step CA33R (stop the client as soon as the number is certain)

29 December 2026 · Claude for Timothy Barbour · Brief: CA33R in `doc/TASK-AGDA-CA33.md` (PR 1378) · Builds on [CA33D](REPORT-CA33D.md), [CA33F](REPORT-CA33F.md) and [CA31R](REPORT-CA31R.md) · Trace [`doc/trace/CA33R.md`](../trace/CA33R.md) · Base `f27d4f0abd5d8c968a43e2004cfffa5753be1a74` · Sources [`agda/clients/CA33R/`](../../agda/clients/CA33R), [`agda/test/refused/CA33R/`](../../agda/test/refused/CA33R), [`agda/ca33r/`](../../agda/ca33r)

## 1. Answer

**The resumable client now ends on the cube with exactly 4,078, and not with 4,006 to 4,078.** It stops at the solve that makes the number certain. That is the same 2,899th solve with which CA33F's client ends, so the gain is the number, and no solve is saved.

| 14 + 13 + 13 planes | Limits | Solves | Cells looked up | ms |
| --- | --- | --- | --- | --- |
| CA33F's client | 4,006 to 4,078 | 2,899 | 1,382,817 | 769 |
| **With the certificate** | **4,078** | 2,899 | 1,358,071 | 733 |
| With CA33D's whole verdict each time | 4,078 | 2,899 | 4,115,313 | 1,131 |

**The certificate must not be read anew each time.** CA33D's verdict goes through its whole list. Here the list is gone through once, and the client keeps the place.

**With the right classes a client with enough solves always knows the number.** This is proved. If the classes are wrong, the certificate names two blocks of a class that share something. From then on it costs nothing and claims nothing.

**A family without a valid partition loses next to nothing.** For 40 lines in five directions it is 52 of 867,918 cells, and the same limits after the same solves.

## 2. How it works

1. The caller gives each block one of three classes, as in CA33D. The list of needs is: each pair of one class is empty, then the numbers of the pairs and triples of different classes.
2. **After each answer the client goes on in this list** until it meets a question without an exact answer. What was passed is never read again. Two sums are kept: what is added and what is taken off.
3. The certificate ends in one of two ways.

| Certificate | When | Then |
| --- | --- | --- |
| `counted u` | The list is through | Both limits are u, no question is worth a solve, and the client is done |
| `refused q` | The pair q of one class isn't empty | The client goes on as CA33F's does |

4. **When the client has no question of its own left** and the certificate still waits, the client asks for what the list lacks. CA33F's client drops triples that can't improve its limits, and the certificate may need one of these.

[`Stop.agda`](../../agda/clients/CA33R/Stop.agda) does this for any ledger, any questions and any certificate.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The number is between the limits,** for any classes, right or wrong | `union-around`, `union-known` |
| A number of the certificate is that of the union. It is refused only for wrong classes | `certificate-right` |
| **As soon as the certificate has a number the limits meet,** and the client takes no more solves | `stops-then`, `no-more-solves` |
| **With right classes and a solve left over, the number is known** | `right-classes-known`, `union-known-then` |
| For any classes: then the number is known, or two blocks are named | `known-or-refused` |
| **Parts with the same sum give the same client,** certificate included, with what is left | `any-parts` |
| More solves never widen the limits | `ever-narrower` |
| **Never behind CA33F's client** with the same solves | `not-behind` |

The last three hold for every client of CA31R with a certificate beside it (`Certified.never-behind`, and CA31R's own theorems).

**Not proved:** that no question is paid twice. CA33F's proof is for its own client. Here each question passes the same test before it is paid, and in section 5 no client took more solves than there are pairs and triples.

## 4. Controls

All hold by `refl`. No pair is known to be empty at the start. In brackets: solves given back.

| Blocks | The number | CA33F | With the certificate | Name |
| --- | --- | --- | --- | --- |
| **Four blocks of three bits,** 11 solves | 8 | 7 to 8 (3) | 8 (3) | `all-eight` |
| The same with 7 solves | 8 | | 6 to 10, one question to go | `last-solve` |
| The same with 3, 0, 4, 1 and 3 solves | 8 | | 8 (3) | `last-solve` |
| 3 + 2 + 1 planes, 35 solves | 58 | 58 (14) | 58 (14) | `six-planes` |
| **The same, one plane in a wrong class** | 58 | 58 (14) | 58 (14), refused | `one-wrong` |
| **CA31D's family with 8 tuples** | 8 | 7 to 8 (1) | 7 to 8 (1), refused | `no-classes` |
| One tuple in four blocks | 15 | | 14 to 16 (1), refused | `in-all-four` |
| **Five blocks: the certificate asks for more,** 20 solves | 9 | 8 to 9 (7) | 9 (6) | `asks-for-more` |

**Refused:** a number after one solve less (`OneLess`), for a wrong class (`WrongClasses`) and for CA31D's family (`NoClasses`). Each has a passing neighbour. Nineteen faults planted in `Certificate.agda` and `Stop.agda` were each refused by a proof.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca33r/run.py) lists the rows of 8,197 families of up to six blocks. For 6,575 of them three classes of blocks that are apart exist, found by trying all. Each family is also asked with random classes. Both choices of CA33F and two settings of the looks were run, after every number of solves and once in random parts.

In all runs the number was between the limits, the parts didn't matter, no client was behind CA33F's, and a refused certificate named two blocks that share something. The end was then that of CA33F's client, with the same solves.

With looks between the rounds and those that gain as the choice:

| | Right classes | Random classes |
| --- | --- | --- |
| Families | 6,575 | 8,197 |
| Solves, CA33F | 17,565 | 36,589 |
| Solves, with the certificate | 17,569 | 36,589 |
| Families with fewer solves | 0 | 0 |
| With more, by the certificate's questions | 4 | 0 |
| **Done without the number, CA33F** | 66 | 437 |
| **Done without the number, with the certificate** | **0** | 435 |
| Certificates that are refused | 0 | 4,412 |

**In most families the limits of CA33F's client meet by themselves.** The certificate helps in 1% of those with right classes.

## 6. Counted and measured

Those that gain are the choice, with a look after 39 solves for 40 blocks. "Cells" are looked up in the ledger, counted by GHC. "Passed" are the entries of the list that the certificate went through. Median of seven rounds in ms for the whole process.

| Blocks | Way | Limits | Certificate | Solves | Cells | Passed | ms |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **14 + 13 + 13 planes,** 780 allowed | CA33F | 4,006 to 4,390 | | 780 | 295,441 | | 118 |
| | With the certificate | 4,006 to 4,390 | 2,184 to go | 780 | 308,099 | 962 | 130 |
| | The whole verdict each time | 4,006 to 4,390 | | 780 | 1,157,042 | | 247 |
| 2,898 allowed, one less than needed | CA33F | 4,006 to 4,104 | | 2,898 | 1,254,741 | | 707 |
| | With the certificate | 4,006 to 4,104 | 182 to go | 2,898 | 1,353,339 | 2,964 | 730 |
| All allowed | CA33F | 4,006 to 4,078 | | 2,899 | 1,382,817 | | 769 |
| | **With the certificate** | 4,078 | 4,078 | 2,899 | 1,358,071 | 3,146 | 733 |
| **One plane in a wrong class** | CA33F | 4,006 to 4,078 | | 2,899 | 1,382,817 | | 767 |
| | With the certificate | 4,006 to 4,078 | Refused | 2,899 | 1,382,828 | 1 | 769 |
| **40 lines in five directions** | CA33F | 32 to 64 | | 2,717 | 867,866 | | 407 |
| | With the certificate | 32 to 64 | Refused | 2,717 | 867,918 | 8 | 403 |
| 20 rows and 20 columns | CA33F | 2,160 | | 400 | 123,309 | | 56 |
| | With the certificate | 2,160 | 2,160 | 400 | 110,883 | 780 | 51 |
| 40 blocks in a path | CA33F | 656 | | 39 | 14,891 | | 30 |
| | With the certificate | 656 | 656 | 39 | 8,298 | 780 | 29 |

- **Losing:** a client that stops before the certificate is through pays 4% to 8% more cells on the planes. With 780 solves it takes 10% longer.
- **Winning:** when the certificate is through, the last look at the old limits is saved.
- With all solves the ranges of the times overlap, 731 to 851 ms and 694 to 789. So no gain in time is claimed. Those of the whole verdict lie well above, 1,078 to 1,210.
- The client holds up to 0.82 MB, and CA33F's 0.50. The list of needs is kept.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.58 ms. Live data were measured in a further run with frequent collections. Limits of 60 s and 2 GB weren't reached. Every number was checked against one worked out by hand. Ranges are in [`times.txt`](../../agda/ca33r/times.txt), counts in [`recorded.txt`](../../agda/ca33r/recorded.txt), samples in [`raw.csv`](../../agda/ca33r/raw.csv).

## 7. Limits

- **The caller finds the classes,** and there are three at most, as in CA33D.
- **It saves no solves.** Who wants the exact number only is faster with CA33D's list at once, without limits on the way. On the planes that looked up 97,799 cells.
- The certificate waits at the first open question of its list. So "to go" counts questions that aren't passed, and some of them can have an answer already.
- A wrong class is noticed only when the list gets to a pair that is solved. Until then the client may ask questions as if the classes were right, but only when it has none of its own left.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca33r/run.py record'`, and `measure 7 agda/ca33r/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca33r/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca33r/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base f27d4f0a…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use this client where the classes are known and limits on the way are wanted.** It is never behind CA33F's.
2. **Use CA33D's list at once where only the exact number counts.**
3. **Use `Certified` for other certificates,** such as CA33E's interval for four blocks. It asks for a step that brings the certificate up to date, and for what it lacks.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
