# Report: step CA35H (a certificate carried along says what a fresh check says)

30 December 2026 · Claude for Timothy Barbour · Brief: CA35H in `doc/TASK-AGDA-CA35.md` (PR 1507) · Builds on [CA34S](REPORT-CA34S.md) and [CA34H](REPORT-CA34H.md) · Trace [`doc/trace/CA35H.md`](../trace/CA35H.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35H/`](../../agda/clients/CA35H), [`agda/test/refused/CA35H/`](../../agda/test/refused/CA35H), [`agda/ca35h/`](../../agda/ca35h)

## 1. Answer

**The number is always the same.** CA34S's client carries a certificate along from solve to solve. CA34H's verdict is made afresh from the ledger. At every state that the client can reach, one of them has a number just when the other has it, and it is the same number. This is proved for any blocks, any limits on the solves and any way to split them.

**The names can differ, and that is proved with smallest cases.** Full equality fails, because the two walk through the members in opposite orders:

| Certificate says | Verdict says first | What is the same |
| --- | --- | --- |
| A number | A number | **Everything** |
| Waits for a triple | Waits for a triple | **Everything**, the triple too |
| Refused, with four members | Four members | The certificate's four are among those that the verdict lists |
| Waits for a pair | Waits for a pair | The certificate's pair is in the verdict's list |
| Waits for a pair | Four members | Only that neither has a number |

No other combination is possible. So **once the certificate no longer waits for a pair** the two are in the same case, and only the four members named first can differ.

**The last row matters to a client.** The verdict takes members for neighbours as long as nobody knows that they are apart. So it can name four members early, and a later solve can take that back. The certificate names four only when they really share something in pairs.

## 2. How it works

| Module | Content |
| --- | --- |
| `Observed` | `Agree`, the table above as a relation; the number alone; the first word of each |
| `Right` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

- **A checkpoint** is a ledger and a certificate that one can reach. Either the certificate was made for a sound ledger, or it was brought up to date after one more solve (`Reached`). The solves may come in any order, not only in the one in which the client asks.
- **CA34S's own invariant isn't enough.** It says that the sums are right, but not which triples were read. So it doesn't show that the verdict misses nothing.
- **What is added** (`Stands`): once all pairs are known, no four members remain that share something in pairs, and the triples read so far are the first ones in the verdict's own list. No later solve changes who is a neighbour, so this lasts.

## 3. What is proved

For each member's rows, any sound start and all checkpoints:

| Statement | Name |
| --- | --- |
| **The certificate and the fresh verdict are related as in the table** | `agree` |
| **The number is the same, and so is having none** | `same-count` |
| When it waits for a triple or has a number, both say the same in full | `same-words` |
| So a certificate made again from the same ledger has the same number as one that was carried along | `same-if-made-again` |
| **With two members they are always equal in full** | `Two-members.all-the-same` |

For CA34S's client, with any choice, period, order of questions and list of parts:

| Statement | Name |
| --- | --- |
| All its states are checkpoints | `reached-after` |
| So all of this holds after any parts | `agree-after`, `same-count-after` |
| The number for CA27F's blocks | `blocks-same-count` |

CA34S had tested the fourth line and left it open. Still open is whether a certificate that is made again always has the same names too.

## 4. Controls

**Smallest differences:**

| Case | Certificate | Verdict | Name |
| --- | --- | --- | --- |
| Three members, no solve | Asks for the two oldest | Asks for the two newest | `other-question` |
| Four equal members, no solve | Asks for a pair | Names all four | `too-early` |
| Five members of which any two share a row, all ten pairs known | The four oldest | The four newest | `other-four` |

- **Three members are the fewest,** by `Two-members`.
- **Four and five are the fewest for the other two,** because one needs four members to name four, and a fifth to name others.

**Agreement:**

| Case | What happens | Name |
| --- | --- | --- |
| CA34H's wheel | After 15 solves both wait for the same triple. After 20 both say 62 | `on-the-wheel` |
| The same in five parts, one of them empty | Both say 62 | `in-parts` |
| A zero with the last pair | Before it the verdict names four members, and the certificate waits. The last pair shows that two of them are apart. Then both wait for the same triple, and in the end both say 8 | `late-zero` |
| Four blocks, any two of which share something | Refused by both, with the same four, once the last pair is known | `all-four` |

| Wrong account | Refused file |
| --- | --- |
| Both ask the same first question for three members | `OtherFirstQuestion` |
| Both name the same four of five | `OtherFourMembers` |
| The certificate is refused as soon as the verdict names four | `CrowdedIsNoRefusalYet` |

Each has a right neighbour next to it. Five stronger or wrong versions of `Observed` were tried, such as the same four in place of one of the four. The proofs refuse each.

## 5. Compared

[`agda/ca35h/run.py`](../../agda/ca35h/run.py) keeps a ledger of its own in Python. It replays the solves that the program made, checks each answer by listing rows, and computes both the walk and the verdict.

**3,434 families of up to 7 blocks in 13,736 requests agree after every solve.** That is 83,969 looks, with two periods for the limits, and with and without a test of all pairs in front.

| Certificate, verdict | Looks | The same in full | Other names |
| --- | ---: | ---: | ---: |
| Number, number | 7,185 | 7,185 | 0 |
| Pair, pair | 22,709 | 8,241 | 14,468 |
| Pair, four members | 42,117 | 0 | 42,117 |
| Triple, triple | 2,691 | 2,691 | 0 |
| Four members, four members | 9,267 | 4,613 | 4,654 |

No other combination came up. In 1,365 requests the last pair of all is empty. In 4,066 a solve finds an empty pair, and in 2,868 one was known before the first solve.

## 6. Counted and measured

3,200 solves in so many parts, with a look behind each. Median of seven rounds in ms for the whole process. "Cells" are looked up in the ledger, counted by GHC.

| Blocks | Looks | Cells, carried along | Cells, afresh | ms, carried along | ms, afresh | The same first word |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| **A wheel of 39 blocks and a hub** | 1 | 50,499 | 55,105 | 49 | 49 | 1 of 2 |
|  | 10 | 50,499 | 75,832 | 49 | 51 | 10 of 11 |
|  | 100 | 50,499 | 283,102 | 47 | 107 | 98 of 101 |
| **14 + 13 + 13 planes** | 1 | 1,401,881 | 1,548,274 | 966 | 1,040 | 1 of 2 |
|  | 10 | 1,401,881 | 2,070,412 | 1,020 | 1,170 | 9 of 11 |
|  | 100 | 1,401,881 | 7,569,826 | 1,032 | 2,964 | 84 of 101 |
| **The planes beside a wheel of 5 blocks and a hub** | 1 | 1,428,650 | 1,575,852 | 1,307 | 1,334 | 1 of 2 |
|  | 10 | 1,428,650 | 2,101,608 | 1,326 | 1,530 | 9 of 11 |
|  | 100 | 1,428,650 | 7,606,112 | 1,304 | 3,647 | 84 of 101 |
| **The planes and a newer block that crosses them** | 1 | 1,533,084 | 1,533,216 | 832 | 826 | 1 of 2 |
|  | 10 | 1,533,084 | 1,533,810 | 818 | 839 | 9 of 11 |
|  | 100 | 1,533,084 | 1,539,750 | 844 | 862 | 83 of 101 |
| **The planes and an older block that crosses them** | 1 | 1,528,057 | 1,528,219 | 971 | 1,002 | 0 of 2 |
|  | 10 | 1,528,057 | 1,528,948 | 982 | 996 | 0 of 11 |
|  | 100 | 1,528,057 | 1,536,238 | 995 | 1,152 | 0 of 101 |

- **Afresh** means that at each look the verdict's first word is made from the ledger. The client carries its certificate along here too, so the difference is the price of the fresh checks.

- **Carrying it along costs nothing for each look.** The cells don't grow with the number of looks. For the planes a hundred fresh checks read six million more cells and take three times as long. With one or ten looks most ranges overlap.
- **It costs little once four members are named,** because the verdict names them before it looks for what is missing.
- **The first words differ often.** With the older block that crosses all planes they are never the same, although both name four members in the end.
- **Live data** are at most 1.11 MB carried along and 1.23 MB afresh.

**How it was measured.** Seven rounds after a warm-up, interleaved, a new process each time. Four processors, with nothing else running that I started. Every output was compared. The limits weren't reached. Live data come from one more run with frequent full collections. All rows and ranges are in [`times.txt`](../../agda/ca35h/times.txt), counts in [`recorded.txt`](../../agda/ca35h/recorded.txt), samples in [`raw.csv`](../../agda/ca35h/raw.csv).

## 7. Limits

- **This is about the ledger, not about the search.** That the ledger's answers are right is CA30R's and CA34S's theorem, which is used here as it is.
- **Full equality of a certificate that was carried along with one made again is not proved,** only that of the number.
- **Agreement says nothing about how far the two are from the number.** The verdict lists everything that is missing. The certificate names only the next question.
- The compared families have at most 7 blocks. The large ones in section 6 are five.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca35h/run.py record'`, and `measure 7 agda/ca35h/raw.csv` | As in sections 5 and 6. By hand, not in CI. The two programs were built once and used for both |
| `mypy --strict agda/ca35h/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca35h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 7e6261fa…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, the driver, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use the certificate that is carried along** wherever only the number counts. It is as good as a fresh check.
2. **Don't read the verdict's four members as a refusal** before all pairs are known.
3. **Don't compare the names of the two in a test,** except when both wait for a triple.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
