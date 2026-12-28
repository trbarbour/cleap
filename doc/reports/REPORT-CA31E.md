# Report: step CA31E (CA30R's solves, given in parts)

28 December 2026 · Claude for Timothy Barbour · Brief: CA31E in `doc/TASK-AGDA-CA31.md` (PR 1259) · Builds on [CA30R](REPORT-CA30R.md) · Trace [`doc/trace/CA31E.md`](../trace/CA31E.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31E/`](../../agda/clients/CA31E), [`agda/test/refused/CA31E/`](../../agda/test/refused/CA31E), [`agda/ca31e/`](../../agda/ca31e)

## 1. Answer

**A client can now give its solves in parts, and it doesn't matter how they are divided.** What the client keeps is the same as if all were given at once, and so is the number that is left. This is proved for all parts, also parts of 0.

**The best limits never get wider.** CA30R from the start again with one solve more can give a smaller lower limit. The union of the images {0}, {1} and {0} has 2 numbers:

| Solves | CA30R from the start again | Client, looks between the rounds | Client, looks after each solve |
| --- | --- | --- | --- |
| 0 | 1 to 3 | 1 to 3 | 1 to 3 |
| 1 | **2** to 3 | 1 to 3 | 2 to 3 |
| 2 | **1** to 2 | 1 to 2 | **2 to 2, done** |
| 3 | 2 to 2 | 2 to 2 | |

**A look inside the rounds can save most of the solves.** 40 blocks with two different images need 78 solves instead of 780, if the limits are computed after every 39. A look after each solve saves one more, and takes eight times as long.

## 2. How it works

**A client is either done, or it waits with a question that costs a solve.** The type says so: a waiting client carries the evidence that its question isn't free, and that its limits don't meet. Free questions are passed over at once, also if nothing was given yet. So nothing is left to do between two parts, and a part's end leaves no mark.

**What a waiting client keeps:** the ledger, the best limits, the questions still to come, the rounds still to come, and how many solves there are before the next look.

**A look (checkpoint)** computes both limits, and keeps the narrower ones. If they meet, the client is done. There is one between the rounds, as in CA30R, and if wanted also after every k solves. Their places depend on the questions only.

**The single blocks are numbered when the client is opened.** They aren't paid from the parts, and aren't numbered again.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **Any parts give the same client and the same rest as their sum** | `parts-don't-matter`, `two-parts`, `same-total` |
| **More solves only narrow the best limits** | `nested` |
| **The number is always between the best limits,** and between those for the moment | `union-around`, `around`, `around-now` |
| If the best limits meet, they are the number, and the client takes no more solves | `union-known`, `done-if-known` |
| If anything is left, the client is done | `done-if-left` |
| What is paid and what is left are what was given | `paid-and-left` |
| The ledger has the paid answers, and no others | `ledger-is` |
| **No question is paid twice,** also not with its members in another order | `paid-once` |
| **With looks between the rounds, the ledger is CA30R's for each number of solves.** If CA30R has solves left, the limits and the rest are the same too | `same-as-run` |

All but the third and fourth line hold for any members with any numbers. Those two hold for members that each show finitely many things, and for CA27F's blocks.

**`paid-once` needs a small addition to CA30R's test.** That test alone would ask for a solved triple again if its pairs are larger (`again-asked`). `unasked` also looks whether the triple is stored. CA30R's plan doesn't name a triple twice, as far as I can see from its text, but this isn't proved. So `same-as-run` is stated with CA30R's test and `paid-once` with `unasked`. Both gave the same client in all comparisons.

## 4. Controls

| Case | What it shows | Name |
| --- | --- | --- |
| The table in section 1 | Fresh runs fall, the client doesn't | `fresh-falls`, `never-falls` |
| An empty block between two others | Its pair comes first and is free. With 0 given, the client already waits with the next pair | `free-at-zero` |
| The same, with 0 and then 1 given | The single numbers don't count as solves | `singles-apart` |
| All 2,197 triples of CA28P's blocks, 4 parts of one | The limits never get wider, with both kinds of looks | `all-small` |

**Wrong on purpose:**

| Wrong | What happens | Name |
| --- | --- | --- |
| A look wherever a part ends | Two parts of one give 2 to 2, one part of two gives 1 to 2 | `ends-fail`, refused `EndsMatter` |
| Only the limits for the moment are shown | They fall like the fresh runs | `moment-falls` |
| A client waits with a free question | Agda refuses it, next to one with a question that isn't free | Refused `FreeWaits` |

**So a client that is asked in the middle of a round shows its last look.** `now` gives the limits for the moment as well. They are safe, but not kept.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca31e/run.py) lists the rows of each block, for CA30R's 5,197 families of up to six blocks, with looks between the rounds, after each solve and after each three.

- **Everything a client keeps is the same for six divisions of the same number,** with random parts and parts of 0. That is 15,591 clients.
- Each number in their ledgers agrees with the sets, and the ledger shows as many answers as were paid.
- The number is between the limits after every solve, and they never got wider.
- With looks between the rounds, each run agrees with CA30R from the start again, as `same-as-run` says.

| Families, one solve after the other | Number |
| --- | --- |
| CA30R from the start again gets wider at some point | 64 |
| The limits for the moment get wider at some point | 64 |
| Fewer solves in the end with a look after each one | 101 |
| More solves in the end with a look after each one | 0 |

All families together take 8,169 solves with looks between the rounds, 8,103 with one after each three, and 7,967 with one after each solve.

## 6. Counted and measured

40 blocks, 20 parts of 39 solves. "Again" is CA30R from the start after each part. Counts are GHC's, times are the median of seven rounds in ms for the whole process.

| Blocks | Way | Single numbers | Solves | Limits computed | ms |
| --- | --- | --- | --- | --- | --- |
| In a path | Again | 840 | 8,190 | 60 | 1,697 |
| | Looks between the rounds | 40 | 780 | 3 | 162 |
| | Also after every 39 | 40 | 780 | 22 | 169 |
| | Also after every 10 | 40 | 780 | 80 | 266 |
| | Also after each | 40 | 780 | 782 | 1,066 |
| Two different images | Again | 840 | 8,190 | 60 | 317 |
| | Looks between the rounds | 40 | 780 | 3 | 30.0 |
| | Also after every 39 | 40 | 78 | 4 | 12.6 |
| | Also after every 10 | 40 | 79 | 9 | 17.0 |
| | Also after each | 40 | 77 | 79 | 99 |
| The last holds the others | Again | 840 | 780 | 41 | 220 |
| | Looks between the rounds | 40 | 39 | 2 | 19.9 |
| | Also after each | 40 | 39 | 40 | 64.8 |

**The parts themselves cost nothing that shows.** All solves at once take 164 ms for the path, and CA30R once takes 151. The ranges overlap.

**A look takes about as long as six solves in the path of 40.** One after as many solves as there are further blocks costs little where it doesn't help, and saves nearly all it can where it does.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.61 ms, live data are at most 1.64 MB. Limits of 60 s and 2 GB weren't reached. Every output was compared, and checked against a number worked out by hand. Ranges and the families of 10 and 20 are in [`times.txt`](../../agda/ca31e/times.txt), counts in [`recorded.txt`](../../agda/ca31e/recorded.txt), samples in [`raw.csv`](../../agda/ca31e/raw.csv).

## 7. Limits

- **The client lives in one process.** It is plain data, but this step has no file format for it.
- **The last solve of a part also pays for the work up to the next question:** free questions, a look, and the next round's list. That is no solve, but it takes time.
- **Not proved:** that CA30R's plan never names a triple twice, and that looks inside the rounds never cost more solves.
- **The order of questions is still CA30R's.**

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31e/run.py check'`, and `measure 7 agda/ca31e/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca31e/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca31e/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use this client instead of a new CA30R run whenever more solves may follow.**
2. **Look after as many solves as there are further blocks** (`period` is that number less one).
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
