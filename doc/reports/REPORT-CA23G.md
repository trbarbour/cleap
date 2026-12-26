# Report: step CA23G (one solution of a block after the other)

26 December 2026 · Claude for Timothy Barbour · Brief [CA23G](../TASK-AGDA-CA23.md#ca23g) · Builds on [CA19B](REPORT-CA19B.md), [CA15A](REPORT-CA15A.md), [CA13H](REPORT-CA13H.md) · Trace [`doc/trace/CA23G.md`](../trace/CA23G.md) · Base `ebae4568` · Sources [`agda/clients/CA23G/`](../../agda/clients/CA23G), [`agda/test/refused/CA23G/`](../../agda/test/refused/CA23G), [`agda/ca23g/`](../../agda/ca23g)

## 1. Answer

**The compiled solver of CA19B already makes only the rows that are asked for.** For one answer out of 1,024 it makes one valuation. The review says that such a request still obtains all 1,024. That is so in the account of its definitions, which make a list, and not in the compiled program, where GHC makes the list on demand.

**A reader that doesn't depend on this is short, and is proved.** It holds one valuation, and finds the next one as one adds one to a binary number. It gives the same answers as the solver and the search, in the same order and with repetitions, for every plan, fuel and earlier decisions. A later request goes on where the last one ended.

**It gains something where a query has many blocks.** CA19B's solver prices every block before it gives the first answer. The reader prices a block when it gets there.

With 60 blocks that have one solution each, the first answer takes 3 ms instead of 11. In one block there is no gain that I could measure, and no loss.

It is a study in the verified core. The landed solver is unchanged, and nothing is adopted.

## 2. What is proved

| Statement | Name |
| --- | --- |
| From the first valuation on, the cursor gives CA13H's list, and then ends | `Cursor.gives-listed` |
| **The first `q` answers of the reader are the first `q` of the search**, for every plan, fuel and decisions | `Right.read-search` |
| The same against CA19B's solver | `read-store` |
| **After `q` answers a request for `r` more gives the next `r`** | `read-on` |
| The status, from the prices alone | `ends-right` |
| The solver's steps for a block are at most the number of conditions times the width plus one | `Cost.solver-few` |

**A late solution costs no wrong tries.** CA13H's store defines each unknown by older ones, or leaves it open. So each choice of the open ones is a solution, and the first is there at once. If only the last of 2^60 rows is a solution, it is the first valuation that is made.

**A negative result costs the solver's steps and nothing else.** No valuation is made (`refuted`). The bound counts the conditions that are told, those for repeated and decided keys included. With one key at all n places these can be n(n - 1)/2.

**The price comes first.** A block that isn't paid gives a cut, also if its conditions can't hold. `solver-first` asks the solver first and calls such a block `exhausted`. Agda refuses `SolverFirst`.

## 3. Counts

GHC's counters (`-fhpc`), with a process for each request. Blocks are ten bits wide. A valuation costs ten steps, one for each unknown.

| Query | Asked | Search, nodes | CA19B: blocks priced; steps for valuations | Reader: blocks priced; steps for valuations | Every row made |
| --- | ---: | ---: | ---: | ---: | ---: |
| No condition | 1 | 2,047 | 1; **10** | 1; **10** | 1,023 |
| the same | 3 | 2,047 | 1; 11 | 1; 13 | 1,023 |
| the same | all | 2,047 | 1; 1,023 | 1; 2,057 | 1,023 |
| Only the last row | 1 | 2,047 | 1; 10 | 1; 10 | 10 |
| No solution | 1 | 2,047 | 1; 0 | 1; 0 | 0 |
| Each key twice | 1 | 125 | 1; 10 | 1; 10 | 93 |
| Behind 8 blocks without a solution | 1 | 18,431 | 9; 10 | 9; 10 | 1,023 |
| Behind 8 blocks with one solution each | 1 | 18,431 | **9**; 10 | **1**; 10 | 1,103 |
| the same | 3 | 18,431 | 9; 30 | 3; 52 | 1,103 |

- **A request for no answers does nothing.** No price, no step of the solver.
- **The solver makes the same steps in both**, also with many blocks: only blocks that are reached are solved.
- **The status asks the solver nothing**, in either version.
- **For all rows the reader takes twice as many steps.** The lazy list shares what neighbouring rows have in common.
- **An eager conversion can't be found by a proof.** `twice-turned` reverses the list twice. The answers are the same (`nobody-sees`), and every row is made. The runner counts that. It is the reason why the reader keeps a valuation and no list.
- **`Cost.solver-dives` is the true count**: Agda's number is GHC's in all seven queries, from 0 to 440.
- **The search visits every node even for one answer**, because it joins outcomes and not lists.

## 4. Times

Ordinary optimisation, a fresh process for each run, one warm-up and seven rounds with changing order, on an otherwise idle machine. Medians in ms; allocated MB; live MB. An empty cell was not run, because the search would not end.

| Query | Search | CA19B | Reader | Every row made |
| --- | ---: | ---: | ---: | ---: |
| No condition, one of 2^60 |  | 3.7; 0.6; 0.12 | 3.8; 0.6; 0.12 |  |
| the same, 1,000 |  | 33.3; 229.4; 0.18 | 32.9; 229.2; 0.22 |  |
| No condition, one of 2^12 | 6.1; 3.5; 1.71 | 3.1; 0.1; 0.07 | 3.2; 0.1; 0.07 | 3.7; 2.3; 0.59 |
| the same, all 4,096 | 15.6; 124.1; 1.71 | 14.8; 146.4; 0.32 | 14.9; 145.7; 0.33 | 16.6; 146.6; 0.63 |
| Only the last row of 2^60 |  | 4.3; 2.7; 0.12 | 4.3; 2.7; 0.16 |  |
| No solution in 2^60 |  | 3.7; 0.4; 0.12 | 3.8; 0.4; 0.12 |  |
| One, behind 60 blocks without a solution |  | 12.9; 1.8; 0.23 | 12.8; 1.8; 0.14 |  |
| One, where 60 blocks have one solution each |  | 11.3; 1.2; 0.23 | 3.2; 0.2; 0.07 |  |
| All, 60 blocks with one solution each, then 16 rows |  | 9.6; 1.5; 0.22 | 9.6; 1.5; 0.13 |  |

The shortest runs take about 3 ms, most of it probably the start of the process. So one answer costs almost nothing with either, also out of 2^60. The only difference is where blocks are left unread: 3 ms instead of 11. The last two rows of the table are different queries (the last block has ten bits in one, four in the other), so they can't be compared with each other. The ranges are in `measured.txt`.

## 5. What was checked

- **Outputs before counts.** 1,610 queries, 16,100 requests: seven kinds of queries, blocks up to five bits wide, up to three blocks in front, all fuels up to one more than needed, and 0, 1, 2, 3, 5, 7 and all answers. The search, the solver, the reader, second pages and both controls agree with an account in Python, which makes the rows from the words of the query.
- **A reversed list is told from the right one** in 358 of the queries, and Agda refuses `Reversed`.
- **Two refused files**, each with an accepted twin.

## 6. Limits

- **CA19B's plans only**: conditions are equalities and inequalities of two bits.
- **The number of blocks is the cost of the method.** Blocks without a solution are gone through one after the other.
- **The counts and the laziness are of this Agda and this GHC.** The proofs don't depend on either.
- **The status needs all prices.** A caller who wants it with the first answer has the solver's cost again.

## 7. Recommendation

1. **Don't replace the solver for the sake of one block.** The compiled one is lazy already.
2. **Use the reader where a request must be continued later, or where a plan has many blocks.** Its state is small and plain: the block, its solved conditions, one valuation, and the blocks behind it.
3. **Count rows in every client that passes the solver's list on.** One reversal, or one count of the list, makes them all.

No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca23g/run.py check'`, about four minutes.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca23g/run.py measure 7 <raw.csv>'`, on an idle machine. The samples are in `agda/ca23g/raw.csv`, the summary in `measured.txt`.
- `agda/caf2/run.sh roots $(cat agda/ca23g/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base ebae456899639f7dd39a180768dd92b1036548c9`: passed.
- `agda/scripts/check.sh`, all eight parts, runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Trusted: Agda, GHC, its counters, and the runner's account in Python.
