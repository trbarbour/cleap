# Report: step CA37A (cheaper selection of names and guard)

31 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA37.md` (PR 1637), CA37A · Trace [`doc/trace/CA37A.md`](../trace/CA37A.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37A/`](../../agda/clients/CA37A), [`agda/test/refused/CA37A/`](../../agda/test/refused/CA37A), [`agda/ca37a/`](../../agda/ca37a)

## 1. Answer

**`quick` makes the choice of CA36A's `select` from one table of the wanted pairs.** It's the same choice for every request and every bound for x (`quick-is`): the same names in the same order, the same guard, or a refusal.

**With x up to 40 the slowest measured selection falls from 2,505 to about 5 ms, the start of the process included.** A process that does nothing also takes about 5 ms. With x up to 30, CA36Q's whole request that is forced by the target falls from 657 to 12 ms. There, selection no longer hides what pruning saves.

**It keeps a little more live data:** 97 kB instead of 73 with x up to 40. Nothing is installed.

## 2. How it works

- **The table** has a row for each x up to the bound. The row has one truth value for each y from x down to 0.
- **`decide` reads the answers off the table.** CA35B's `names?` looks for a wanted pair that the answers miss by asking for the answers again at each pair. Here each answer is read once, then the table is compared with it once.
- **A candidate is one mark.** Without one of its exclusions a request wants one more pair at most. So a candidate changes one place in the table of the request (`marked`).
- **Some candidates need no table.** If the pair still isn't wanted, because of a second copy or another statement, the table is unchanged (`unmarked`). It was already refused, so the candidate is too.

**Order:** names first, then CA35B's guard, then the written exclusions from left to right, as in CA36A.

## 3. What is proved

- **The same choice:** `quick-is`, from `decide-is` for the names and `candidate-is` for each candidate.
- **The same reply as CA36Q's caller,** at every fuel, target, supply, budget and helper (`same-reply`). So it's also the reply of the ordinary search on the selected route (`same-ordinary`), CA36A's promises hold (`kept`), and CA35Q's supported requests keep their reply (`as-before`).
- **A refusal has CA36A's evidence** (`refusal-of`). It isn't computed for a reply. It comes from `select`, so asking for it costs what CA36A's selection costs.

The cost isn't a theorem. It is the behaviour of compiled runs.

## 4. Compared with the landed code

**3,000 random compiled requests,** x up to 4, up to four statements, copies and contradictions among them:

- **Selection:** both versions print the same names, guard and answers. 1,830 requests are said by names, 568 with a guard and 602 not at all, which agrees with an independent Python model that tries all answers.
- **Replies:** this caller and CA36Q's, each with all three helpers, give one reply. 853 replies are incomplete for lack of fuel. The model checks all rows of a complete reply, and the order of an incomplete one.

## 5. What it costs

ms for a process, median (range) of seven rounds, and allocated MB.

| Request | x up to | Landed | New |
| --- | --- | --- | --- |
| not (8, 5) | 10 | 12 (11 to 16); 16 | 5 (4 to 5); 0.2 |
| | 20 | 75 (68 to 99); 211 | 5 (4 to 6); 0.2 |
| | 30 | 400 (293 to 481); 1,183 | 5 (4 to 8); 0.3 |
| | 40 | 1,302 (1,109 to 1,676); 4,286 | 5 (4 to 6); 0.4 |
| not (b, b), the last pair | 10 | 15 (11 to 17); 20 | 4 (4 to 6); 0.2 |
| | 20 | 144 (117 to 163); 361 | 6 (5 to 6); 0.2 |
| | 30 | 718 (637 to 833); 2,201 | 5 (4 to 8); 0.3 |
| | 40 | 2,505 (2,116 to 3,084); 8,236 | 5 (5 to 6); 0.5 |
| three exclusions, the third selected | 40 | 1,463 (1,362 to 2,062); 4,756 | 5 (4 to 13); 0.4 |
| four exclusions, none works | 40 | 55 (44 to 64); 150 | 5 (4 to 7); 0.3 |
| x is 1 and x is 2, two exclusions | 40 | 11 (8 to 13); 12 | 5 (4 to 6); 0.3 |

- **Larger bounds, new only:** with x up to 160 the slowest takes 9 ms (7 to 11) and allocates 5 MB. Single runs with x up to 1,280 took 0.2 s and allocated 337 MB, so allocation follows the number of pairs. The landed selection wasn't run past 40, where it already allocates 8 GB.
- **Candidates:** for "four exclusions, none works" at x up to 20, four are tried after CA35B's plan and all four need their table read. For the contradiction two are tried and neither does.

**Whole requests,** budget 1,000, exclusion when decided:

| Case | CA36Q's caller | This caller |
| --- | --- | --- |
| x to 30, z = 0, target 91, not (30, 30) | 657 (548 to 851) | 12 (11 to 14) |
| x to 2, z to 80, target 4, not (2, 1), not (1, 1) | 35 (32 to 46) | 36 (34 to 46) |
| the first case for all targets 0 to 91, one selection | 8,399 (7,649 to 9,921) | 6,741 (6,495 to 8,188) |

With small x selection was free before. In the batch the time is in the searches, so a cheaper selection changes little. The solver isn't the best helper there (CA36Q's report, section 4).

**Live data,** in processes of their own with `-A64k -G1`: the table costs 97 kB against 73 for the last pair at 40, and 405 kB at 160. A process that does nothing has 53. A whole request differs by at most 51 kB.

**Method:** normal optimisation, one warm-up and seven interleaved rounds on an otherwise idle machine. Each run may use 4 GB and 120 s. None was stopped. Raw samples in `raw.csv`, summary and live data in `times.txt`.

## 6. Limits

- One guard at most, and only a written exclusion, as in CA36A. No statements about z.
- **`Hidden` reaches private functions of CA35B and CA36A** by reflection, as CA18A did, so the proof can speak about them. It adds no assumption. A change to their names would stop this step's build.
- **Three refused files,** each with an accepted twin: `MarkedAnyway` (a pair is marked although a copy still excludes it), `LaterFirst` (a later exclusion said to be selected) and `NoEvidence` (evidence of a refusal where there are names).

## 7. Reproducing this

- **File roles:** `Lists`, `Table`, `Select` and `Caller` run and prove. `Hidden` is for proofs. `Controls` has the closed cases, and no module imports it. `Program` and `ca37a/Main.agda` are for the compiled comparison only.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca37a/roots.txt)`. Inventory: `agda/caf3/inventory/CA37A.tsv`. A copy of `Controls` with the row (3, 0) for (4, 0) is refused, so that check runs.
- **The comparison:** `agda/ca37a/run.py`, by hand. CI doesn't run it.
- **The study's whole check:** `CLEAP_AGDA_BASE=d9903a84b871aaf2d4d1d959928b16f54725d6b1 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA35A, CA35B, CA35Q, CA36A, CA36B and CA36Q are used as landed.
