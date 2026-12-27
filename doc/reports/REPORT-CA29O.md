# Report: step CA29O (checking a deliberately shortened page)

27 December 2026 · Claude for Timothy Barbour · Brief: CA29O in [`doc/TASK-AGDA-CA29.md`](../TASK-AGDA-CA29.md) · Builds on [CA28K](REPORT-CA28K.md) and [CA25M](REPORT-CA25M.md) · Trace [`doc/trace/CA29O.md`](../trace/CA29O.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29O/`](../../agda/clients/CA29O), [`agda/test/refused/CA29O/`](../../agda/test/refused/CA29O), [`agda/ca29o/`](../../agda/ca29o)

## 1. Answer

**A client can check a page that stops on purpose, without the rest of the answers.** The question names the equation x + (p + 2) y = t, the bounds, the fuel, the number of the first row wanted and the most rows wanted. For each question the check takes exactly one page, the slice of the search's answers:

- what is accepted is that slice, with the right label and the right statements about what follows (`Right.accepted-page`);
- that slice is accepted (`Right.page-accepted`).

Both hold for every start, length and fuel, for coins worth 1 and any p + 2, and so for the generated `change` (`Right.Change`).

**`cut` doesn't mean that more rows follow.** A page states three separate things: the number of the next row, whether there is such a row under this fuel, and whether the search has ended. All four combinations of the last two occur, in proved examples (section 3).

**The check isn't faster than making the page again.** For 100 rows, making the page oneself and comparing takes less time. The check gives the reason for a refusal, and for 10,000 rows it holds less in memory (section 5).

## 2. The check

`Page.verdict` goes through seven tests and names the first one that fails:

| Order | Test | Refusal |
| --- | --- | --- |
| 1 | The page is labelled with this question | `other-question` |
| 2 | There are at most as many rows as asked for | `too-long` |
| 3 | Each row is the answer with its number (CA28K) | `wrong-row` |
| 4 | The next number is the start and the number of rows | `wrong-next` |
| 5 | The status is right for this fuel | `wrong-status` |
| 6 | The page is full, or there is no row with the next number | `too-short` |
| 7 | It says correctly whether there is a next row | `wrong-more` |

**The label comes first, as the brief asks.** In the compiled comparison 13,255 pages for another question would pass without that test. More fuel often leaves the page as it is.

**The length comes before the rows.** So the client's work depends on what it asked for, and not on what it is sent: at most one row check more than the length (`Work.checks-most`). Each takes at most 22 operations (CA28K's `check-cost`).

**One extra check answers "are there more?"** CA28K's `none-at` tells whether there is an answer with the next number. So the client doesn't have to ask for one row more than it wants.

**Pages can be put together.** If the second begins with the next number of the first, their rows are those of one longer page (`Right.joined`). This holds within one fuel.

## 3. Small cases

x + 2y = 4, with x up to 4 and y up to 2. The answers are (4, 0), (2, 1), (0, 2). All of these hold by `refl` in [`Controls.agda`](../../agda/clients/CA29O/Controls.agda).

| Asked | Page | |
| --- | --- | --- |
| Fuel 5, from 0, 2 rows | (4, 0), (2, 1), more, cut | accepted |
| Fuel 6, from 0, 2 rows | (4, 0), (2, 1), more, ended | accepted |
| Fuel 5, from 2, 2 rows | (0, 2), none, cut | accepted: cut, with no further affordable row |
| Fuel 6, from 2, 2 rows | (0, 2), none, ended | accepted |
| Fuel 4, from 0, 2 rows | (4, 0), none, cut | accepted, though fuel 5 brings two more |
| No rows, from 1 or 3 | empty, more or none | accepted |
| 2 rows, from 7 | empty, next is 7, none | accepted |
| 2 rows, from 0 | (4, 0), (0, 2) | `wrong-row`: the middle is missing |
| 2 rows, from 0 | (4, 0), (4, 0) | `wrong-row`: a row twice |
| 2 rows, from 0 | all three | `too-long` |
| 2 rows, from 0 | (4, 0), more | `too-short` |
| 2 rows, from 0, fuel 5 | the right page for fuel 6 | `other-question` |

CA28K's check of a whole reply refuses the shortened page, as it should (`whole-only`).

Two files are refused by Agda: a page that is too short and admits it (`ShortPage`), and a last page that takes `cut` for more rows (`CutMeansMore`).

## 4. Compared with an independent model

- 234,850 compiled requests agree with a model in Python that lists all pairs within the bounds, prices them and takes the slice ([`recorded.txt`](../../agda/ca29o/recorded.txt)).
- They come from 8,540 questions: targets 0 to 7, small bounds, every fuel up to one more than needed, every start up to two past the end, 0 to 3 rows.
- 108,885 pages are judged: right ones by arithmetic and from the generated search, and changed ones with a row doubled, a row missing, rows too many or too few, a wrong next number, a wrong statement on more rows, a wrong status, or another fuel or target. Every refusal has the reason that the model gives.
- **Simpler rules fail.** Taking `cut` for "more rows" is wrong for 5,508 of the 8,540 questions. Taking a full page for "more rows" is wrong for 2,131.
- **Counted:** 50 right rows take 51 row checks from number 0 and from number 400. 350 rows in place of 50 take none. A missing first row takes one.

## 5. Measured

The query has 499,999 answers; the pages begin with number 400,000. Median of seven rounds (range), in ms with collections. All rows include making the page that is checked.

| Rows | Checked | Made again and compared | Page only made |
| --- | --- | --- | --- |
| 100 | 0.0321 (0.0303-0.0347) | 0.0230 (0.0225-0.0252) | 0.0085 (0.0078-0.0120) |
| 10,000 | 3.33 (3.26-3.71) | 3.55 (3.24-4.37) | 0.51 (0.44-0.72) |
| None | 0.0026 (0.0026-0.0029) | | |

- **The position costs nothing.** Nothing goes through the 400,000 rows before the page.
- **Live data** for 10,000 rows are at most 0.91 MB for the check and 1.56 MB for the comparison. For 100 rows they are the same ([`memory.txt`](../../agda/ca29o/memory.txt)).
- **Most of the time can be on the other side.** 10 of 31 rows take 0.0049 ms with a page made by arithmetic, and 58.6 ms with a page from the generated search. Both include the same check.
- Allocation is in [`table.txt`](../../agda/ca29o/table.txt), and the samples are in [`raw.csv`](../../agda/ca29o/raw.csv).

Times come from GHC's runtime with Agda's usual flags and `-rtsopts`, after a warm-up, in the opposite order in every second round. Quick requests are repeated up to 5,000 times in one process. The start of the process, 0.22 ms, isn't counted. Every output was compared. Limits of 60 s and 4 GB weren't reached. Intel Xeon at 2.1 GHz with four processors.

## 6. Limits

- "No more rows" is about this fuel. Only `exhausted` says that more fuel brings nothing.
- Joining pages needs the same fuel for both.
- The label is compared, and not signed. It guards against replies that were mixed up. A page with a forged label still has to be right for the question that the client asked, since all tests use the client's own question.
- It is for coins worth 1 and p + 2. For two equal coins a row's number changes with the fuel (CA28K).
- The page made by arithmetic, which the measurements compare with, is checked against the model here and not proved.

## 7. Recommendation

**Give a page the next number, "more rows" and the status as three separate fields.** That applies to any client that shows pages, also where the check itself isn't used.

**Use the check where a client gets rows from elsewhere and wants to know what is wrong with them.** A client that only wants the right rows can make them itself.

No decision of Tim's is needed for this step to land. CA28K is unchanged.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca29o/run.py check'` compares and counts, in a few minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca29o/run.py table agda/ca29o/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca29o/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions. Trusted besides: GHC, its counters, and the Python model.
