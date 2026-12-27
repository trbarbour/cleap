# Report: step CA28M (one budget for all work of making records)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA28.md` (PR 1037), CA28M · Trace [`doc/trace/CA28M.md`](../trace/CA28M.md) · Base `6e98e1c3dd945540de99df884d82dddcf21c889b` · Sources [`agda/clients/CA28M/`](../../agda/clients/CA28M), [`agda/test/refused/CA28M/`](../../agda/test/refused/CA28M), [`agda/ca28m/`](../../agda/ca28m)

## 1. Answer

**One budget now bounds everything that CA25P's client prepares in a call, and it changes no answer.** It pays one unit for each node visited, while finding the keys of the second tree and while making each record. Records without an answer and records that are never finished pay too. The first visit that can't be paid isn't made. What was begun is thrown away, and that success and all later ones are searched as usual.

**Both statements hold for every budget, tree, client, fuel and decision of the caller,** without a premise (`bounded-right`, `bounded-within`).

**The budget is an insurance, not a gain.** It limits the loss where records don't pay. Where they do pay, a budget that is too small loses most of the gain. All answers, ms for one request, with a client that always fails:

| Trees | Search | CA25P | Enough | One visit too few | Half | A tenth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `captured 40`, 41 records, used often | 99 | 18 | 27 | 28 | 78 | 100 |
| `loose 40`, one record for all | 131 | 11 | 12 | **136** | 134 | 133 |
| `triangle 60`, no record serves twice | 15 | 34 | **48** | 49 | 37 | **17** |
| `common-last 5`, 1,023 records, each used once | 10 | 10 | **24** | 24 | 16 | **10** |

**The bookkeeping costs time of its own.** With an ample budget the client is 1.5 times as slow as CA25P's in `captured` and 2.5 times in `common-last`. Section 4 says why.

## 2. How it is built

**The two walks** (`Work`). `survey` finds the part of the second tree that the fuel can reach, and its keys. `gather-within` makes CA20L's record. Each asks for one unit before it looks at a node. A failure costs one, and so does a split that the fuel can't pay for.

**Each walk gives all or nothing.** It gives exactly the landed result at the price of its visits, or there are more visits than the budget has (`survey-bought`, `gather-bought`).

**The purse goes through the walk of the first tree** (`Client`), with the record in scope. The first success is searched and nothing is prepared for it, as in CA25P. The second one buys the keys. After that a success buys the record of its scope, unless that one is there already. A record is found again when the walk comes back from an inner scope.

**After a purchase that failed the purse is empty,** since every unit was spent on visits. So no later success tries again.

**The run is one stream** of the client's results with a note for each payment. The statement about cost and the one about answers speak of the same object.

## 3. What is proved

| Statement | Name | Premise |
| --- | --- | --- |
| The results and the status are the search's | `bounded-right`; for a client that searches on, `budget-search`, `budget-decoded` | none |
| Every pair has the search's own decisions and spare fuel | `budget-states` | none |
| All payments of a call together are at most the budget | `bounded-within` | none |
| A purchase succeeds exactly if its visits can be paid, and costs that many | `survey-bought`, `gather-bought` | none |
| There are no more keys than visits | `few-keys` | none |

**The bound counts visits to nodes of the second tree.** Not in it:

- **Comparisons of keys.** Finding the keys compares each one with those found before, so with v visits there are at most v² comparisons. That follows from `few-keys` by hand and isn't a theorem here.
- **The questions for the scope:** whether a decision of the first tree is on a key of the second one.
- **The search itself** and reading from a record.

## 4. Measurements

Medians of seven interleaved rounds after a warm-up, 63 requests. The start of the program takes 3.2 ms, measured the same way in a run of its own (`recorded/start.csv`). It is taken off, and repeated requests are divided. Ranges are mostly within 5% of the median. `recorded/` has all samples.

**An expensive record without an answer.** Every way of the second tree fails:

| Trees | Search | CA25P | Enough | One visit too few |
| --- | ---: | ---: | ---: | ---: |
| `y`, one record of 255 visits for 127 successes | 3.5 | 0.1 | 0.3 | 3.6 |
| `x`, 1,023 records with 69,564 visits, each used once | 9.1 | 6.9 | 11 | 10 |

A limit on the entries of a record wouldn't see these: there are none.

**What was bought,** from the account (`recorded/paid.txt`):

| Trees | Budget | For the keys | Records | For them | Thrown away |
| --- | ---: | ---: | ---: | ---: | ---: |
| `captured 40` | enough | 1,721 | 41 | 2,541 | 0 |
| | 2,131 | 1,721 | 5 | 400 | 10 |
| | 426 | 0 | 0 | 0 | 426 |
| `loose 40` | enough | 1,721 | 1 | 1,721 | 0 |
| | 3,441 | 1,721 | 0 | 0 | 1,720 |
| `common-last 5` and `x` | enough | 2,047 | 1,023 | 69,564 | 0 |
| | 7,161 | 2,047 | 75 | 5,100 | 14 |

**Repeated failed continuations** are the client of the first table and the rows of `common-last`. CA25P makes all 1,023 records for them. With a tenth of the price 75 are made, and the time is that of the search.

**A client that goes on:** `captured 40` takes 111 ms by search, 32 with CA25P and 42 with an ample budget, `loose 40` 152, 34 and 36.

**The first answer** when only the last first number goes on, `captured 40`: 7.5 ms by search, 5.5 with CA25P, 6.5 with an ample budget, 8 with a tenth.

**Why an ample budget is slower than none.** Counted in the compiled `captured 12`: both clients visit 181 nodes for the keys and 259 for the records. The comparisons of keys are 74,680 against 39,093. Here the question whether a key belongs to the second tree is asked again on the way back and once more for each record. CA25P asks once and shares the answer. Besides, a record is finished before its first use here, while CA25P's rows come as they are read. That matters in `common-last`, where the client is slower without more visits.

**Live memory:** `captured 40` holds 0.60 MB with an ample budget and 0.46 with CA25P, `loose 40` 0.38 and 0.39.

## 5. Controls

**Closed cases by `refl`** with payments written by hand: budgets of six, five and two visits where six are needed; an empty record of seven visits; a client that always fails; a record that is found again behind an inner scope; cuts, and a decision of the caller, for three budgets.

**One wrong way:** `over-budget`, where the purse is filled again for each record.

**Four refused files,** each with an accepted twin: `OneVisitShort`, `EmptyIsFree`, `ThrownAwayIsFree`, `CutForgotten`.

**The compiled program** agreed with an account in Python on 25,949 requests, 29 of them with results written by hand. The account lists ways and joins them, and counts nodes as different beginnings of ways. It doesn't search.

**My first set of trees missed a fault.** No tree came back from an inner scope to an outer one, so a program that kept the inner record too long passed. I added such trees (`woven`), and it is noticed now. One payment that I wrote by hand for them was wrong (10 for 9 visits). I had counted one node too many.

**Seven wrong programs,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| the purse isn't lighter after a record | 13 |
| work that is thrown away isn't taken from the purse | 33 |
| a failure costs nothing | 30 |
| a record is still used after its scope | 27 |
| the outer record is forgotten in an inner scope | 3 |
| after the budget the search starts from the caller's decisions | 85 |
| a record is made with the fuel of the success that needs it | 39 |

**The first three and the fifth change no answer.** Only the notes show them.

## 6. Limits

- **All or nothing.** One visit too few loses the whole of `loose`, and 3,441 visits are for nothing. Whether a purchase can be paid is known only at its end.
- **Records are bought in the order of the search,** not where they pay best.
- **The budget has no unit of time.** A visit costs about the same as in the search, but comparisons of keys aren't bounded by the theorem.
- **Rules about the first visible answer and about inspections stay out,** as the brief says.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Offer the budget to callers who need a guarantee** on preparation. Keep CA25P's client for the others.
2. **If it is adopted, ask once per decision** whether its key belongs to the second tree, and keep the answer for the way back. That should remove most of the extra cost in `captured`.
3. **Don't set a default budget.** No single number was good for both `loose` and `triangle`.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca28m/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes 1 to 9 minutes. `paid` needs no compiler.
- The plan of `measure` got its first request, the start of the program, after the recorded rounds. So `measured.txt` has 63 requests and a new run has 64.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca28m/roots.txt)`. Inventory: `agda/caf3/inventory/CA28M.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=6e98e1c3dd945540de99df884d82dddcf21c889b agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
