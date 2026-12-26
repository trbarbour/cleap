# Report: step CA25N (one allowance for a sequence of tree checks)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA25.md` (PR 927), CA25N · Trace [`doc/trace/CA25N.md`](../trace/CA25N.md) · Base `a5558f9c` · Sources [`agda/clients/CA25N/`](../../agda/clients/CA25N), [`agda/test/refused/CA25N/`](../../agda/test/refused/CA25N), [`agda/ca25n/`](../../agda/ca25n)

## 1. Answer

**One allowance can be carried through any number of calls.** Each pair of trees is tested with what the earlier calls have left. What all tests used and what is left are together exactly the allowance. The answers, decisions and spare fuel are the ordinary search's for every allowance, also when it is used up. There is no premise on the trees.

**It bounds the loss, but it can also lose the gain.** Forty tests that all fail late cost 28 ms with CA23K's budget for each call, and about 2 with one allowance. But if the first of twelve good pairs takes all the comparisons, the sequence takes 259 ms instead of 32.

**A limit for each single test helps where bad pairs come first.** With eight dear failures before four good pairs, one allowance takes 98 ms, and 21 if no test may take more than 1,000 looks and 10,000 comparisons. That limit is still taken from the same allowance.

## 2. The contract

The test is CA23K's. A **look** reads one node, and a **comparison** sets one key beside another. A `Purse` holds both. `ask` takes a purse and a pair, and returns the answers and the new purse. So the next pair needn't be known in advance. `series` does a list of them.

| Statement | Name |
| --- | --- |
| Every answer of a sequence is the search's, for pairs and with decisions and spare fuel | `series-search`, `series-traced`; one call: `ask-right` |
| What a test uses and what it leaves are what it was given | `used-and-left` |
| The same for a whole sequence, for each rule | `all-kept`, and so `all-within` |
| A test with a limit uses no more than the limit | `one-within` |
| After either budget is used up nothing more is read, and the purse stays | `nothing-left` |
| The second half of a sequence goes on with what the first has left | `series-++`, `in-the-end-++` |
| If all pairs are separate and the allowance is their price and one more of each, all are found apart, and one of each is left | `enough-for-all` |

**What is used is counted, and not worked out from the rest.** `inspectᵀ` is a copy of the test that counts each node read and each two keys compared. `counted-same` says that it finds the same. The compiled client doesn't run the copy. That the client's own reads agree is an observation (section 4).

**Two choices.**

- **Without a comparison left the test isn't begun,** though looks may be left. CA23K's test would read the first tree again for each call, up to the second tree's first split. The only thing given up is to find two trees apart of which one has no split (`given-up`), and there the search goes through the other tree once too.
- **An empty purse is passed on as it is.** Otherwise each call that doesn't look at it would leave an addition behind.

**The purse must be used in sequence.** `ask` is a pure function, so a caller who keeps an old purse can spend it twice. The theorems speak of a sequence that hands each purse on.

## 3. The wrong sequence

If the comparisons are given back before each call and the looks are not, three failing pairs use 18 comparisons of an allowance of 6 (`given-back-bills`), and no bound for all sequences holds (`comparisons-not-kept`). **No answer shows it.** `by-right` proves the answers right for this variant too. Only the account of what was used can tell, so a client that promises a bound must check that account.

## 4. Measurements

Medians of seven rounds after a warm-up, elapsed ms for the whole sequence, with about 4 ms for the program's start. Ranges, allocation and every sample are in `recorded/`. "Each call" gives CA23K's test the whole allowance again each time. "Limit" is 1,000 looks and 10,000 comparisons for one test, except in the second row (100 and 2,000).

| Sequence | Search | CA20L's test | Each call | One allowance | With a limit |
| --- | ---: | ---: | ---: | ---: | ---: |
| 40 dear failures, four units of fuel | 5.8 | 24.9 | 33.9 | 8.1 | 7.9 |
| 40 failures, two lines of 60, enough fuel | 716 | 710 | 759 | 709 | 743 |
| 12 good pairs `loose 24`, enough for all | 241 | 29 | 33 | 33 | 34 |
| the same, the first one takes all comparisons | 241 | 29 | 32 | 259 | 250 |
| 8 dear failures, then 4 good pairs | 91 | 35 | 36 | 98 | 21 |
| 4 good pairs, then 8 dear failures | 96 | 26 | 31 | 20 | 19 |
| 4,000 small pairs `loose 1` | 13.7 | 12.6 | 13.4 | 13.6 | 13.3 |
| 200 pairs `loose 6` | 25.2 | 13.1 | 13.5 | 13.7 | 13.6 |

- **In the second row nothing can be told apart.** The samples spread from 490 to 920 ms. The searches are so much longer than the tests that the allowance doesn't matter.
- **To carry the purse costs nothing that I can see**, also in 4,000 small calls.
- **The allowance for the mixed sequences** is 20,000 looks and 60,000 comparisons. Two dear failures and a part of a third use all the looks.

**Counted** in the compiled program. Refused looks are counted too, so the numbers are slightly above the proved ones.

| Sequence | Way | Nodes of the first trees | Of the second trees |
| --- | --- | ---: | ---: |
| 40 dear failures | each call | 280 | 327,640 |
| | one allowance (8,198 looks) | 7 | 8,191 |
| | with a limit | 94 | 8,144 |
| first good pair takes all comparisons | each call | 588 | 7,788 |
| | one allowance | 49 | 649 |

The counting copy runs in none of them. A pair that is searched takes the same number of steps as without a test.

**Memory.** The most live memory in 16,000 small calls, sampled: 3.4 MB for the search and for an allowance that is empty, 1.3 while the allowance lasts. So nothing piles up beyond what the plain search holds.

## 5. Controls

**Closed cases by `refl`**, with results written by hand: a mixed sequence with its bills, the same with one look less, the first success taking all comparisons, two failures with and without a limit, a limit larger than what is left, and four dear tests beside a search that is cut at once.

**Four refused files**, each with an accepted twin: `ComparisonsBack`, `FailureIsFree`, `ReadsWithoutComparisons`, `LimitIsAGift`.

**The compiled programs** agreed with an account in Python on all 10,828 requests, 28 of them with results written by hand. The account lists and joins the ways of both trees, and works out findings and costs from the lists of nodes. For CA23K's trees the lists come from CA23K's account.

| Wrong program | Requests that differ | In the answers |
| --- | ---: | ---: |
| the comparisons are given back before each call | 207 | 0 |
| both are given back before each call | 221 | 0 |
| the limit for one test is forgotten | 804 | 0 |
| one unit of fuel too little for each search | 3,937 | 3,937 |

## 6. Limits

- **The bound is on looks and comparisons,** and not on time. A comparison reads two keys bit by bit.
- **Which pairs gain depends on their order.** The client doesn't know which test will pay. `enough-for-all` is the only statement that a pair is served by the product, and it asks for all pairs to be separate and no limit.
- **The searches have no common allowance.** Only the tests have.
- **The pairs are independent.** A second tree that depends on the first one's answer is CA23R's case, and is not used here.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Ask the source first,** as CA23K found. A proof takes nothing from the allowance.
2. **For a long run of unknown pairs use one allowance and a limit for each test.** The limit should be well below the allowance, and large enough for the pairs that are expected to gain.
3. **Check the account, not only the answers,** in any client that promises such a bound.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca25n/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes one to four minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca25n/roots.txt)`. Inventory: `agda/caf3/inventory/CA25N.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=a5558f9c4fc1f028983c2952829f9404ea8a0f84 agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
