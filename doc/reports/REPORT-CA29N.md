# Report: step CA29N (one question for each decision, and the answer kept for the way back)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA29.md` (PR 1148), CA29N · Trace [`doc/trace/CA29N.md`](../trace/CA29N.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29N/`](../../agda/clients/CA29N), [`agda/test/refused/CA29N/`](../../agda/test/refused/CA29N), [`agda/ca29n/`](../../agda/ca29n)

## 1. Answer

**CA28M's client can ask once per decision whether the key is one of the second tree, and nothing else changes.** It asks on the way down and keeps the answer with the decision. The other side of the split, the way back and each record that is made read it there. The run is CA28M's, payment by payment and pair by pair, for all trees, fuel, budgets and decisions of the caller (`same-run`, without a premise).

**The questions compare between a third and a sixteenth of the keys that CA28M's do,** and in `captured` the whole extra cost against CA25P's client is gone:

| Trees | Keys compared: CA28M | This step | CA25P | ms, enough credit: CA28M | This step | CA25P | Search |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `captured 40`, 41 records in turn | 267,039 | **102,500** | 93,360 | 27.2 | **18.8** | 18.0 | 100 |
| `triangle`, no record serves twice | 2,140 | 1,248 | 1,082 | 49 | **38** | 34 | 15 |
| `common-last 5`, 1,023 records, ten decisions deep | 111,491 | **9,161** | 11,705 | 20.2 | 19.3 | 8.3 | 8.6 |
| `loose 40`, no relevant key in the first tree | 44,940 | 38,460 | 28,580 | 12.4 | 12.0 | 11.2 | 135 |
| `woven 6`, an outer record found again | 21,362 | 3,206 | 7,991 | 16.0 | 15.3 | 12.6 | 15.6 |

The comparisons are for the client that always fails. They include those for finding the keys, which are the same in both budgeted clients. For `triangle` they are for size 12 and the times for size 60. For `woven` the sizes are 5 and 6.

**In `common-last` the questions were not what costs.** 92% of the comparisons are gone, and only 5% of the time. What is left is that a record is finished before its first use, where CA25P's rows come as they are read. CA28M's report names both reasons, and this separates them.

**Without credit nothing is asked and nothing is gained.** The kept client is then up to 6% slower than CA28M's (section 4).

## 2. How it is built

**The answers have a type that depends on the way** (`Kept.Answers`): one for each decision. The state has the way in its type too. So no program can read an answer that wasn't put down, or keep one after its decision was left. The refused file `AnswerKeptTooLong` is such a program.

| Step of the walk | CA28M asks | This step asks | It uses the answer for |
| --- | --- | --- | --- |
| down into the first side (`enter`) | once | **once** | whether the record is still in scope |
| over to the other side (`turn`) | twice | no | the same |
| back above (`leave`) | once | no | which record is in scope again |
| the second success, where the keys are found (`ask-all`) | | **once for each decision of the way** | the decisions made before |
| making a record (`noted-by`, `begun-by`) | twice for each decision of the way | no | its decisions and its fuel |

**The keys can be found below a decision,** since the first success is served by searching. Then no question was asked on the way down. `ask-all` asks for all decisions of the way at once, and the answers are there for the way back.

**The entry limit of CA27M and CA29M is not in this client.**

## 3. What is proved

| Statement | Name |
| --- | --- |
| The whole run is CA28M's: every payment, pair, decision, spare fuel and the status, in order | `same-run` |
| So all payments are within the budget | `kept-within` |
| So the results are the search's | `kept-right`, `kept-search`, `kept-states` |
| Going down, turning and coming back keep the answers equal to those of asking again | `enter-same`, `turn-same`, `leave-same` |
| The decisions and the fuel of a record, read from the answers, are those of asking again | `noted-same`, `begun-same` |

**No statement has a premise,** so shadowed decisions, keys that come again and nested scopes are covered. The brief names them, so there is a closed case for each.

**How many keys are compared is not a theorem.** It is counted, and it equals an account (section 4).

## 4. Counts and measurements

**Counted in the compiled program** (`recorded/count.txt`): calls of `known`, one for each key that is compared and one at the end of a list.

| Trees | Finding the keys | This step's questions compare | Questions | Most answers kept |
| --- | ---: | ---: | ---: | ---: |
| `captured 12` | 1,158 | 2,040 | 90 | 13 |
| `captured 40` | 35,220 | 67,280 | 860 | 41 |
| `common-last 3` | 120 | 305 | 63 | 6 |
| `common-last 5` | 2,036 | 7,125 | 1,023 | 10 |
| `loose 40` | 35,220 | 3,240 | 40 | 40 |
| `woven 5` | 2,036 | 1,170 | 165 | 15 |

- **The account agrees exactly in all nine rows.** It asks once for each decision that is met from the second success on, and once for each one on the way to that success.
- **What is kept is one answer for each decision of the current way.** So it is bounded by the fuel, and it doesn't grow with the number of records.
- **Live memory is the same** within 5%: 0.92 MB against 0.88 in `captured 40`, 6.97 against 6.94 in `common-last 5`.
- **Most of what is left in `captured` is the length of the key list.** A question compares 78 keys on average.

**Times,** medians of seven interleaved rounds after a warm-up, 57 requests, every output compared. ms for one request, the start of the program (3.5) taken off. `recorded/` has ranges and all samples.

| Trees, client | Search | CA25P | Enough: CA28M | This step | Half: CA28M | This step | Nothing: CA28M | This step |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `captured 40`, fails | 99.8 | 18.0 | 27.2 | **18.8** | 79.3 | 77.2 | 100.2 | 100.0 |
| `captured 40`, goes on | 111 | 32.3 | 42.3 | **34.3** | 92.5 | 90.0 | 112 | 113 |
| the same, first answer | 7.4 | 5.1 | 6.4 | 6.1 | 6.4 | 6.1 | 7.3 | 7.5 |
| `common-last 5`, fails | 8.6 | 8.3 | 20.2 | 19.3 | 13.6 | 13.5 | 8.5 | 9.0 |
| `loose 40`, fails | 135 | 11.2 | 12.4 | 12.0 | 137 | 137 | 135 | 136 |
| `triangle 60`, fails | 14.9 | 34.2 | 49.0 | **38.0** | 37.3 | 37.2 | 14.8 | 14.9 |
| `woven 6`, fails | 15.6 | 12.6 | 16.0 | 15.3 | 19.1 | 19.6 | 15.3 | 16.1 |

- **The gain is where keys are many and records are cheap,** `captured` and `triangle`.
- **After the budget is used up there are no more questions,** in either client. So the gain with half the credit is small.
- **Without credit** the walk still carries its state. This step allocates more for that (57.7 MB against 46.1 in `common-last`, four times), and is 0.5 ms slower there and 0.8 ms in `woven`.

## 5. Controls

**Closed cases by `refl`,** results written by hand:

- **The answers of a way** with one relevant key between two others, and the noted decisions and fuel read from them (`answers-of-way`, `read-off`, `none`).
- **An irrelevant key** leaves the record in scope below and above (`irrelevant`).
- **A decision that must be restored:** no record on either side below it, and the outer one again above (`restored`). `found-again` shows it in a whole run.
- **A key that comes again** on a way (`comes-again`), and **a shadowed decision** of the caller (`shadowed`).
- **No credit, one visit short, and a cut.**

**Four refused files,** each with an accepted twin: `AnswerKeptTooLong`, `IrrelevantIsRelevant`, `NotRestored`, `CutForgotten`.

**The compiled program** agreed with CA28M's account in Python on 36,319 requests, half of them for CA28M's own client, and 31 with results written by hand. The account lists the ways of both trees and joins them. It doesn't search.

**Eight changed programs:**

| Changed | Requests that differ |
| --- | ---: |
| the answer of an inner decision is read for the outer one | 505 |
| the record of the first side is used on the other one | 282 |
| the answer for the other side is "no" | 305 |
| the inner record stays after its scope | 54 |
| the outer record isn't restored | 6 |
| an irrelevant key ends the scope | 40 |
| the decisions made before the keys were found are taken for irrelevant | 502 |
| each side asks again | 0 |

**The last one is right and only does more work.** The theorem is about the run, and the run doesn't show the questions. The count does. The fifth is noticed only by the payments: the answers are right, and a record is paid twice.

## 6. Limits

- **The question itself still walks a list of keys.** With an index a question would be cheaper. That is another change.
- **The budget doesn't count comparisons,** as in CA28M. Per run they are at most the questions times the keys, by hand and not proved.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors.

## 7. Recommendation

1. **If CA28M's budget is offered, use this client for it.** The guarantee is the same by `same-run`, and in the measured cases where records pay, the budget costs at most a quarter more than CA25P's client.
2. **The next gain is in `common-last`:** make a record's rows as they are read, and still pay for them before they are visited. The questions are no longer worth more work there.
3. **CA29M's product can take the same step** for its scopes. That is for the review, since both are in this round.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca29n/run.py check'`, and `count`, `fault`, `memory`, `measure 7 raw.csv`. Each takes 4 to 7 minutes, most of it for compiling.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca29n/roots.txt)`. Inventory: `agda/caf3/inventory/CA29N.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=b19ded70933e805712f383c5b68402905aaaf960 agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
