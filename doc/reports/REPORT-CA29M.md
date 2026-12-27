# Report: step CA29M (one limit for entries and one for work, in one product)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA29.md` (PR 1148), CA29M · Trace [`doc/trace/CA29M.md`](../trace/CA29M.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29M/`](../../agda/clients/CA29M), [`agda/test/refused/CA29M/`](../../agda/test/refused/CA29M), [`agda/ca29m/`](../../agda/ca29m)

## 1. Answer

**One scoped product can keep both limits, and no result changes.** The *places* of CA27M bound the entries of all records that are alive together. The *work* of CA28M bounds the nodes that are visited while keys are found and records are made. Places come back when a scope ends or a record is given up. Work never comes back.

**Both hold at every point of every call,** for all trees, fuel, decisions of the caller, allowances and budgets, without a premise (`both-kept`). The pairs in order, their decisions and spare fuel, and the status are the ordinary search's (`limited-traced`).

**The work limit does two things that places can't do:**

- **It sees records without an answer.** They take no place and can cost any number of visits.
- **It bounds the wait for the first pair.** This product finds all keys of the second tree before the first pair. With a tenth of the work that takes 0.4 ms in place of 7 for `loose 40`.

**With enough of both, the second limit costs about a tenth at most** beside CA27M's product, 21% more before the first pair. All answers, ms for one request:

| Trees | Search | CA27M | CA28M | Both, enough | One place too few | One visit too few | Half the work | A tenth |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `nested 40`, 40 records in each other | 23 | 12 | 22 | 13 | 13 | 13 | 21 | 22 |
| `loose 40`, one record for all | 133 | 9.8 | 14 | 11 | **140** | **141** | 140 | 136 |
| `captured 40`, 40 records in turn | 99 | 19 | 29 | 19 | 26 | 20 | 86 | 100 |
| `triangle 60`, no record serves twice | 15 | **34** | **49** | **38** | | 23 | 19 | 16 |
| `common-last 5`, the same | 8.6 | 9.8 | 23 | 9.8 | | 9.5 | 9.1 | 9.0 |
| `y 7`, one empty record for 128 successes | 3.6 | 0.2 | 0.3 | 0.2 | | 3.6 | 3.7 | 3.6 |
| `z 5`, 32 empty ones, each for 32 | 8.5 | 1.8 | 2.4 | 1.8 | | 2.4 | 9.0 | 8.6 |

## 2. How it is built

**One walk makes a record with both accounts in the hand** (`Making.make`). It pays one unit before it looks at a node, and an answer takes a place as well. It ends in one of three ways: the record, *no place*, or *no work*. If it is given up, it says what is left of the account that wasn't used up.

**The two accounts go through the product as two numbers** (`Scoped.Run`), and never mix:

| What happens | Places | Work |
| --- | --- | --- |
| The keys are found, or the work ends before | as before | lighter by the visits |
| A record is made | lighter by its entries | lighter by the visits |
| A record is given up | all back | lighter by the visits |
| A scope ends, or nobody can ask for its record any more | the record's come back | as before |

**A success whose record is given up is searched** from its own decisions and fuel, and so are the later ones of its scope. Scopes further in try again if there is work left.

**If the work ends before the keys are known,** every key is taken for one of the second tree. CA24N proves that this is right. So one theorem serves both cases, and no second product is needed.

**Without work nothing is begun.** So the product then takes the search's time, within the measurement's range.

**It serves pairs, as CA27M's does.** It is no client that goes on at each pair, as CA28M's is.

## 3. The contract

| Statement | Name |
| --- | --- |
| Without the notes: the pairs in order, with decisions and spare fuel, and the status | `limited-means`, `limited-traced` |
| Both accounts are kept at every point, and at the end no record is alive | `both-kept` |
| Entries at one time are at most the places, those of an abandoned record included | `entries-bounded` |
| All visits of a call are at most the budget, and so are those before the first pair | `work-bounded`, `first-bounded` |
| A record is the whole landed one, at one place for each entry and one unit for each node visited, or nothing | `make-bought` |
| If both accounts are large enough it is made | `finished` |

All hold for all inputs. Only `finished` has premises, and they are what it says.

**The bounds are about entries and visits.** They are no bound on bytes or on time. Not in them are comparisons of keys, the search itself, and reading a record.

## 4. Measurements

Medians of seven interleaved rounds after a warm-up, 159 requests, every output compared with the account. One run repeats a request 2 to 20 times. The start of the program, 3.2 ms, is taken off. `recorded/` has ranges, allocation and all samples.

**The first pair,** ms for one request:

| Trees | Search | CA27M | CA28M | Both, enough | One visit too few | Half the work | A tenth | No work |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `nested 40` | 0.1 | 0.5 | 0.1 | 0.5 | 0.5 | 0.5 | 0.5 | 0.1 |
| `loose 40` | <0.1 | 6.1 | <0.1 | 6.9 | 6.9 | 5.0 | 0.4 | <0.1 |
| `captured 40` | <0.1 | 4.2 | <0.1 | 5.1 | 5.1 | 5.1 | 0.5 | <0.1 |
| `triangle 60` | 0.2 | 19 | 0.1 | 23 | 9.5 | 4.7 | 1.2 | 0.2 |
| `common-last 5` | <0.1 | 0.4 | <0.1 | 0.4 | 0.3 | 0.2 | <0.1 | <0.1 |

- **CA28M's client is quick here because it searches the first success** and prepares nothing for it. This product needs the keys before it goes into the first tree.
- **The search alone takes longest where there is no pair at all:** `y` and `z` need 3.6 and 8.5 ms to say so, and 0.2 and 1.8 with records.

**What was taken,** from the account (`recorded/paid.txt`):

| Trees | Limits | Most entries | Visits | Before the first pair | Records | Given up | Visits for nothing |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `nested 40` | enough | 6,880 | 15,155 | 1,310 | 40 | 0 | 0 |
| | half the places | 3,440 | 10,313 | 1,310 | 13 | 27 | 2,688 |
| | half the work | 3,414 | 7,577 | 1,310 | 12 | 1 | 52 |
| | no place | 0 | 2,415 | 699 | 0 | 40 | 1,760 |
| `loose 40` | enough | 861 | 3,442 | 3,442 | 1 | 0 | 0 |
| | one place too few | 860 | 3,442 | 3,442 | 0 | 1 | 1,721 |
| `captured 40` | 20 places | 20 | 3,821 | 1,764 | 19 | 21 | 1,112 |
| `z 5` | enough work, no place | 0 | 4,223 | 4,223 | 32 | 0 | 0 |

- **Too few places also cost work.** Each scope tries again until it finds an answer that has no place. With half the places in `nested 40`, 2,688 visits are for nothing. With half the work it's 52, since the first failure is the last.
- **Few places don't make the first pair come sooner,** few units of work do.

**Live memory** follows the entries as in CA27M. In `nested 80` it is 5.4 MB for 26,560 entries, 2.9 for half, and 0.5 without places or without work. The search needs 0.4.

**Counted in the compiled program,** the calls of `make` are the visits that the account charges, and one more for a record that ends for want of work. That call finds the empty account and looks at no node.

**Where the time goes in `triangle`:** no record is made, and 3,781 visits are for the keys. With one visit less no key is known, and the product is quicker (23 ms against 38). So most of the loss is the questions whether a key belongs to the second tree. CA29N is about those.

## 5. Controls

**Closed cases by `refl`,** results written by hand, with CA27M's two records of three and two entries. Together they need 5 places and 14 visits.

- **One place short, one visit short, both short** (`one-place-short`, `one-visit-short`, `both-short`).
- **A full parent** leaves no place for the inner record (`full-parent`).
- **Places come back and work doesn't** (`places-come-back`). With two places the outer record is given up. The inner one then fits exactly if there is work for both attempts.
- **An empty record needs no place and seven visits** (`free-of-places`, `not-of-work`).
- **An early release,** and the same without it (`given-back-early`, `kept-till-the-end`).
- **No keys, only the keys, a cut, and a decision of the caller.**

**Six refused files,** each with an accepted twin: `OnePlaceShort`, `OneVisitShort`, `GivenUpIsFree`, `EmptyIsFree`, `WorkComesBack`, `CutForgotten`.

**The compiled program** agreed with an account in Python on 70,916 requests, 31 of them with results written by hand. The account lists ways and joins them. It gets the nodes of a record from the ways, and the fate of each record from the list of successes, without a search. The limits asked for lie around what each request needs. One result that I had written by hand was wrong (6 visits for 5).

**Ten changed programs.** Nine are noticed:

| Wrong | Requests that differ |
| --- | ---: |
| a released record gives no places back | 48 |
| a record that is given up for want of a place keeps its places | 151 |
| the visits of a record that is given up can be spent again | 68 |
| the visits of a finished record can be spent again | 144 |
| the visits for the keys can be spent again | 1,055 |
| a failure costs nothing | 313 |
| after a record is given up, the search starts from the caller's decisions | 102 |
| a record is made with the caller's decisions only | 517 |
| a scope that isn't over is called so | 2,075 |

**The tenth changes nothing.** A record that ends for want of work may keep its places in the numbers, because nothing is begun any more. The proof still demands them back.

## 6. Limits

- **All or nothing.** In `loose` one place or one visit too few loses the whole gain, and 1,721 visits are for nothing.
- **First come, first served,** for places and for work.
- **The first pair waits for the keys.** The budget bounds that wait in visits. A visit took between 0.3 and 6 µs here, because each key is compared with those found before.
- **The balance is about the notes in the stream.** That the compiled program holds no more than they say is measured, not proved.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors.

## 7. Recommendation

1. **If the scoped product is offered with limits, offer both.** Places guard the memory, and work guards against empty records and a late first pair. They need separate numbers.
2. **Set places well above the need, and work by the wait that a caller accepts.** No default is good for all: a tenth of the work saves `triangle` and loses `loose`.
3. **For a quick first pair use a client that searches the first success,** as CA28M's does.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca29m/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes 1 to 8 minutes. `paid` needs no compiler.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca29m/roots.txt)`. Inventory: `agda/caf3/inventory/CA29M.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=b19ded70933e805712f383c5b68402905aaaf960 agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
