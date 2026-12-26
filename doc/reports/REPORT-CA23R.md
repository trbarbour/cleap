# Report: step CA23R (going on from a product, whatever is known of its trees)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA23.md`](../TASK-AGDA-CA23.md), CA23R · Trace [`doc/trace/CA23R.md`](../trace/CA23R.md) · Base `1a3e0bd6cbe0023c9643edd2017d1b1e7b539e9e`, the first `main` with CA22J, K and N (PRs 782, 800, 842) · Sources [`agda/clients/CA23R/`](../../agda/clients/CA23R), [`agda/test/refused/CA23R/`](../../agda/test/refused/CA23R), [`agda/ca23r/`](../../agda/ca23r)

## 1. Answer

**One client now joins the three steps.** It searches two trees and starts a third search below every pair. CA22N's verdict on the source decides first. After a no it can check the two trees, once or at each success of the first tree, or simply search. All these routes give the same stream: the answers of the ordinary search in its order, and its status at the end (`joined-right`). This holds for every translated term, every continuation, all fuel and all decisions of the caller.

**Every pair starts its third search from its true state.** Its decisions and its remaining fuel are those that the ordinary search has at that place, on every route (`states-right`).

**No route delays the first answer.** The first success of the first tree is always served by the ordinary search. A record and a check are made only when a second success comes. The first answer took about 10 µs on every route. With the check made at the start it took 10 ms.

| `loose 40`, a coin below every pair | first answer, ms | first 2,000, ms | all 70,602, ms |
| --- | ---: | ---: | ---: |
| search as an outcome | 225 | 214 | 288 |
| search as a stream | 0.006 | 4.9 | 255 |
| CA22J's product as a stream | 0.007 | 5.9 | 65 |
| this client, the source says yes | 0.009 | 7.3 | 71 |
| the source isn't asked, one check | 0.009 | 13 | 67 |
| the source isn't asked, a check at each success | 0.009 | 11 | 82 |
| one check, made before the first answer | 10 | 12 | 68 |

## 2. How it is built

**One engine, one question.** `Serve.serving` goes through the successes of the first tree. For each it asks `allow`, a function of what that success has decided. A yes takes the record of the second tree, and a no searches that tree again. The theorem `serving-right` asks for one thing: where `allow` says yes, the keys of the second tree are decided as the caller had them.

| Route | `allow` | Why it may |
| --- | --- | --- |
| the source says yes | always | CA21N's certificate (`parted`), CA22N's `fields-separate` |
| `one-check` | the same answer for all | CA22K's `settled-sound`, `settled-harmless`, `trimmed-harmless` |
| `each-time` | reads the decisions of this success | CA22K's `clear-sound` |
| `no-check` | never | nothing is claimed |

**The first success needs no permission,** since no record serves it.

**Any client can go on.** `Going` gets the fuel left, the decisions, both values, the status so far and what comes next. Two are given: `tracing` hands out each pair with its state, and `going-on` searches a third tree.

**The status runs along.** It is passed from pair to pair, so a cut in the second tree or in a third search reaches the end, also when it lies on a way without an answer.

## 3. The contract

| Statement | Name |
| --- | --- |
| The engine is the search of the pair, for every client and permission that keeps its promise | `serving-right`, `at-once-right` |
| Two trees without a common key | `apart-right` |
| Any two trees, with any of the three checks. No premise | `unknown-right`, `unknown-search`, `unknown-states` |
| The client by verdict | `routed-right` |
| The states of the pairs are CA13I's traces, above the caller's decisions | `states-right` |
| The third search from there is the search of the whole program | `joined-right`, `joined-search` |

**These are equalities of streams.** So the first k answers agree too, and nothing is claimed about a status that hasn't been reached.

**The environment premises stay in sight.** `states-right` and `joined-right` ask for `Tr`, `Own`, `Holds` and `Foreign-to`, as CA22N does: the term's translation, disjoint regions, where each argument's keys lie, and that the program's own region is another one. A caller who can't prove them uses `unknown`, which has no premise.

## 4. Measurements

Medians of seven interleaved rounds after a warm-up, in ms for one request. Runs repeat short requests, and a run includes about 4 ms for the program's start. Ranges, allocation and every sample are in `recorded/`.

**All answers.** The columns "one check" and "each time" ask the source first, except where marked.

| Query and third search | Fuel | Search, stream | CA22J | No check | One check | Each time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `loose 40`, cheap: yes | 200 | 255 | 65 | 71 | 59 | 62 |
| `loose 40`, cheap: yes, cut | 30 | 11.2 | 6.6 | 7.9 | 6.9 | 6.9 |
| `loose 10`, dear: yes | 80 | 25 | 22 | 18 | 21 | 19 |
| `wide 4`, two arguments, cheap: yes | 60 | 0.97 | 0.67 | 0.81 | 1.12 (source not asked) | 0.77 (source not asked) |
| `wide 4`, one argument, cheap: no | 60 | 0.42 | – | 0.47 | 0.47 | 0.49 |
| `captured 40`, cheap: no | 200 | 177 | – | 144 | 144 | 245 |
| `captured 40`, the shared draw decided: no | 200 | 11.3 | – | 11.1 | 3.3 | 6.8 |
| `triangle 60`, cheap: no | 200 | 21 | – | 20 | 21 | 57 |

- **After a yes the three routes run the same code,** so differences between them are noise. They show how far to trust a single figure: about a tenth to a fifth.
- **A dear third search hides the gain.** It is done for every pair on every route, and it is most of the work. The ranges overlap, so no gain is shown there.
- **One check helped where the source had to say no.** In `captured` both fields read one draw of the caller. If the caller has decided that draw, the check finds it out, and the client is three times as fast as the search.
- **One check cost nothing here when it failed,** because the first key that it looked at was the shared one. A shared key that is found last costs a whole comparison. On `loose 12` a whole comparison is about 13,000 comparisons of key bits, against 67,000 for the product itself.
- **A check at each success cost most where it never said yes:** 245 ms against 144 for `captured`, and 57 against 20 for `triangle`.
- **The first answer** took between 6 and 60 µs on all streams, most of it the program's start divided by the repetitions. The check at the start took 1.1 to 10 ms there.
- **Memory.** The search as an outcome holds 12.6 MB for `loose 40`, the stream of the whole tree 5.7, and every product here less than 1.
- **The client allocates more than the search,** 98 MB against 44, because the state of a pair is put together from two parts.

**Counted in the compiled program** (`count.txt`). For the first answer no route makes a record, a check or a second success's search. For all answers of `loose 12` the second tree is gone through once for the first success and once for the record, 181 nodes each.

## 5. Controls

**Closed cases by `refl`** with results written by hand, on every route: pairs with unequal fuel left, a third search that reads the keys of both numbers again, cuts from ways without an answer, and the state of each pair.

**The smallest case that separates the routes.** `late-key` decides the shared key only on its second success. The permission is needed there, and `permission-needed` refutes a client that doesn't ask. Its first two pairs are right all the same (`first-two-right`), so a test of first answers alone wouldn't notice.

**Wrong ways to go on are refuted:** the limit of the whole for each third search (`fuel-needed`), the caller's decisions alone (`decisions-needed`), and a forgotten cut (`status-needed`).

**Four wrong programs are all noticed,** by 1,240, 1,312, 446 and 550 requests: the same three, and a record that is used whatever the source and the checks say.

**Four refused files,** each with an accepted twin: `OriginalBudget`, `PairForgotten`, `PermissionUnasked`, `SameArgument`. In the last one a caller passes one draw to both open arguments and claims two.

**The compiled programs** agreed with an account in Python on 17,546 requests, 17 of them with results written by hand. 5,000 or so of these print the fuel and the decision bits of every pair, for every route.

## 6. Limits

- **The record is made with the whole limit,** though a second success may have little fuel left. What it reads is bounded by the limit, not by what is needed.
- **The checks have no budget of their own.** CA23K gives one. It isn't in `main` at this base, so it isn't used here. Its finding can take the place of `settled` as another `allow`.
- **From the second success on, all rows of the record are made at once.** CA22J's stream makes them one by one. A client that stops soon after the first success pays for that: 7 ms against 5.9 for 2,000 answers.
- **Fields are numbers** in the client by verdict, as in CA22N. `unknown` works for any two trees.
- **The evidence for open arguments is written by hand,** as in CA22N.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Use this client as the one way to go on from a pair.** Whoever adds another source of independence proves one promise about `allow` and nothing about fuel, order or status.
2. **Ask the source, then make one check.** It was never clearly slower than the search, and it found the case that the source can't see.
3. **Don't check at each success by default.** It is right, but it cost up to three times the search where it never said yes.
4. **Keep the first success free of any preparation.** It costs nothing later, and it keeps first answers as fast as a plain stream.
5. **Give the check CA23K's budget** once both are in `main`.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca23r/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes four to seven minutes, most of it for compiling.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca23r/roots.txt)`. Inventory: `agda/caf3/inventory/CA23R.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=1a3e0bd6cbe0023c9643edd2017d1b1e7b539e9e agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
