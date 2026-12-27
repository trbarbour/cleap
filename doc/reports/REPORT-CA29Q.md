# Report: step CA29Q (the typed chain client beside both installed clients)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA29.md` (PR 1148), CA29Q · Trace [`doc/trace/CA29Q.md`](../trace/CA29Q.md) · Base `49c4b2cda1e87a60350721feee195a0e01d9600d` · Sources [`agda/clients/CA29Q/`](../../agda/clients/CA29Q), [`agda/test/refused/CA29Q/`](../../agda/test/refused/CA29Q), [`agda/ca29q/`](../../agda/ca29q)

## 1. Answer

**A query doesn't need a certificate to get the gain of CA28O's typed chain.** A client with the names and types of the installed ones can look for the certificate itself. It is right for every offer, budget and fuel, and after any decisions. For chains it gives the same outcome in the same time as the typed client.

**So I propose that client, and not the typed one, for an offer by name** (`agda/clients/CA29Q/Proposal.agda`). Nothing is installed. Whether to offer it is Tim's decision (section 7).

**All clients give the ordinary search's outcome.** They differ in what they know after one search, and so in time. ms for a process, the start (3.2) included:

| Request | Typed chain | Proposal | Improved | Client | Ordinary search |
| --- | ---: | ---: | ---: | ---: | ---: |
| Long chain, nothing pays, cut | 6.2 | 6.3 | **492** | **491** | 685 |
| Shorter chain, nothing pays, cut | 3.2 | 3.7 | 8.6 | 8.6 | 10.3 |
| The same with some answers, cut | 6.1 | 6.1 | 9.1 | 9.5 | 10.5 |
| The same with enough fuel | 6.2 | 6.1 | 6.1 | 6.2 | 13.8 |
| A reply after each of 40 decisions | 19 | 22 | **637** | **637** | 921 |
| A dependent draw | not allowed | 4.5 | 4.5 | 4.5 | 5.6 |
| No package (`area`) | 271 | 265 | 265 | 267 | 265 |

"Improved" is `CA19F.Improved` and "Client" is `CA19F.Client`, both with a settled status. They have no function for decisions, so for the fifth row they got the numbers and the tree with the decisions taken, as the proposal does.

## 2. The four ways of a query

| Way | When | What the proposal does | The typed client |
| --- | --- | --- | --- |
| **Ordinary** | no package, or a target that isn't a known number | the ordinary search | the same, with a certificate that is empty |
| **Tried** | hints, and always going on asks for each key of the sum | one search. If the status stays open it is "cut" | the same, if the user has proved that the query is a chain |
| **Rejected** | hints, and that path misses a key | one search. If the status stays open, `ask-quick` says so and `ask` settles it with the ordinary search | can't be called |
| **Certified** | the user has a proof | not asked for | one search |

`way-of` tells the first three. A chain is never rejected (`chain-way`), so for chains "tried" and "certified" are one.

**How often the status stays open after one search,** over the test requests:

| Query | Requests | Rejected | Open: Client | Improved | Proposal |
| --- | ---: | ---: | ---: | ---: | ---: |
| `change` | 3,440 | 0 | 477 | 477 | **0** |
| `wider`, a draw that nothing uses | 3,416 | 0 | 891 | 312 | **0** |
| `bundle`, a dependent draw | 1,584 | 1,404 | 307 | 307 | 286 |
| The three after decisions | 17,820 | 1,200 | 1,854 | 1,550 | **229**, all `bundle` |

- **"Cut" would be wrong for a rejected path.** In 162 of the 286 the search ends.
- **A decision can make a rejected path good** (`now-good`): with the first draw of `bundle` decided for a value, a chain is left.
- **`area` and a drawn target have no hints.** All clients then do the ordinary search, once.

## 3. What is proved

For every offer, supply, arguments, budget `k`, fuel `m` and decisions `δ`, without a premise:

| Statement | Name |
| --- | --- |
| `ask` is the ordinary search: pairs in order, how often each comes, status | `outcome-right` |
| `ask-after` is the ordinary search after `δ` | `outcome-after` |
| `ask-quick` has the same pairs, and a status that it tells is right | `answers-right`, `told-right`; `answers-after`, `told-after` |
| It tells every status that Improved or Client tells | `keeps-improved`, `keeps-client` |

For a chain, with CA27B's certificate:

| Statement | Name |
| --- | --- |
| The typed client, Client, Improved and the proposal have one outcome | `as-client`, `as-improved`, `as-proposal` |
| The typed client and the proposal agree after any decisions | `as-proposal-after` |
| The path is good after any decisions, and so the status is always known | `chain-good`, `chain-known` |

For decisions that come one by one: taking one more is the same as taking all from the start, if its key isn't decided yet (`step-right`). The refused file `OtherSide` shows why that is needed.

**Order, multiplicity and status** are in these equations, since an outcome is the list and the status.

## 4. The certificate at run time

**The compiled program never looks at a certificate.** Three separate checks:

- **The generated code.** `ask-certified-after` gets the certificate as its last argument, and its body doesn't mention it. Agda doesn't erase the argument by itself. It is passed on, as a value that isn't computed.
- **Counts.** GHC's counter shows no call of `chain-after`, which makes the certificate, in all of the counted requests.
- **A certificate that crashes.** In a copy the certificate is a postulate, which stops a compiled program when it is looked at. All 14 requests still give the right output. In a second copy the program looks at it first, and all 14 stop.

**The proposal has no certificate to erase.** It looks along the path at run time, once, and only if the status is open. In the long chain that isn't measurable: 6.3 ms against 5.7 for Improved's open answer, with ranges that overlap.

## 5. Decisions one after the other

A user who fixes choices step by step asks again after each one. The numbers and the tree can be copied from the start each time, or only for the new decision. ms for all replies of a session:

| Session | Typed, from the start | Proposal, from the start | Proposal, one more | Client, one more, settled | Ordinary search |
| --- | ---: | ---: | ---: | ---: | ---: |
| 5 decisions, nothing pays | 5.1 | 5.6 | 5.5 | 17.4 | 24.0 |
| 20 decisions, nothing pays | 7.9 | 8.6 | 8.1 | 52.6 | 62.7 |
| 20 decisions, answers | 30.2 | 30.8 | 29.9 | 46.6 | 67.7 |
| 40 decisions, long chain | 19.2 | 22.2 | 15.8 | 637 | 921 |
| 5 decisions, no package | 15.6 | 16.2 | 15.4 | 15.2 | 15.6 |

- **Copying from the start is good enough.** It visits hardly more nodes: 69,440 against 68,660 for 40 decisions. What is left of the numbers is copied either way, and what a decision removed isn't visited again.
- **One more at a time saves 29%** in the longest session, 6 ms for 40 replies. The likely reason is that each key is looked up among all decisions so far. A user can have that without a new function, from `taken` and `taken-tree`, with the law `step-right`.
- **The ordinary search needs no copy,** and still is the slowest where hints exist.
- **The tree isn't copied for a query with hints:** no node of it in any counted session, also where the status is settled.
- **With nothing decided the proposal copies nothing.** CA28O's `ask-chain-after` copies the numbers even then (9,452 nodes in the long chain). That took no measurable time.

**Live memory** is at most 0.5 MB for each request, and 0.2 for the sessions with hints. The ordinary search keeps its tree for a session, up to 32 MB.

## 6. Controls

**Closed cases by `refl`,** results written by hand (`Controls`): below the price and at it, a rejected path, an offer without a package, a drawn target, a decision for a value, a decision to go on, and a path that a decision makes good.

**Four refused files,** each with an accepted twin: `RefusedIsCut`, `InstalledTells`, `OtherSide`, `OrderForgotten`.

**The compiled program** agreed with an account in Python on 251,540 requests. 138,146 are after decisions, and 27,648 are sessions. The pruned search is CA18B's account. The ordinary search is found in two ways: by that account, and by running the query again for each choice. The second way also covers `area` and the drawn target.

**Eight wrong programs,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| a rejected path is believed | 949 |
| a good path isn't used | 3,779 |
| a good path means that the search ends | 6,734 |
| an open status is told as "cut" and not settled | 194 |
| a rejected path is called "no hints" | 174 |
| the decisions stay out of the numbers | 64,426 |
| the decisions stay out of the tree | 23,496 |
| the search without hints gets one unit of fuel less | 1,840 |

**Limits**

- **The path tried is one path.** A query whose sum has all keys on another path is rejected, though one search could settle it. CA28O's `ask-certified` still serves such a query.
- **`bundle` gets no gain** as long as its first draw is open.
- **Without hints the pairs may cost the ordinary search,** as with every client.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Differences under 1 ms are within the ranges.

## 7. The proposal

**One module beside `CA19F.Client` and `CA19F.Improved`,** for example `CA19F.OneSearch`, with four functions:

| Function | Is |
| --- | --- |
| `ask-quick k m o s γ`, `ask k m o s γ` | as in the installed clients, names and types included, so a user changes the import |
| `ask-quick-after k m δ o s γ`, `ask-after k m δ o s γ` | the same after the decisions `δ`. The installed clients have nothing for this |

**My recommendation is to offer it by name and to leave the default as it is.**

- **For it:** no new type and no certificate for the user. It never knows less than an installed client. The gain was up to a factor of 78 here, where a budget is too small and nothing or little pays.
- **Against it:** a third client to keep. Where the evidence already knows the status it gains nothing.
- **Not proposed:** the typed client by name. It takes a proof from the user and gives nothing that the proposal doesn't give for a chain. Its theorems are what makes the proposal's status right.
- **If it is adopted,** the module moves with its proofs, and imports CA28O's `Way` and `Preset`. No landed file changes.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca29q/run.py check'`, and `measure 7 raw.csv`, `memory`, `fault`, `erased`. Each takes 3 to 6 minutes, most of it for compiling.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca29q/roots.txt)`. Inventory: `agda/caf3/inventory/CA29Q.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=49c4b2cda1e87a60350721feee195a0e01d9600d agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, and the driver's one postulate for input and output. The copy of section 4 has one more postulate on purpose, and is thrown away.
