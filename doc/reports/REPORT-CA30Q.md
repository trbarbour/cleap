# Report: step CA30Q (the certified client, the asking client and the indexed witness in one mixed caller)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA30.md` (PR 1202), CA30Q · Trace [`doc/trace/CA30Q.md`](../trace/CA30Q.md) · Base `43291a8f7b0a0f64488527310a9c30797ddef2cf` · Sources [`agda/clients/CA30Q/`](../../agda/clients/CA30Q), [`agda/test/refused/CA30Q/`](../../agda/test/refused/CA30Q), [`agda/ca30q/`](../../agda/ca30q)

## 1. Answer

**Any of the three clients can serve a page of mixed questions without changing a reply.** Each reply is the ordinary search's in answers, order, multiplicity and status. That is proved for every offer, budget, fuel, earlier decisions and named path (`answer-exact`, `page-exact`). A search that ends is told as ended, also where every client refused the path (`stays-exhausted`).

**No client is the best for all questions:**

- **For a chain they are equally fast,** 5.6 to 6.2 ms against 141 for the search. The certified client has a theorem that one search is enough. The others find it out at run time.
- **For a draw that may be hidden,** CA29Q's client and CA30C's need one search, and the installed default needs two: 7 ms against 23.
- **For a computed number the indexed witness knows most and still loses.** It saves the second search, and its test costs more than that search: 146 ms against 115 and 123. The ordinary search alone needs 22.
- **For a dependent draw the fallback counts.** CA30C's client has none, so the desk searches again from the start: 30 ms. CA29Q's client and the installed default search only what they skipped: 15.

**Recommendation:** no change to what is installed. Use `CA19F.Certified` for chains, `CA19F.Client` for the rest, and keep the indexed witness as a study (section 7).

## 2. The caller

`CA30Q.Desk` has seven kinds of question, taken from landed steps, and answers a list of them. Each question brings its own decisions, budget, fuel and path. Four policies:

| Policy | First search | If the status isn't known |
| --- | --- | --- |
| certified | `CA19F.Certified` where the desk has the evidence. Otherwise the installed `CA19F.Client`, or after decisions the ordinary search, since that client takes none | it settles by itself |
| asking | CA29Q's client, which tries the path that always goes on | it settles by itself |
| indexed | CA30C's client with the path that the question names | the desk runs the ordinary search |
| ordinary | the ordinary search | is always known |

**A refused path is never a status.** `settle` looks at the second search only for `unknown`, and `settle-right` says that the result is exact. Beside each settled reply the desk can give the first one, where `unknown` stays (`first-reply`). All counts of unknown statuses here are from that.

## 3. Which client knows after one search

**The conditions are nested,** proved for every route: evidence for a chain gives CA29Q's path (landed, CA28O), and that path is a witness for CA30C (`asking-is-indexed`, `asking-knows`). Both steps are strict, by the closed cases `hidden-known` and `computed-known`.

Unknown after the first search, over a grid of small arguments, budgets and fuels. In brackets: how many of those searches **end**, so that "cut" would be wrong.

| Question, nothing decided | Cases | Certified | Asking | Indexed | Indexed, best named path |
| --- | ---: | ---: | ---: | ---: | ---: |
| `change`, a chain | 1,032 | 0 | 0 | 0 | 0 |
| `weighed`, a computed number | 558 | 70 (0) | 70 (0) | 0 | 0 |
| `bundle`, a dependent draw | 809 | 152 (52) | 138 (52) | 138 (52) | 96 (52) |
| `crossed`, two draws that exclude each other | 107 | 28 (18) | 28 (18) | 28 (18) | 28 (18) |
| `kept-and-read`, a draw that may be hidden | 460 | 42 (0) | 0 | 0 | 0 |
| `kept-only`, the same | 460 | 140 (0) | 0 | 0 | 0 |
| `area`, no package | 669 | 0 | 0 | 0 | 0 |

- **After decisions** (14,496 more cases) the certified policy always knows, because it runs the ordinary search for all but chains. The asking client doesn't know in 301 cases, the indexed one in 253, and in 30 with the best path. 16 of the searches end, all for `bundle`.
- **"Best named path"** is the best of the default and all paths that say no to one key. It needs a caller who knows which one.
- **In all, 432, 236, 166 and 124 are unknown, and 70 of each are searches that end.** No path can settle those, since nothing is left beyond the fuel.

## 4. What each client asks of its caller

| | Certified | Asking | Indexed |
| --- | --- | --- | --- |
| Per query | one term for the chain | nothing | nothing with the default path. For some dependent draws a path, by the keys' names |
| Per argument | one term, `a-numeral t refl` | nothing | nothing |
| Questions of the desk with evidence | 1 of 7 | not needed | not needed |
| To know beforehand that one search is enough | the evidence itself | the same evidence | a proof about the query's functions. For `weighed` that is CA29S's `Weighed`, 218 lines |
| If the claim is wrong | Agda refuses it (`NoEvidence`) | nothing can be claimed | a wrong path is refused at run time and costs the test |
| Second search | the client's own, from its report | the same | the caller's, from the start |

A witness that isn't one is harmless: the status stays unknown (`UnnamedPath`, `must-be-named`).

## 5. Times

Medians in ms of seven interleaved rounds after a warm-up, each request a process of its own, start included (3.2 ms). "First" is the reply that may stay unknown (**u**). The difference to "settled" is the fallback.

| Question | Search | Certified, first | settled | Asking, first | settled | Indexed, first | settled |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| chain, long, cut | 141 | 5.6 | 5.5 | 5.6 | 5.6 | 6.1 | 6.2 |
| chain, some answers, cut | 8.0 | 6.7 | 6.6 | 6.1 | 6.1 | 6.1 | 6.3 |
| chain, enough fuel | 13 | 3.2 | 3.3 | 3.2 | 3.2 | 3.2 | 3.2 |
| chain, 30 of 60 decisions made | 5.0 | 3.8 | 3.8 | 3.8 | 3.8 | 3.8 | 3.8 |
| computed, up to 40, cut | **4.5** | 9.1 **u** | 9.6 | 9.8 **u** | 10 | 11 | 11 |
| computed, up to 120, cut | **22** | 102 **u** | 115 | 113 **u** | 123 | 146 | 147 |
| may be hidden, cut | 25 | 6.3 **u** | 23 | 6.7 | 6.8 | 7.3 | 7.5 |
| dependent, **ends** | 29 | 3.9 **u** | 15 | 4.0 **u** | 15 | 3.9 **u** | 30 |
| dependent, some answers, **ends** | 31 | 58 **u** | 67 | 58 **u** | 68 | 59 **u** | 84 |
| dependent, cut | 8.6 | 4.0 **u** | 6.6 | 3.8 **u** | 6.8 | 3.8 **u** | 8.7 |
| dependent, cut, a path must be named | 252 | 7.1 **u** | 231 | 8.1 **u** | 232 | 9.2 **u** | 254 |
| the same with the path named | 257 | 13 **u** | 235 | 13 **u** | 235 | 15 | 15 |
| no package | 51 | 51 | 50 | 50 | 51 | 51 | 51 |
| **a page with all but the unnamed one** | 541 | | 225 | | 231 | | 313 |

- **Without a named path the indexed client is nowhere faster than CA29Q's,** beyond the spread of the samples.
- **A named path saves most where it fits:** 15 ms for 235. The caller must know at which key the path has to say no.
- **The second search is the cost for a dependent draw without answers.** The first reply takes 1 to 6 ms beyond the start, and the search after it up to 245.
- **In three lines pruning is slower than the plain search,** also where nothing is unknown: both of `weighed`, and `bundle` with many answers. That is the pruned search itself. No certificate or witness changes it.

**Memory:** the indexed client keeps 15.4 MB live for `computed, up to 120`, where the others keep 0.57 and the search 0.27. In all other lines all clients are below 2 MB. For the page: 3.0, 2.6, 15.5 and 1.1.

**What is counted** (GHC's own counts): the ordinary search is entered in the first reply only if there is no package. In the settled reply it is entered exactly if the first status was unknown. For `dependent, some answers`, CA29Q's client and the default enter it 33,735 times, and the desk behind CA30C's 40,755, as many as the search alone. For `dependent, ends` all three enter it equally often, and the first two allocate 16 MB instead of 102.

## 6. Controls

- **Closed cases by `refl`,** written by hand (`Controls`): a chain, two refused searches that end, the same cut by one unit less, a computed number, a hidden draw, a path that must be named, the same after a decision, no package, and two pages. `hasty-is-wrong` shows the desk that takes unknown for cut.
- **Three refused files,** each with an accepted twin: `RefusedIsCut`, `NoEvidence`, `UnnamedPath`.
- **The compiled program** agreed with an account in Python on 156,306 requests, 103,076 of them after decisions, and on 300 random pages with each policy. The account has the reference searches of CA28O, CA29S and CA29Q and CA30C's test of a path. It refuses to go on if a client accepts a path whose search ends.
- **Five wrong desks,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| a refused path is taken for cut | 279 |
| the second search forgets the decisions | 46 |
| the installed client is asked although decisions were made | 17,441 |
| the named path isn't used (only the first reply shows it) | 624 |
| the page has the status of its first reply | 420 |

## 7. Recommendation

1. **Keep the installed offer as it is:** `CA19F.Client` by default, `CA19F.Certified` by name for chains. A caller of chains writes one line for each and gets a theorem and the best time.
2. **Don't install the indexed witness.** With the default path it never beats CA29Q's client in this caller, and it costs time and memory for computed numbers. Its use is the caller who knows a path.
3. **If it is ever wanted, repair two things first:** let it settle from its own report as CA29Q's client does, and make the test cheaper than the search that it saves.
4. **Never pass on `unknown` as "cut".** 70 of the 166 unknown statuses in section 3 (indexed, nothing decided) belong to searches that end.
5. **CA29Q's client stays the study that it is.** Its gain over the certified policy here is the hidden draw, and earlier decisions without evidence.

Nothing is installed by this step.

## 8. Limits

- **One caller, made from the study's own queries.** How often each kind of question comes up in real use isn't known, and the page's time depends on it.
- **Nesting is about what each client knows by its path.** That the certified policy always knows after decisions comes from the ordinary search.
- **Times and memory are measured, not proved,** on one host with one build: Agda 2.8.0.2 of the study's pin with its GHC, Agda's own flags. No request was stopped or left out. Runs near 3.2 ms say only that the work is small.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca30q/run.py check'`, and `fault`, `memory`, `measure 7 raw.csv`. Each takes 1 to 5 minutes. `agda/ca30q/recorded/` has counts, ranges, allocation and all samples.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca30q/roots.txt)`. Inventory: `agda/caf3/inventory/CA30Q.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=43291a8f7b0a0f64488527310a9c30797ddef2cf agda/scripts/check.sh`. CI runs all of it.
- Trusted: Agda and GHC of the pin, and the driver's one postulate for input and output.
