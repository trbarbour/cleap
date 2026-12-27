# Report: step CA25C (one report for the quick and the final question)

26 December 2026 · Claude for Timothy Barbour · Brief [CA25C](https://github.com/trbarbour/cleap/pull/927) · Builds on [CA23Q](REPORT-CA23Q.md) · Trace [`doc/trace/CA25C.md`](../trace/CA25C.md) · Base `a5558f9c` · Sources [`agda/clients/CA25C/`](../../agda/clients/CA25C), [`agda/test/refused/CA25C/`](../../agda/test/refused/CA25C), [`agda/ca25c/`](../../agda/ca25c)

## 1. Answer

**One report is enough for any number of questions about a query.** A user opens a handle, asks quickly, and settles later if that is needed. The answers, the verdict with its reason and the settled outcome are those of CA23Q asked anew for each question, in every order. That is a theorem.

**A handle can't be used for something else.** The query, its supply and arguments, the budget, the fuel, the indexes and the evidence are in its type. Agda refuses a handle for other inputs.

**It saves one whole search for each further question.** For a payment with 1,375 skipped subtrees, median of seven rounds:

| Requests | One handle | CA23Q asked for each |
| --- | ---: | ---: |
| Quick, then final; the first status is known | 76 ms, 156 MB allocated | 146 ms, 311 MB |
| Quick, then final; the status must be settled | 429 ms, 213 MB | 498 ms, 370 MB |
| Final, quick, final, quick; must be settled | 428 ms, 213 MB | 994 ms, 739 MB |

A single question costs the same with a handle as without one.

It is a study in the verified core. CA23Q and everything else that landed are unchanged.

## 2. What the handle is

`Handle k m x v o s γ` has two fields: the results, and a proof that they are what these inputs give. The results are the answers and what is known of the status, neither of them computed yet. `Decided` is either a known status, or the reason why it isn't known together with the settled status for later.

- **The first question makes the report.** Every later one reads it.
- **The settling is done at most once**, and only if somebody asks for the final outcome.
- **The verdict doesn't change by settling.** Asked again after the final outcome, it still says "unknown: too little fuel". This is what CA23Q says.
- **Without a package** the ordinary search takes the place of the report, and is made once.

The constructor is public. Whoever packs other results must give the proof, and `refl` doesn't pass for wrong ones (`OtherQuery`).

## 3. What a stale report would do

`Controls`, for CA19F's `wider`:

| Used for | Instead of | What it would say | Right |
| --- | --- | --- | --- |
| Fuel 6 | A report for fuel 5 | cut | exhausted |
| Paying 4 | A report for paying 9 | no answers | three answers |
| Budget 0 | A report for budget 99 | unknown | cut |
| The sum's keys as evidence | One with no evidence | unknown: no evidence | exhausted |

The first two are wrong outcomes. In the other two the settled outcome would still be right, and the verdict wouldn't be this query's.

## 4. What is proved

For every offer, supply and environment, all budgets, fuels, indexes and kinds of evidence, and **every handle** of the type:

| Statement | Name in `Right` |
| --- | --- |
| The quick reply is CA23Q's, with its reason | `same-quick` |
| The final outcome is CA23Q's | `same-final` |
| **Any list of requests gets the replies of separate calls** | `same-replies` |
| So all are right for the ordinary search | `answers-kept`, `verdict-kept`, `outcome-kept` |
| Two handles for the same inputs keep the same results | `any-handle` |

## 5. The work

GHC's counters (`-fhpc`), a process for each line. "Partly refuted" is `wider 40 20 40 20` at fuel 60, "large frontier" `wider 100 20 100 50` at fuel 150. The evidence is all draws, and in the first three queries the status must be settled. Below, `n` stands for the number of requests.

| Query | Skipped | Handle: reports, pruned nodes, settling nodes | Asked anew, quick then final |
| --- | ---: | --- | --- |
| Partly refuted | 250 | 1, 1,254, 10,630 | 2, 2,508, 10,630 |
| Large frontier | 1,375 | 1, 6,879, 141,325 | 2, 13,758, 141,325 |
| Refuted at once | 1 | 1, 1, 11,151 | 2, 2, 11,151 |
| Nothing skipped | 0 | 1, 4, none | 2, 8, none |
| No package | 0 | none, none, 59,902 for the search | none, none, 119,804 |

For all eight queries, both kinds of evidence and six orders the runner demands: **one report, one test of the evidence, and one settling if the outcome is asked for**, whatever the order. Asked anew there are `n` reports and a settling for each final request.

**Where it matters little.** Settling can be most of the time. Then a handle saves only the search before it: 429 ms instead of 498. If the query is refuted at once, there is nearly nothing to save for quick-then-final (11.3 and 11.5 ms). A small query shows only the start of the program, about 3.1 ms, which is in all the times.

**Without a package it saves half** of quick-then-final: 60 ms instead of 115.

## 6. The memory of the frontier

**A handle can keep the whole frontier alive, and the first version did.** Most bytes alive at once, large frontier, all draws:

| Requests | One handle | Two values (the first version) | Asked anew |
| --- | ---: | ---: | ---: |
| Quick, then final | 1.07 MB | 1.07 MB | 1.07 MB |
| Final first | **1.07 MB** | **16.02 MB** | 1.07 MB |

The first version kept the verdict and the settled status as two values, each found from the report. If the final question came first, the verdict that nobody had asked for yet still referred to all 1,375 subtrees, while the settling unfolded them.

**Sharing in the source wasn't enough.** I then computed the settled status from the verdict, so that settling would make the verdict first. The measurement didn't change: still 16.02 MB. In the Haskell that Agda writes, the verdict was shared. My explanation, which I haven't checked in GHC's own output, is that GHC copied it, because it only looks at values that are shared already. With one value for both there is nothing to copy, and the memory is that of separate calls.

The first version is still in the program as a control. Its answers and counts are the same, so only the memory tells them apart.

**Between the two questions** a handle whose status isn't settled has to keep the subtrees. After the quick reply they aren't unfolded, and it adds nothing measurable here.

## 7. What was checked

- **Outputs before counts.** 8,640 queries, three kinds of evidence, four orders and three ways: 311,040 lines with 855,360 replies agree with CA23Q's account in Python, which has a search of its own. Eight malformed lines are refused.
- **Times.** 240 lines, one warm-up and seven rounds, forwards and backwards in turn, every output compared, none stopped. Normal optimisation. Nothing else ran beside the rounds. Raw samples in `raw.csv`, medians and ranges in `measured.txt`.
- **Live memory** in a run of its own, with GHC's copying collector looking after each 256 kB.
- **Three refused files**, each with an accepted twin: `StaleFuel`, `StaleBudget`, `OtherQuery`.

## 8. Limits

- **The equality of the replies is proved. That the report is made once is counted**, for eight queries. Agda's theorems don't speak of sharing.
- **The memory depends on this GHC and its optimiser.** Section 6 shows that a harmless looking change can lose it. The control and the live column are there to notice that.
- **One query, one fuel.** A report isn't used again for more fuel.
- **CA19F's programs only**, and payments with draws of the form `upTo`.

## 9. Recommendation

1. **If the interface for users is revised, offer a handle beside the two functions**, for users who ask quickly first and settle later.
2. **Give it one value for the status**, and not two.

Adoption is Tim's decision. This step needs none in order to land.

## 10. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca25c/run.py check'`, about six minutes.
- The same with `measure 7 <raw.csv>` on an idle machine, about seven minutes.
- `agda/caf2/run.sh roots $(cat agda/ca25c/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base a5558f9c4fc1f028983c2952829f9404ea8a0f84`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Trusted: Agda, GHC, its counters, and the account in Python.
