# Report: step CA33P (a fixed test set for the capped client, and one rule for its credit)

29 December 2026 · Claude for Timothy Barbour · Brief CA33P in [`doc/TASK-AGDA-CA33.md`](https://github.com/trbarbour/cleap/pull/1378) (PR 1378) · Follows [CA32Q](REPORT-CA32Q.md) · Trace [`doc/trace/CA33P.md`](../trace/CA33P.md) · Base `5a3df3da` · Sources [`agda/clients/CA33P/`](../../agda/clients/CA33P), [`agda/test/refused/CA33P/`](../../agda/test/refused/CA33P), [`agda/ca33p/`](../../agda/ca33p)

## 1. Answer

**The rule doesn't beat a fixed credit of 200,000.** I drew 63 questions before measuring anything, chose the rule on 21 of them, and ran the other 42 once. The time of each client divided by that of the same client without a hunt, over the 42:

| | Credit 1,000 | Credit 200,000 | The rule | Ordinary search | Installed client |
| --- | --- | --- | --- | --- | --- |
| Geometric mean | 1.00 | 0.85 | **0.84** | 0.89 | 0.90 |
| Largest ratio | 1.18 | 1.85 | 1.34 | 37.7 | **1.06** |
| Most ms lost, noise included | 12.2 | 12.2 | 16.5 | 266.3 | **3.9** |
| Clearly faster, clearly slower | 0, 0 | 9, 11 | 7, 6 | 9, 9 | 6, **0** |

"Clearly" means that every sample of one is below every sample of the other.

**On the tuning questions the rule had looked much better:** 0.85, where 200,000 had 1.01. On the held-out ones the two are equal. The difference was in the few questions I tuned on.

**No client wins everywhere.** The ordinary search needs 0.22 of the time for computed numbers and 2.45 times as much for long dependent draws. The installed client is the only one that was never clearly slower than settling at once.

**No rule can change a reply.** This is proved for every rule that looks at the keys and at the first report.

I propose no adoption, and I wouldn't tune the rule further.

## 2. The order of the work

The commits of this branch show it:

1. `0d3ad818`: the test set and the plan, with the measure by which the rule would be chosen. Nothing had been counted or timed.
2. `8b582606`: the rule with its constant, and the tuning times. Nothing that is held out had been run.
3. Then the held-out questions were run, once with GHC's counters and once for the times. The rule is unchanged since.

The set has seven families with three tuning and six held-out questions each. `cases.py` draws the arguments with a fixed seed. It keeps a question if the ordinary search visits 300 to 60,000 nodes and gives at most 2,000 answers. It doesn't look at a hunt or a client.

| Asked for by the brief | Family |
| --- | --- |
| Hidden draws that require several departures | Two hidden, and `three-hidden`, which is new: three draws, each behind a coin of its own |
| Computed numbers | Computed |
| Refused cases that exhaust | Both-after, where no path is a witness. In five of the six held-out questions the search ends |
| Many answers | Chain and both-after, if something is due: up to 271 answers |
| The hard cases of CA32Q | Dependent, short and long |

I expected calls with more answers. The families allow 2,000, but the draws gave at most 271.

## 3. The rule

**The credit is four rounds.** One round is the price of a probe that meets each key once, all of them new: 1 for the choice, at most the key's length to look it up, and twice the length to write it down. The rule reads only the list of keys, which the client has made already. The credit is also the number of probes.

The candidates were 1, 2, 4, 8, 16 and 32 rounds. Four had the smallest geometric mean on the tuning part, as the plan demanded ([`tuning.txt`](../../agda/ca33p/tuning.txt)).

## 4. The theorems

| Statement | Name |
| --- | --- |
| **The outcome is the ordinary search's,** for every rule, offer, solver budget, fuel, guide and earlier decisions | `Right.ask-ruled-right` |
| Any two rules give the same reply | `Right.same-reply` |
| With a credit that covers the hunt this is CA31Q's client. With less it is the landed one that settles at once (CA23Q) | `Right.if-covered`, `if-not` |
| No round is that client too | `Right.no-round` |
| **It takes at most the nodes of the ordinary search, and the rounds** | `Right.at-most-rounds` |

A rule is any function of the list of keys and of the first report. The last statement counts the model's functions. Making the keys isn't in it, nor the solver's work.

**"If there is a path, four rounds find it" is false.** The smallest `three-hidden` needs 446 units, and four rounds are 420. `Controls.three-away` computes both, and five rounds find it. What holds is `if-covered`. The reply is the same in all cases.

Two files must be refused, each with an accepted neighbour: the false statement above, and a spent credit taken for a search that ends.

## 5. Comparison

**195,468 replies of the compiled program** agree with an account in Python, 55,608 of them after decisions. 67,764 are of this step's client and 77,754 of its hunt alone, with the credit that is left. The rest are the parts below.

For the whole test set the replies agree too, and so do GHC's counts of the hunt's choices and of the bits that it looks up ([`recorded.txt`](../../agda/ca33p/recorded.txt)).

## 6. Wins and losses on the held-out questions

Geometric means for each family, divided by the client without a hunt:

| Family | Credit 1,000 | 200,000 | The rule | Ordinary | Installed |
| --- | --- | --- | --- | --- | --- |
| Computed | 0.96 | 0.87 | 0.85 | **0.22** | 0.75 |
| Chain | 1.01 | 0.71 | 0.72 | 1.18 | **0.69** |
| Dependent, short | 1.01 | 1.48 | 1.02 | **1.00** | **1.00** |
| Dependent, long | 1.01 | 0.80 | **0.78** | 2.45 | 0.98 |
| Both-after | 1.00 | 1.22 | 1.23 | **0.80** | 0.98 |
| Two hidden | 0.99 | **0.45** | **0.45** | 0.84 | 0.97 |
| Three hidden | 1.04 | **0.77** | 1.11 | 1.09 | 1.00 |

- **The rule wins** where a path is near: 13.5 ms for 256.0 (two hidden, up to 107 and 99), and 8.4 for 40.9 (dependent, up to 1 and 81).
- **It loses** where there is no path: 34.0 ms for 25.4 (both-after). There one round already shows that there is none, so a smaller credit wouldn't help much.
- **Against 200,000 it is clearly faster for five questions,** all dependent draws with small bounds. There the fixed credit is far more than the question is worth.
- **It is clearly slower for two,** both `three-hidden`: 32.2 ms for 10.4. In all five of these questions with an open status four rounds are too few, and 200,000 are enough.
- **For the largest dependent draw both fail.** The hunt costs 12.5 ms of 173.2.
- **A credit of 1,000 never finds a path here.**
- In 13 of the 42 questions the first report already gives the status. Then no hunt runs, and a difference from credit 0 is noise. The 16.5 ms that the rule lost at most, and the 12.2 of the credit of 200,000, are of such a question that takes a second. Where a hunt ran, the rule lost at most 12.5 ms and the credit of 200,000 at most 8.7.

## 7. Where the time goes

Means of the medians in ms, for the six held-out questions of each family. The parts are differences between requests that stop earlier. The start of the process, 4.9 ms, isn't in them:

| Family | The keys | First report | The rule's hunt | Settling at once | Settling after the rule, its hunt included |
| --- | --- | --- | --- | --- | --- |
| Computed | 78.7 | **365.7** | 4.3 | 76.1 | about 0 |
| Chain | about 0 | 8.6 | 0.5 | **12.6** | 0.3 |
| Dependent, short | about 0 | 1.3 | 0.1 | 1.4 | 1.5 |
| Dependent, long | 0.9 | 2.1 | 4.0 | **40.8** | 38.2 |
| Both-after | 3.2 | **165.5** | 6.4 | 10.0 | 18.1 |
| Two hidden | 1.2 | 5.4 | 2.1 | **47.5** | 1.2 |
| Three hidden | 0.2 | 0.3 | 0.6 | **5.5** | 6.8 |

- **For computed numbers the hunt hardly matters.** Making the list of keys alone takes 109 ms for a draw up to 150, and the solver about 300 more. The ordinary search has 27 to 53 ms for two of these questions where the client needs over 800.
- **For both-after** the 165.5 ms are nearly all of one question with 271 answers, which takes each client about one second.
- **Growth of the index:** a hunt adds up to 88,319 − 44,284 = 44,035 calls to grow it, for 278 keys. The solver's own index accounts for the rest. The hunt alone allocates up to 15 MB.

**The first answer comes late in every client.** It is there when the first report is complete, and also the ordinary search gives none before its end. Where nothing is due, the same columns show when the client knows that there is no answer:

| Mean ms, start included | The rule | Ordinary | Installed |
| --- | --- | --- | --- |
| Computed | 448.1 | **167.5** | 328.1 |
| Chain | 13.5 | 30.1 | **13.3** |
| Dependent, short | **6.1** | 7.8 | 6.2 |
| Dependent, long | 7.9 | 113.4 | **7.5** |
| Both-after | **174.2** | 175.1 | 178.9 |
| Two hidden | 11.4 | 55.1 | **11.3** |
| Three hidden | **5.4** | 11.9 | 5.6 |

All credits have the same first answer, because it comes before the hunt.

[`measured.txt`](../../agda/ca33p/measured.txt) has every question with ranges and allocations, and [`raw.csv`](../../agda/ca33p/raw.csv) every sample: seven interleaved rounds after a warm-up. Each output was compared, and none was stopped by a time limit. I didn't measure live memory.

## 8. Limits

- **Six questions for each family are few.** The equal means of the rule and of 200,000 say that neither is clearly better, not that they are the same.
- **The families are mine, and so is their weight.** With more computed numbers the ordinary search would win, and with more hidden draws a large credit would.
- **The set doesn't go beyond 60,000 nodes.** For longer keys 200,000 would cover fewer rounds, and the rule would grow with them. One held-out question shows this, and there four rounds failed too.
- **The rule doesn't use the first report,** though the theorem allows it. What settling will cost isn't known before settling, so I had no cheap measure of what a hunt is worth.
- Many of the times are close to the start of the process, so small ratios say little there.

## 9. Reproducing this

- `python3 agda/ca33p/cases.py`: prints the test set, equal to `cases.txt`.
- `agda/caf2/run.sh roots $(cat agda/ca33p/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca33p/run.py check'`: about eight minutes, most of it for compiling. `run.py measure 7 <raw.csv>` takes about twelve, and `run.py table agda/ca33p/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 5a3df3da925f27308e7ec899c02aec2e32423e3e`: passed.
- `CLEAP_AGDA_BASE=5a3df3da925f27308e7ec899c02aec2e32423e3e agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.60 GHz, nothing else of mine running.
