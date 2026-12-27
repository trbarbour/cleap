# Report: step CA27O (the repaired key list against the installed client)

27 December 2026 · Claude for Timothy Barbour · Brief [CA27O](https://github.com/trbarbour/cleap/pull/1016) · Builds on [CA26O](REPORT-CA26O.md), [CA24P](REPORT-CA24P.md) and [CA25A](REPORT-CA25A.md) · Trace [`doc/trace/CA27O.md`](../trace/CA27O.md) · Base `21913562` · Sources [`agda/clients/CA27O/`](../../agda/clients/CA27O), [`agda/test/refused/CA27O/`](../../agda/test/refused/CA27O), [`agda/ca27o/`](../../agda/ca27o)

## 1. Answer

**The improved mode can be offered beside the installed client.** It never tells less than `CA19F.Client`, it sometimes knows that a search is exhausted where the installed client says "unknown", and it costs no more in the ten cases that I measured.

| | Exact mode | Improved mode |
| --- | --- | --- |
| Evidence | The keys of all draws | The keys of the sum |
| Against the installed client, proved | The same reply, with a reason for "unknown" | The same answers, every status kept, and maybe more statuses |
| In 16,950 small queries | No difference | None lost, 954 gained |
| Settled outcome, proved | The same | The same |

**If it is offered, use both indexes, and find the first key by the index.** The two other ways to that key each have a case where they are 5 to 13 ms slower.

**The exact mode isn't worth a name of its own.** It adds only the reason, and there is one possible reason.

What to offer is Tim's decision. Nothing that landed is changed here.

## 2. What is proved

For every offer, parameters, solver budget, fuel, choice of indexes and way to the first key:

| Statement | Name in `Right` |
| --- | --- |
| The exact mode without its reason **equals** `CA19F.Client.ask-quick` | `exact-mode` |
| The improved mode has the same answers, and each status that the installed client tells | `improved-mode` |
| What it tells more is right for the ordinary search | `reply-right` |
| If both tell a status, it is one status | `never-against` |
| Settled, both modes equal `CA19F.Client.ask` | `settled-same` |
| The three ways to the first key give the solver one list, and so one reply | `same-list`, `same-quick`, `same-whole` |

These are about the installed module and use its theorems, `CA19F.ClientRight`. CA26O's were about `CA19F.Package`. I checked #958 on the base: `Client` has `ask-quick` and `ask` with the package's types, and CA24P's route with both indexes behind them.

## 3. The shapes

All of these are closed cases in `Controls`, computed by Agda.

- **x, y, x in the sum** (`around`). The sum's own list begins with the key of `y`, and the installed one with that of `x`. The repair moves the key of `x` to the front. No key is added, and the replies agree with the installed client's.
- **An empty sum** (`nothing-due`). The evidence has no key and the solver has one. All three know every status. If the draws in a sum have no keys, the improved mode gains: for `wider 1 3 0 0` without fuel it tells "exhausted".
- **Disjoint branches** (`forked`: one draw or another). There are three keys and no way meets more than two. With fuel for two the search ends, and **nobody is told so**, the improved mode included. It counts keys, and not the longest way. A dependent draw (`bundle`) is alike. A refused file claims the contrary.

So the gain is for draws that the sum doesn't use, and for nothing else that I tried.

## 4. Where statuses are gained

610,200 replies of the compiled program agree with an account in Python, over 12 kinds of query.

| Query | Asked | Known to the installed client | Improved: lost | Improved: gained |
| --- | ---: | ---: | ---: | ---: |
| An unused draw (`wider`) | 3,645 | 2,763 | 0 | 522 |
| A draw for the answer only (`carried`) | 3,645 | 3,137 | 0 | 212 |
| CA25A's `spare` | 1,000 | 741 | 0 | 160 |
| CA25A's `shown` | 1,000 | 841 | 0 | 60 |
| x, y, x | 990 | 877 | 0 | 0 |
| An empty sum | 200 | 200 | 0 | 0 |
| Keys on different branches | 1,160 | 834 | 0 | 0 |
| A dependent draw | 1,440 | 1,251 | 0 | 0 |
| The four others | 3,870 | 3,459 | 0 | 0 |

Each gained status is "exhausted". A cut that is seen is known to both already. In all these queries the two searches visited equally many nodes. That is an observation, and I didn't prove it.

## 5. Work, time and memory

Each quick request makes one search with a solver, and settling an unknown status makes another. This was counted for all clients. Seven interleaved rounds after a warm-up, median milliseconds; the largest live memory in brackets, in MB:

| Case | Installed, quick | Improved, quick | Installed, quick then settled | Improved, quick then settled |
| --- | --- | --- | --- | --- |
| **Unused draw, fuel for the sum's keys** | 11.2 (0.27) | 9.9 (0.26) | 25.8 (0.30) | **10.6** (0.26) |
| **The same, 200 unused keys** | 18.6 (0.45) | **11.2** (0.27) | 38.3 (0.47) | **11.4** (0.27) |
| The same with 20, one unit of fuel short | 11.7 (0.27) | 10.7 (0.26) | 24.8 (0.30) | 23.3 (0.26) |
| x, y, x | 99.1 (0.69) | 100.0 (0.72) | 101.6 (0.69) | 100.2 (0.72) |
| Empty sum | 12.3 (0.22) | 12.0 (0.17) | 12.8 (0.22) | 12.1 (0.17) |
| Sum without keys, refuted | 6.5 (0.12) | 5.6 (0.12) | 7.0 (0.12) | 5.6 (0.12) |
| Different branches | 32.2 (0.26) | 30.9 (0.26) | 57.3 (0.26) | 55.2 (0.26) |
| Repeated keys | 17.0 (1.88) | 16.6 (1.88) | 17.0 (1.88) | 16.9 (1.88) |
| First key not in the sum | 26.9 (0.18) | 27.4 (0.18) | 27.4 (0.18) | 27.3 (0.18) |
| Small | 4.3 (0.07) | 4.1 (0.07) | 4.1 (0.08) | 3.8 (0.07) |

Improved is with both indexes and the key by an index. Differences of a millisecond or two are within the ranges. [`measured.txt`](../../agda/ca27o/measured.txt) has the ranges and the other clients, and [`raw.csv`](../../agda/ca27o/raw.csv) every sample.

**It is faster in two situations.** A gained status saves the second question. And with 200 unused keys the quick reply alone takes 11.2 ms instead of 18.6, because the solver has 60 keys and not 260.

**The indexes matter.** Without them the improved mode takes 17.9 ms instead of 9.9 in the first case, and 227 instead of 100 for x, y, x.

**The way to the first key:**

| Quick reply, ms | From CA19F's list | By a walk | By an index |
| --- | ---: | ---: | ---: |
| 200 unused keys | 24.4 | 10.8 | 11.2 |
| Sum without keys, 200 unused | 16.5 | 4.2 | 5.6 |
| Repeated keys | 21.5 | 26.0 | 16.6 |

**Repeated requests** get no cheaper with any client. Three equal requests make three searches. They hold no more memory than one, up to 0.02 MB. A handle that keeps a report is CA26P's subject.

## 6. Compared with no package

Settling without a package is still the cheapest way to an outcome in three cases: 9.7 ms against 16.9 for repeated keys, 22.2 against 55.2 for different branches, 16.9 against 23.3 with one unit of fuel short, and it holds less memory. A package pays when the status is told, and the improved mode makes that more frequent.

## 7. Limits

- The gain needs a draw that the sum doesn't read. A user whose sum reads every draw gets the installed client's statuses.
- The type of the reply is another one: `Verdict` with a reason, and not `Told`. A caller that wants `Told` can erase the reason.
- Ten cases, each in a process of its own. Starting the program is about 3 to 4 ms of each time.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca27o/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27o/run.py check'`: about four minutes. `run.py measure 7 <raw.csv>` takes two, and `run.py table agda/ca27o/raw.csv` prints the recorded times.
- `python3 agda/caf3/gate.py inventory --base 21913562038502df851c7ddf21934cee070b20b7`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else running.
