# Step CA27K: updates over an unreliable line (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27K (PR 1016), and Tim's request of 27 December, 01:54 UTC. Starting commit `d4b040b4e08da41f331411834f5893cb8300a5ec`. Report `doc/reports/REPORT-CA27K.md`. New files only, under `agda/clients/CA27K/`, `agda/test/refused/CA27K/` and `agda/ca27k/`, with their lines in `agda/caf3/inventory/CA27K.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Lost, duplicate and reordered replies | `Accept.accept`; `Safe.arrives`, `heard-right` | Agda, for every list of honest replies |
| Each range labelled with its query and starting count | `Accept.Message`; `Paid.serve`, `honest` | The same |
| An exact prefix is maintained | `Safe.exact`; `Client.play-exact`, `change-before` | The same; 433,212 requests in `recorded.txt` |
| Retries fill a gap, delivery assumptions explicit | `Safe.retry`, `reaches`; `Controls.lost` | The same |
| Status freshness apart from the count; two limits with one count | `Safe.stale-adds-nothing`; `Controls.same-count`, `falls-back`; refused `LastStatus` | Agda; Agda's error |
| Stale overlapping appends refused | `stale`, `partly`; `Controls.repeated`, `partly-here`; refused `AppendTwice` | The same |
| A different query refused | `Paid.same`, `same-right`; `Controls.other-query` | The same |
| Retained data against replaying all answers | `WAYS` in `run.py` | `raw.csv`, `table.txt`, `memory.txt` |
| An independent model | `line`, `client` in `run.py` | `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA27K/{Accept,Safe,Paid,Client,Controls}` | Verified core | None |
| `clients/CA27K/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca27k/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA27K/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The network is any list of honest replies.** Loss, repetition and exchange need no model of their own, since a theorem about every list covers them.

**The rows leave the client at once.** So what it keeps is two numbers and a status, by its type. A client that keeps the rows is the baseline.

**Both rules for a reply that begins too early.** The strict one is the smallest that is safe. The other keeps an overtaken request useful, with the same proof.

**No store for early replies.** It would save retries after an exchange, and would need a limit of its own.

## Left open

A store for early replies. Two coins of equal worth (CA27L).
