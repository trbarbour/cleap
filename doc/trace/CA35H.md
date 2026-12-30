# Step CA35H: a certificate carried along and a fresh check (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35H (PR 1507), and Tim's request of 30 December, 04:17 UTC. Starting commit `7e6261fac493e606c37f0c6597398a549b8a5fa4`. Report `doc/reports/REPORT-CA35H.md`. New files only, under `agda/clients/CA35H/`, `agda/test/refused/CA35H/` and `agda/ca35h/`, with their lines in `agda/caf3/inventory/CA35H.tsv`. CA34H, CA34S, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Reachable checkpoints | `Right.Reached`: a certificate made for a sound ledger, and carried along over any solves in any order | `reached-after`: all states of CA34S's client, for any parts |
| The observable verdict matches a fresh CA34H check | `Observed.Agree` | `Right.agree`, `agree-after`; `run.py` after every solve |
| State exactly which observation is comparable | `Agree`, case by case; `count-of` for the number alone; `certificate-says`, `verdict-says` for the names | `same-count`, `same-words`; the table of kinds in `recorded.txt` |
| One walk can name a different obstruction or missing question | `Agree` for `refused` and `pairing` | `other-question`, `too-early`, `other-four`; refused `OtherFirstQuestion`, `OtherFourMembers`, `CrowdedIsNoRefusalYet` |
| If full equality fails, a smallest counterexample | Three members and no solve | `other-question`; `Two-members.all-the-same`: none with two members |
| Agreement on the resulting count | `same-count`, `same-count-after`, `blocks-same-count` | Agda; `run.py` |
| Split grants | Any list of parts | `reached-after`; `in-parts`; random parts in `run.py` |
| A late zero | A pair that a solve shows to be empty | `late-zero`; `amounts` in `run.py` |
| Wheel and refused case | CA34H's wheel, `four-bits` | `on-the-wheel`, `all-four`; the wheel of 39 blocks and two refused families in `run.py` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA35H/{Observed,Right,Controls}` | Verified core | None |
| `clients/CA35H/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca35h/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA35H/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The relation says what is true in each case, not only the number.** Rejected: to compare numbers alone, which would hide that the triple named next is the same one, and that a named four is always one of the verdict's.

**Checkpoints are all ledgers that solves can lead to.** `Reached` allows any question at any time, so the theorem doesn't depend on the order in which CA34S's client asks. Rejected: a proof about the client's own order only.

**The certificate is not compared with one that is made again.** CA34S tested that these are equal. Here the number follows for both (`same-if-made-again`), because each has the number of the verdict. Their full equality stays tested only.

**What the invariant adds to CA34S's.** CA34S's `Truth` says that the sums are right. It doesn't say which triples were read, so it can't say that the verdict has nothing missing. `Stands` adds that: all pairs are sure, no four neighbours are left, and the triples that were read are the first ones in the verdict's own list. It lasts because after all pairs no solve changes who is a neighbour (`same-groups`), and because a question with an answer keeps it (`settled-still`).

## Left open

Whether a certificate that was carried along always equals one that is made again, names included.
