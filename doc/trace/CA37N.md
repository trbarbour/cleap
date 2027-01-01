# Step CA37N: references followed without repeated walks (31 December)

Source: `doc/TASK-AGDA-CA37.md`, CA37N (PR 1637), and Tim's request of 31 December, 20:19 UTC. Starting commit `d9903a84b871aaf2d4d1d959928b16f54725d6b1`. Report `doc/reports/REPORT-CA37N.md`. New files only, under `agda/clients/CA37N/`, `agda/test/refused/CA37N/` and `agda/ca37n/`, with their lines in `agda/caf3/inventory/CA37N.tsv`. CA34T's format and reader, CA36N, shared modules, the generator, `check.sh`, CI and the pin are unchanged. Version 3 stays private.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Index the places for the reply phase | `places`, `fetch`, `resolved-quickly` | `fetch-right`, `same-resolved` |
| Agreement with CA36N's strict reader on every request | `strictly-quickly` | `same-as-once`, and `same-as-strict` for CA35T's |
| Refusal priority with several faults | The replies are equal, so the refusals are | `late`, `other-run`; refused `SecondFirst`; `recorded.txt` |
| Reference steps, activation of unused entries, allocation | `run.py` | `few-steps`; `recorded.txt`, `times.txt` |
| Late misses, reversed references, heavy repetition | `loads`, `seen-quickly` for texts that aren't in the one form | `same-as-seen`; `reversed`, `late`; `recorded.txt` |
| The crossover against the current reader | `ar` and `qr`: following references alone | `times.txt` |
| Slow closed proofs in a leaf module | `Controls` | A changed number in a copy is refused |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA37N/{Places,Quick,Right,Controls}` | Verified core | None |
| `clients/CA37N/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca37n/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA37N/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A tree by position, made by joining neighbours.** It is made in one go over the list and holds the entries as they are, so no reply is worked out that nobody needs. Rejected: CA11C's trie with the digits of the number as the key. A key would have to be made for each entry and each reference.

**The rounds are bounded by the length of the list,** and if they ran out the rest would be joined in a row, which is right too. So being right doesn't depend on a bound. That the tree is flat is a theorem of its own (`few-steps`).

**CA34T's reader gets the tree too.** The strict reader refuses reversed references and unused places before it follows any. So these two can only be compared on the lenient one.

**The pass over the references is CA36N's.** Rejected: to collect the replies in that pass. A repeat needs an earlier entry by its number, so a tree would be needed that grows at its end.

## Left open

Nothing for this brief.
