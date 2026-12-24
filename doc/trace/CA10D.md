# Step CA10D: a persistent decision trie (24 December)

Source: `doc/TASK-CA10D.md` (PR 453). Report `doc/reports/REPORT-CA10D.md`. Code in `agda/clients/CA10D/`, `agda/test/refused/CA10D/` and `agda/ca10d/`. The runtime, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A binary trie on the actual bits, a value at each node, descendants kept | `Trie` | `at-put`; `root-keeps-below` |
| 1: CA9B's laws and client result | `Store.tries-lawful`, `as-lists` | The core's mode |
| 1: `JointStores` with the new store; where compatibility is needed | `at-union`, `union-comm`, `either-side`, `behind-is-fine` | `sides-differ`, `behind-differs`; `test/refused/CA10D/ConflictingAppend` |
| 2: ordered outcomes and status equal, any tree and fuel | `Agreement.agrees`, `same-outcome` | The core's mode |
| 2: each successor related by itself | `left-successor`, `right-successor` | `test/refused/CA10D/CrossedSuccessor` |
| 2: CA8's position reader | `Reader.reader`, `reader-once`, `certifiedᵗ` | `two-zeros-apart` |
| 3: empty key, prefixes, shadowing, repeated decisions | `Controls` | By `refl` |
| 3: a leaking mutant | `Controls.leaking` | `leaking-loses`; `test/refused/CA10D/LeakingSibling` |
| 3: compiled comparison, copied nodes, allocation and live memory, a losing input | `Workloads`, `agda/ca10d/` | `agda/ca10d/run.sh measure`, by hand |

## Decisions, and what was rejected

**The law of `put` is stated with the runtime's `sameID`**, and not with a decision of equality. So the agreement needs neither equality of keys nor any premise on them, and imports three modules of the study.

**The search is written again for the trie**, and not made generic in the store. The code that runs then has no dictionary, and the theorem is short. A generic search would be worth it at a third store.

**The union is native**, node by node, and not built by inserting a list. Its law shows directly where compatibility matters.

**The evidence of CA8 is moved along the equality.** Proving it for the trie would repeat it.

**The benchmark includes trees that `upTo` can't stand for**: all paths open, long identities, one old decision read again.

## Left open

Compressed paths, for few choices with long identities. A workload with sharing (CA10F). Whether the store in use changes (Tim).
