# Step CA32F: sweeps in the client for solves in parts (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32F (PR 1315), and Tim's request of 28 December, 14:41 UTC. Starting commit `be9e3a710e05983cd126d2d6187236abf04083e6`. Report `doc/reports/REPORT-CA32F.md`. New files only, under `agda/clients/CA32F/`, `agda/test/refused/CA32F/` and `agda/ca32f/`, with their lines in `agda/caf3/inventory/CA32F.tsv`. CA31D, CA31E, CA31F, CA31R, shared modules, the generator, `check.sh`, CI and the pin are unchanged. No other study of the round is used.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA31F's near sweep in CA31R's client | `Sweeping`: CA31F's `answered` as the client's way to answer | `same-as-CA31R` for no sweep; `divided` |
| The stronger triple condition survives each update | `same-triples` | `sweep-sound`, `answered-sound`; `triple-stays`, `copied`; refused `CopiedTriple` |
| Also for propagated zeros | The same theorem, for any sweep | `zero-passed-on` |
| A deterministic checkpoint schedule across split credit | The sweep belongs to the solve | `any-division`; `part-ends-matter`; 65,576 clients with four divisions each |
| Enclosure | `Sound` kept along the client | `union-around`, `union-known`; 8,197 families |
| Nested intervals | CA31R's theorem for any way to answer | `ever-narrower` |
| No double charge | `still-known`, `now-known` | `paid-once`, `known-never-paid` |
| Two images, chain and path with and without sweeps | `run.py` | `recorded.txt`, `times.txt` |
| A case where fewer solves cost more time | 40 blocks with two images, 58 solves and 78 | Report, sections 1 and 6 |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA32F/{Sweeping,Right,Controls}` | Verified core | None |
| `clients/CA32F/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca32f/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA32F/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The sweep is part of the answer.** Rejected: a sweep at each checkpoint, or where a part ends. The first would let the client pay for pairs that are known already. The second makes the result depend on the parts (`part-ends-matter`).

**One lemma about triples, and not a new condition.** A sweep keeps the list of solved triples of each cell, and that carries CA31D's condition and the test for a triple's answer. Rejected: a proof of both, step by step through the sweep.

**"Known" stays CA31E's: the two limits are equal.** Rejected: "the high one isn't above the low one", which a sweep would keep on any ledger. CA31E's lemmas about what is asked again are used as they are, and the ledger is sound anyway.

**The recommendation is not to sweep by default.** Fewer solves is not the aim if they take longer.

## Left open

When a sweep pays, as a rule that a client could apply: it needs the cost of a solve and the share of blocks that lie in one another.
