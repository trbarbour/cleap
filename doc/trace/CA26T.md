# Step CA26T: equally many solutions for each possible prefix (27 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26T (PR 975). Report `doc/reports/REPORT-CA26T.md`. Starting commit `6e98e1c3dd945540de99df884d82dddcf21c889b`, the first `main` with CA25D (PR 961), CA25E (PR 968) and CA25F (PR 930). New files only, under `agda/clients/CA26T/`, `agda/test/refused/CA26T/` and `agda/ca26t/`, and `agda/caf3/inventory/CA26T.tsv`. It imports landed modules only: CA12D, CA13H, CA14C, CA15A, CA15B, CA15C, CA15D, CA18D, CA19B, CA20C, CA21E, CA21J, CA22I, CA23F, CA24K, CA25D, CA25E, CA26F (support) and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Direct counts against feasible-prefix counts, for the actual covered rows | `Prefixes.possible`, `open-after` | `direct-by-prefixes`, `winners-by-prefixes`, `same-prefixes`, `lower-is`; `beside`; engines `n`, `c` in `recorded.txt` |
| R2. Equal fibre size among possible prefixes, or a counterexample | `Prefixes.hidden`, `Fibre.fibre` | `uniform`, `uniform-prefixes`, `same-keys` |
| R3. The prefixes are those of the bounded search | `Prefixes.paid` | `paid-ends`, `all-stopped`, `same-keys-paid`, `split-solved` |
| R4. Skip prefixes in selection | `Prefixes.selected`, `prefix-of` | `skip-exact`, `selected-exact`; `in-order`; engines `a`, `q`, `x` |
| R5. External weights | `selected`, its argument `w` | `selected-exact` for any `fill`; `weighted`; `uneven-weights`; `WeightsAlike` refused |
| R6. Impossible prefixes | `Prefixes.possible` | `impossible`, `possible-rows`; `impossible-kept`; `EveryPrefixAlike`, `ImpossibleSkipped` refused |
| R7. A disjunction where uniformity fails | `Controls.either` | `not-alike`, `rows-lost`; `DisjunctionAlike` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA26T/{Prefixes,Fibre,Same,Paid,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA26T/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca26t/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA26T/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The number comes from one store, and not from a prefix's own (R2).** A prefix is read as a tuple of the bits at its decided positions. The store is that of the block without any decision. So one number fits all prefixes, and the theorem is one about tuples of a selection. A store for each prefix would need a proof that all these stores leave equally many names open.

**The order of the rows is proved for any test (R3, R7).** `split-rows` takes a function from rows to bits. So the disjunction fails for one reason only, the numbers, and not because it can't be said.

**A list of possible prefixes, and not of all with the number 0 for some (R4, R6).** Subtraction with one number is then right for every entry. Asking whether a prefix is possible is CA22I's question, as in CA25E.

**The assignments of a solution are a list that the caller gives (R5).** Only its length matters. The theorem then covers CA23F's weight for requested keys that the block doesn't draw, and any other weight that is the same for each solution.

**Division was rejected (R4).** The position could be divided by the number for a prefix. The list of possible prefixes must be gone through anyway to reach one, so subtraction costs nothing more, and its proof is short.
