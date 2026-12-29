# Step CA33G: masses for sums of products (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33G (PR 1378). Report `doc/reports/REPORT-CA33G.md`. Starting commit `5a3df3da925f27308e7ec899c02aec2e32423e3e`. New files only, under `agda/clients/CA33G/`, `agda/test/refused/CA33G/` and `agda/ca33g/`, and `agda/caf3/inventory/CA33G.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A finite sum of tables for the visible positions | `Sum.Terms`, `weighs`, `sum-mass` | `SUM`; engine `m` against listed rows |
| R2. Pointwise mass and bounds by additivity | `term-by-term`, `lower-limit`, `upper-limit` | `pair-sum`, `limits-hold`, `upper-additive`; for the lower limit `lower-by-terms-is-more`, since the equation fails |
| R3. One shared plan | One forest `F` for all terms; one solved store and one walk | The types; `recorded.txt`: as many joint blocks for 16 terms as for one |
| R4. Two equal bits as two indicator products | `only`, `where-equal` | `EQUAL`; `two-are-enough`, `one-is-not`; engine `q` |
| R5. Overlapping products add, unlike a union | `added` | `in-both`; `UnionOfTerms` refused; engine `w` |
| R6. Enumeration against 1, 2 and more terms | Engines `l`, `t`, `k`, `e` | `recorded.txt`, `times.txt` |
| R7. No hidden multiplicities | `products′ false` has no factor | `only-shown`; `hidden`; `RowsCounted`, `HiddenPosition` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA33G/{Sum,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA33G/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca33g/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA33G/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**One walk with a list of tables (R3).** Calling CA32G once for each term is shorter, and its proof is nothing but additivity. It solves every joint block again for each term, which takes more than four times as long with 16 terms.

**Both kinds of limits are offered (R2).** The lower limit stops at 0, so it isn't additive. The sum of the terms' limits is never smaller, and it costs the walks that the shared one saves. Nothing decides for the caller.

**Indicators are made from a table and not from 1 (R4).** So equal bits can be joined with weights that are already there, and the two terms stay products.

**A sum and not a union (R5).** For a union the overlap would have to be found and taken off. With natural numbers that is another term with a minus, which a list of products can't have.

**`EVERY` is proved although it is dear (R1).** CA32G's restriction was that a weight has to be a product. This says that for sums no restriction is left but the number of terms.
