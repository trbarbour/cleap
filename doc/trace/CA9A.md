# Step CA9A: when the conversion is forced by the interface (24 December)

Source: `doc/TASK-CA9A.md` (PR 436). Report `doc/reports/REPORT-CA9A.md`. New files only, under `agda/clients/CA9A/`, `agda/test/refused/CA9A/` and `agda/ca9a/`. CA7, the shared modules, `check.sh`, `ci.yml` and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| §1 The law for any function, and its equivalence with `straightTo` | `Labels`: `KeepsMap`, `one-question`, `keeps→straight`, `straight→keeps`, `keeps→map`, `map→keeps` | Accepted in the core's mode |
| §1 Two labelled injections; naturality; the generic observation | `TwoLabels`, `units`, `straight-derived`; `pickSide-natural`, `pickCode-natural`, `determined`, `asked-unique` | The same |
| §1 The crossed map; complement leaves the swap | `crossed-natural`, `crossed-equal-branches`, `crossed-fails`; `two-remain`, `they-differ`, `one-label` | `refused/CA9A/CrossedLabels` |
| §2 Products, comparisons, coherence, change of context | `Products`: `entries`, `reversed`, `sigmas`, `three-agree`, `pair-context`, `repair-pair` | Accepted |
| §2 Fast path, swap, cache | `reverse-derived`; `swapped-fails`; `fills-differ`, `no-only`, `drop-unique`, `no-encoder` | `SwappedFields`, `CachedUnique` |
| §3 Initiality of both, no circle | `Naturals`: `peano-initial`, `binary-initial` (no Peano number occurs in it) | Accepted |
| §3 Direct maps, addition, redundant zero | `decode-derived`, `encode-derived`; `plus-agrees`, `bin-plus`; `raw-no-encoder`, `raw-not-initial` | `RedundantZero`, `LostCarry`; `agda/ca9a/run.sh` |
| §3 Sets against higher initiality | `Structured`: `initial-in-sets`, `nat-higher`, `bin-higher`, `evidence-varies` | Accepted, experimental |
| §4 Structure Identity Principle, three uniqueness statements | `labels-univalent`; `function-unique`, `equivalence-unique`, `path-unique`; `bare-paths-differ` | Accepted, experimental |
| §4 A dependent client and its observation | `moved`, `moved-unique`, `weight-observed`, `swap-observed` | `BarePath` |
| The core stays checkable alone | No core module imports a Cubical one | `CoreImportsStructured`: `InfectiveImport` |

## Decisions, and what was rejected

**One local module for the three examples.** `Canonical` holds what follows from existence and uniqueness. Three copies would have been about as long. It isn't offered as a shared framework.

**Initiality of binary numerals is direct.** The brief allows a transfer through a verified encoding. The direct proof was short, and leaves no dependency to explain.

**The branch law isn't treated as a proposition.** With results in a type that isn't a set it has several proofs (`circle-law-varies`). The Cubical module uses the two labels as structure, or the law restricted to sets.

**The structure uses the library's product of pointed structures** for the labels, and its automatic derivation for algebras. Neither failed.

**The compiled run is outside `check.sh`,** which belongs to CA8. Green CI says nothing about it.

## Left open

Whether proofs of the branch law that are uniform in all types are unique. The relation for redundant representations (CA9B). Whether an interface of real search fits the pattern.
