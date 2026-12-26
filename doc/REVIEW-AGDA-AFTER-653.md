# Cubical Agda review after #653

[Reviewed main at #675](https://github.com/trbarbour/cleap/tree/790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54) · [Next assignments](TASK-AGDA-CA20.md)

**Start the next studies now.** The most useful deliverable would be a generated payment client that returns certified answers and status in one measured execution. In parallel, push the solver beyond a list of branches and test a smaller exact checkpoint. The two reports of repeated work inside compiled searches deserve repairs even though the answers are correct.

## What landed

All twelve CA19 studies and CAF7 are present. The open work at inspection (#686–688 and #690) supplies no premise. The apparently earlier PR number #675 identifies the merge at the tip, after the CA batches. I checked reports, selected definitions and theorem statements, and successful CI for [A](https://github.com/trbarbour/cleap/actions/runs/51843004361), [B](https://github.com/trbarbour/cleap/actions/runs/51858881522), [E](https://github.com/trbarbour/cleap/actions/runs/51847751524) and the groups [C/H](https://github.com/trbarbour/cleap/actions/runs/51855771329), [D/F/I/J](https://github.com/trbarbour/cleap/actions/runs/51862123607) and [G/K/L/CAF7](https://github.com/trbarbour/cleap/actions/runs/51867259033). I recomputed medians from the recorded samples and checked a small ordering example below. I relied on existing Agda checks and did not rerun compiled benchmarks.

The compatible core is proving useful for executable CLeaP. These results strengthen the case for specifying [which observations survive a change of representation](ARCHITECTURE.md#changing-a-representation). They give no new evidence about compilation of full Cubical transport. Retain strict depth first as the reference and the current two-class boundary.

## What the solver now knows

Accept [CA19A](reports/REPORT-CA19A.md)'s [same-outcome](../agda/clients/CA19A/Client.agda) as the contract for fixed draws. Keys stay outside the solver. Equalities and constants constrain positions. Charge distinct initially open keys before consulting satisfiability, even for a contradiction. The order obligation matters. An arbitrary satisfying witness cannot implement this reader.

[CA19B](reports/REPORT-CA19B.md) went well beyond two draws. [exact-plan](../agda/clients/CA19B/Exact.agda) covers nested splits with branch-specific fixed blocks. Its separate `any-tree` translation requires a spare result to encode failure. It may enumerate a block for every path. Treat this as an expressive completeness result for finite trees with inhabited result type. Look for savings in a traversal that shares route decisions and enters the solver only at reachable, affordable blocks. Compare A's and B's independently written guard compilers by their ordered rows before selecting one.

**There is a distinction between stopped branches and a resumption frontier.** [stopped](../agda/clients/CA19B/Words.agda) filters whole branches. With fuel zero a single open split over two zero-width successful blocks has two unaffordable compatible branches but just one place at which execution stopped. A depth d full tree on fresh keys can turn that one stop into 2^d entries. Nonemptiness establishes cut. Resumption needs the shared prefix, residual computation, incoming decisions and position. Keep stops in place, including those that will eventually fail.

### A limit on the order of completions

For three fresh bits, draw x, then draw y on false and z on true. Return after that second draw. Complete each path with its missing bit false then true. Writing each row as xyz, the concatenated list is

`000 001 010 011 100 110 101 111`.

I checked all six permutations of the three lexicographic priorities. None produces this list. The first half requires y before z and the second requires z before y. Each total assignment still appears once. Thus CA19B's one-conditional table equality needs a qualification before generalisation. Prove a partition and explicit permutation for arbitrary plans. Promise literal list equality under a sufficient order condition, or name a path-dependent enumeration. A caller asking for first, next or rank can tell the difference.

### Regions, private variables and counting

* [CA19C](reports/REPORT-CA19C.md) supplies the runtime connection for distinct keys and a common context. Retain the region at the success position through the noted program. A bare result can erase which bit was read. The [resumption proof](../agda/clients/CA19C/Resumed.agda) distinguishes replacement in place from appending, which can preserve the bag while changing the first answer. The annotated success list by itself does not store the stops.
* [CA19D](reports/REPORT-CA19D.md) justifies hiding locals while preserving rows. Removing locals changes multiplicity by the alternative's own factor. Carry this weight when clients count. For a free visible x and local y satisfying x or y, false has one extension and true has two. The uniform factor theorem for the supported atoms cannot be extended to arbitrary predicates.
* [CA19E](reports/REPORT-CA19E.md) gives a good private counting implementation. Use the atom-specific count where applicable and the visible test for richer predicates. It still enumerates paths. Zero contribution from a stop means zero delivered so far. Distinguish the number of paths, tagged completions and distinct results. Connect the length theorem to the actual noted runtime and prove occurrence uniqueness at the intended equality before advertising a cardinality API.

## Generated guards and the cost of status

Accept [CA19F](reports/REPORT-CA19F.md)'s checked offer. Keep both the source equation and the executable equation, even where one proof uses only the latter. Record fallback reasons and test that supported queries actually receive an offer. A producer always returning ordinary search could otherwise look perfect. Separate keys needed to justify a hint from those needed to certify that no work remains. An unused draw can still cost fuel. Also test the two occurrences of `report-at` in [quick](../agda/clients/CA19F/Package.agda) under joint demand. This is a compilation risk, not a measured defect there.

I regrouped 1,442 timed rows from [G](../agda/ca19g/recorded/samples.csv), [K](../agda/ca19k/raw.csv) and [L](../agda/ca19l/recorded/samples.csv), respectively 96, 55 and 55 groups of seven. For [CA19G](reports/REPORT-CA19G.md) at target 120, bounds 120 and 60, fuel 180, the elapsed medians in ms were

| Variant | Answers | Answers and status |
| --- | ---: | ---: |
| Reference | 1,160.7 | 1,139.7 |
| Original pruned implementation | 685.6 | 5,416.7 |
| Study walk with original discovery | 478.1 | 3,956.0 |
| Same walk with index | 136.1 | 3,529.9 |
| Same walk with retained ranges | 482.0 | 3,766.4 |
| Both changes | 125.1 | 3,572.7 |

The 3.5-fold comparison isolates indexing within the study walk for answers. It does not predict whole-outcome performance. Take the index into the next client, leave retained ranges optional for experiments and include weak guards. A modest allocation reduction alone is insufficient reason to keep the extra structure.

[CA19H](reports/REPORT-CA19H.md) gives the missing payment rule. For the actual generated `change`, status is exhausted exactly at fuel at least b + c. [Direct](../agda/clients/CA19H/Direct.agda) uses CA18B's answers. [G's payment](../agda/clients/CA19G/Payment.agda) uses its own walk. Compose them explicitly and prove the indexed path no longer demands old status. Measure before predicting a combined speedup. For the fee query and conditional draws require independent shape proofs. Keep the generic settlement fallback.

### Repair repeated execution

[CA19H](reports/REPORT-CA19H.md) found up to three executions when fields of the pruned report are demanded. [CA19K](reports/REPORT-CA19K.md) found 141 calls of the inner advance for 47 intended calls in CA18F and CA17B. Counting ticks alone missed it. Adopt the [opaque match in Once](../agda/clients/CA19K/Once.agda) as the model for repair. Preserve a deliberately broken **private** control before changing the originals. Otherwise the old detector may start expecting a broken implementation to remain broken. Keep the control separate from the compiled client. Check generated code, inner counts and forced outputs. Equality of results cannot establish sharing.

For K's deep shared keys, 100 at a time, the median longest measured request fell from 1.942 to 1.086 ms including collections, and from 1.066 to 0.044 excluding them. For the long common stem in case d, including collections it went from 15.105 to 15.224 ms. These exclude the first request and compare equal numerical quotas across different charging policies. Do not promise end-to-end latency or equal replies on that basis. The exact translation is necessary for reply equivalence. In the single-choice control four steps return one answer and six return both.

## Which checkpoint should a client keep?

Accept [CA19I](reports/REPORT-CA19I.md)'s stable origin across stores for a fixed linked program, order and public start. [Stores](../agda/clients/CA19I/Stores.agda) proves this for the certificate's reader. It neither ships provenance with the executable result nor equates internal sessions. Retain the proposal to replace the private-name dependency with narrow public lemmas when owners next revise those modules.

[CA19J](reports/REPORT-CA19J.md)'s ordinal is suitable for continuing the answer sequence. Keep the three outcomes of locate. Preserve the history when exact replay is needed today. Its [restored](../agda/clients/CA19J/Marks.agda) theorem uses one more answer than delivered to get past work after the last success.

**For exact replay the answer count looks redundant.** [Runs.serve-is](../agda/clients/CA19J/Runs.agda) already identifies the entire served pair with `stepped (spent rs s) s`. Given the same tree, first limit and actual transitions spent, that expression determines both the list and the remaining session. For replay through the public request alone, prove that T transitions can deliver at most T answers from a fresh session, then try asking for T + 1 within T. Keep count as an optional ordinal or consistency check. The sum of requested quotas is generally wrong. Bind persisted marks to query version, inputs and transition semantics. Prototype a one-pass counter before extending the shared interface. Repeated replay from the start can cost quadratic total work.

## Cache and checking policy

Agree with [CA19L](reports/REPORT-CA19L.md) against a shared cache. Equal imposed limits improved 1,097.5 to 87.1 ms. With actual remaining budgets the first record hit zero of 60 and changed 1,099.5 to 1,125.3 ms. Replacing on misses took 2,155.4 ms. A reusable exhausted result would have to preserve any observable spare fuel and caller decisions. Compare against computing the independent right side once.

[CAF7](reports/REPORT-CAF7.md) justifies a private audit split trial. The source pass improved from 289 to 156 seconds locally. The whole-check change from 651 to 498 seconds with both changes is a projection on historical jobs. Require fresh per-worker evidence, global coverage and equivalent failures before considering CI adoption. Keep the queue's actual rules, including any separate decisions on #690. Local parallelism and landing policy can remain independent.
