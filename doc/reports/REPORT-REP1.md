# Report: step REP1 (which conversion preserves a demanded choice?)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-REP1.md` · New modules `Cleap/Bridge/TraceReader.lean`, `TraceGenerated.lean`, `BagObserve.lean` · Tests `Cleap/Tests/TraceReader.lean`, `GeneratedTrace.lean`, `BagObserve.lean` · Trace `doc/trace/REP1.md`

## 1. Answer

**Yes for both generated pairs, at every level.** The answers of `gShared.L` and `gTwo.L`, as the generator wrote them, are one to one with the traces of `p4` and `p5`. Each decision is at the source's place, and the counts are those of the traces. The proof doesn't pass through a claim that the two runtimes are the same: it needs one fact about each program, `Follows`.

**When multiplicity is forgotten, exactly the observations that respect membership survive.** Tests of members and emptiness do, and length doesn't.

| Part | What is proved | Theorem |
| --- | --- | --- |
| REP1.1 | A map into the derivations is determined by the traces it reads as; two readers into the same traces have one comparison | `Reading.unique`, `compare_unique`, `compare_trans`, `compare_back`; `traceReading` |
| REP1.2 | A program whose probes ask what the reference's ask has the same traces, places and counts | `generatedReading`, `generated_places`, `count_generated`, `length_generated` |
| REP1.2 | Both generated pairs are such programs, at every level | `shared_follows`, `two_follows` |
| REP1.3 | An observation of bags factors through `Bag.toMemSet` exactly when it respects membership, and then in one way | `factors_iff`, `factor_unique` |

**Axioms.** At most `propext` and `Quot.sound`. `Reading`'s laws, `InStep.pair` and `shared_follows` use none, and neither do the maps `Reading.compare` and `Bag.factor`. All pinned. The maps are ordinary computable definitions.

## 2. What it doesn't say

- **That `p4` and `p5` are the programs that were written.** They are given by hand, as in step C6. `exchanged_follows` shows why this matters: the program with its places exchanged is right for another source, `backwards`.
- **Nothing about the other generated examples.** The three with a `match` stay at level 2, by the comparisons of step C6. `Follows` isn't proved for them.
- **No claim about capsules.** The counts are of the answers of `searchAt`, when its node budget sufficed. No `GroundRead` instance was made for the generated types. `Outputs` is data that a theorem names, and `out_sem` shows that its readers agree with the owners' semantics.

## 3. The two runtimes

| | Generated | Reference |
| --- | --- | --- |
| Type of the result | `Prod.L Bool.L Bool.L`, the product's owner over the derived bits | `Pair.L KicsLean.Bool.L KicsLean.Bool.L` |
| Probe | `Prod.L.probe`, its own function; the bits' is the reference's, mapped (`Transport.normalize`) | `Pair.L.probe`, `KicsLean.Bool.L.probe` |
| Reader of finished values | none of class `GroundRead`; here `Outputs.bit`, `Outputs.pair` | `GroundRead`, by `instGroundRead` |
| Identities | `.prog [0]`, `.prog [1]` | the same, so no renaming is needed |

**The relation.** `Follows o t e lvl`: at every map that the search of `t` reaches, both probes ask for the same identity with the same alternatives, or both fail, or both are cut, or both give the same value. It names the real `Normalize` instances and no trace. From it the two search trees have the same nodes (`StepsWith.levels`), and an answer of either is one of the other with the same decisions (`StepsWith.derivation`, `derivation_back`).

**For the two programs it holds at every map**, reachable or not, so the proof has no cases on maps. It is the program's shape: `InStep.pair` over `InStep.choice2` over `InStep.lit`. `InStep.pair` rests on the owner's equation `probe_mk`, so nothing is assumed about lifted pairs in general.

| Equality | Kind |
| --- | --- |
| `gShared.L n s` is a pair of one choice with itself; `gTwo.L n s` a pair of two | definitional |
| The two probes' outcomes | proved, for every map |
| A generated answer's decisions and the reference's | proved, the same list |
| Their values | related through the pair of bits; the types differ |
| `exchangedGen` and `gTwo.L` | agree on values, counts and lists of alternatives only |

## 4. Evidence by test

| Test | Evidence |
| --- | --- |
| T1 | `traceReading`, with the factorisation, a round trip and three levels in `Cleap/Tests/TraceReader.lean`. Two sections of one reader: `two_sections`, `seen_no_reading`. The exchange keeps the number and moves every label: `swap_swap`, `swap_label`. On `zz 1`: `zz_valid`, `zz_differ`, `swapZz_swapZz`, `swapZz_trace` |
| T2 | `shared_iff` and `two_iff` give every answer, with its decisions as a list. `shared_demands`, `two_demands`: the places against labels written in the test. `shared_counts`, `two_counts`; `shared_budget`, `two_budget`: ten nodes suffice at every level, and nothing is cut or undecided. `mixed`: only `gTwo` has `(false, true)` |
| T3 | `exchangedGen` in the generator's types: `exchanged_seen` (values and alternatives agree with `gTwo`), `wrong_derives` (a real answer), `wrong_places` (event 0 is expected at place 1 and is at 2), `exchanged_refused`. With the expected labels exchanged too, nothing is found. `t10_refused` and the mutant with eight results are unchanged and pass |
| T4 | `gFst` and `gSnd` decide one choice of two; `gShared` decides one, read twice. With a normalizer that reads nothing, `gShared` has no answer and `Follows` fails. T8 and T9 of step C6 are rebuilt unchanged |
| T5 | `factors_iff`, `factor_unique`; `factor_any`, `factor_isEmpty`: the factors are `MemSet.any` and `MemSet.isEmpty`. `factor_ofList`: the direct route and the one through bags agree. `length_not_factors`, `no_way_back` |

## 5. What the lemma was good for

- **A proof that is short because of it.** `derivationAt_level`: the derivation of a trace is the same answer at every level. The map that raises the level keeps the trace, so it is the only one that does. Without uniqueness this would be a second walk through the translation. It is a new fact, not a shorter proof of an old one.
- **`any_route`.** A client's own conversion to the reference has to be checked for the trace alone. That it keeps every identity follows. `byValue` in the tests is such a client.
- **What it exposed.** The laws compare maps into *one* set of traces. `exchangedGen` satisfies all of them, for `backwards`. So agreement of conversions says nothing about the source, and the place labels have to be fixed apart.
- **Where it was no help.** `Follows` itself, and `length_generated`, which repeats the argument of `length_traces`. Existence of a right route is the work, as the review says.

## 6. Failed approaches

- **Computation of the search by `rfl`.** The elaborator doesn't reduce a round of `searchAt` on these programs. Kernel evaluation at level 0 does, and the level plays no part in the two programs, so the statement for every level follows.
- **The mutant's answer by computation**, for the same reason. Reading it as an answer that follows `backwards` is shorter, and says more.
- **One lemma for choices at every type.** `rw` fails where `L .bit` hides the reference's bits. The lemma `choice_bits` is stated with the plain type.

## 7. Trusted inputs

The two source terms and their places; that `Cleap.Source.Trace` runs a program as Lean's reader would expect; the definitions of `HasDerivation` and `searchAt`; the kernel. The generator isn't trusted: its output is what the theorems speak of.

## 8. The smallest next step for a check per query

**P1.** A command that, given a query and a source term, builds the proof of `Follows` from the shape of the lift. For closed queries without `match` this needs one more lemma, for a choice between pairs; a shared binding needs none, since both sides put the same value in its places. It refuses any other shape. The theorems of this step then give the places and the counts.

**P2.** `match` comes after that. It needs a lemma for the function that the generator writes for each `match`, with its level.

**P3.** Reading the source term back from the query stays a separate question. Until then the claim names the term that it was given.

## 9. Commands and outcomes

Lean 4.36.0, four cores, 24 December. The build and the checks ran on `102c358` plus this step. `main` has since gained `ddf1ee4`, which changes no Lean file; the self-tests ran on the merge.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1822 jobs, no warning |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 36,377 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed: 35,705 pairs in 745 modules, 585 pin files agree. This step adds no pin file |
| `lake exe inventory` | passed: 806 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `c` | passed (11 and 7 files) |
| `scripts/test-checks.sh b` | stopped at `141-CB1-store.sh`, because the machine had no `zstd`. With it installed, that file and the last one, `153-I21-value-readers.sh`, passed; the first eight had passed |
| `python3 scripts/change_routes.py --self-test`, and the same for `store-artifact.py` and `early_build.py` | passed; the last one only once `zstd` was installed |

Left to CI: the self-tests of the other integration scripts and `mypy`. This step doesn't change those scripts.
