# Report: step REP2 (does a generated query match the term that the user supplies?)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-REP2.md` · New modules `Cleap/Bridge/REP2Alike.lean`, `REP2Follows.lean` · Tests `Cleap/Tests/REP2Follows.lean`, `REP2Labels.lean`, `Cleap/Bridge/E5Fixtures/Follows.lean` · Measurements `scripts/rep2/measure.lean` · Trace `doc/trace/REP2.md`

## 1. Answer

**There is now a command for it.** `#logic_follows q against e as name` proves

`q.name : ∀ n, Follows (Own.outputs a) (q.L n Supply.root) e n`

for the closed query `q`, as generated, and the closed term `e : Tm [] a`. Traces, places and counts then follow by the theorems of REP1.

**Hardly anything is proved for each query.** One theorem, `program_alike`, holds for every term of the language: its translation into the owners' types has the shape of the reference. A query then needs one equation, that `q.L` is that translation, which the kernel checks by computation with the level a variable.

| Request | Outcome |
| --- | --- |
| `gShared` against `p4`, `gTwo` against `p5`, `gBoth` against `twice`, `gNested`, `gParam`; choices of pairs; an unused shared choice; the pair of pairs `whole` | proved, every level |
| `gShared` against `p5`, `gBoth` against `p5`, `gTwo` against `twice`, `whole`'s query against the mutant `wholeM`, exchanged places, exchanged bits | refuted, with the place |
| `(coin, false)` against `(false, false) <\|> (true, false)` | no proof found, and no evidence against it |
| a `match` in the query; a projection or an `if` in the term; arguments; another result type; a competing normalizer | not supported, each with its reason |

**Axioms.** None for the general theorem and for what the command adds. `propext` and `Quot.sound` for refutations and counts.

## 2. What it doesn't say

- **That the term is the written program.** The report shows the term and its labels, and says that they are taken as given.
- **That an unproved request is wrong.** Only "refuted" says so, and it rests on `not_follows`. "No difference was found" is no agreement, and never becomes a proof.
- **That a search ends.** Counts keep the premise about the node budget.
- **Anything about the generator as a whole**, about eligibility for a capsule, or about fields of a pair whose whole value was compared.

## 3. The acceptance tests

All are in `Cleap/Tests/REP2Follows.lean` unless another file is named.

| Test | Evidence |
| --- | --- |
| T1 | `SharedClaim` and `TwoClaim` are written by hand, with the normalizer from instance resolution and the outputs by name. The command's theorems have those types. `shared_counts` has the diagonal once and the mixed pairs never; `two_counts` has each pair once. `shared_exact`: at 2 nodes one answer and the cut flag, at 3 two answers and no flag. `two_exact`: at 6 nodes three answers and the cut flag, at 7 four and no flag. Both hold at every level. |
| T2 | `gBoth.follows`, `gNested.follows`, `gParam.follows`. The events of `twice`, `p5` and `p4` are at sites `[1, 1]`, `[1, 2]` and `[1]`. The traces of `twice` and `p5` are the same, and still `gBoth` against `p5` is refuted, since the identities differ. |
| T3 | `diagonal_counts` excludes both mixed results. `gOutside.follows` is REP3's example B, for the full pair only. |
| T4 | `relabelled_follows`, `relabelled_places` and `read_off` in `REP2Labels.lean`. The exchanged lift is refuted against `p5`. `whole` and `wholeM` have the same list of traces, and the command refutes the wrong one. `unused_count` has one answer without a decision. |
| T5 | The competing normalizer is refused. `crossed` exchanges the bits and passes its own round trip; `crossed_follows` proves the wrong term with it, and `crossed_sem` shows that it fails the semantic check. `gFst` is refused by the name of its `match`. `E5Fixtures/Follows.lean`: an injected failure leaves nothing, and the retry adds one declaration; a request records one theorem. |

**The semantic check.** `Own.outputs_sem` proves that what `Own.outputs a` writes for a value means that value under every valuation, for every type of the language. The command always uses `Own.outputs`, so a client can't get the crossed reading from it.

**A choice between pairs.** `InStep.choice_pairs` proves the missing lemma against the real owner, at any map: the same identity and alternatives are asked for, a decision that picks none fails on both sides, and picked alternatives are compared in their order.

## 4. Labels

The same `gTwo` follows `p5` and `p5` with its labels exchanged, because the translation doesn't read labels when it allocates an identity. Compared with `twoSites`, places fixed by hand, the events of `p5` agree and the first event of the relabelled term is at 2 where 1 is expected. Places that are read from the supplied term agree in both cases, and so say nothing. Labels needn't be distinct: `twice` has one label for two runs.

## 5. Where a proof stops, and which law is missing

A failed request walks through the two values and names the first place where they part, with both sides, such as "in the first field, then the second field".

| Shape | Missing law |
| --- | --- |
| The function `q.M1.L` that the generator writes for a `match` or an `if` | that this function keeps `Alike`, at level zero and at a successor, for each constructor of the scrutinee |
| `p.1`, `p.2` or `if` in the term | none in the general theorem, which covers them (`Alike.fstO`, `sndO`, `ite`); the command refuses them, because they belong to step REP3 |
| A pair of choices against a choice of pairs | that the two ask the same when the whole pair is asked for. It is false of the second field alone, so it can't be a rule of `Alike` |
| A query with arguments | a relation between the arguments and an environment of the term, and `Follows` for open terms |
| Unknowns, guards, recursion | the source language has no such terms |

The smallest reproducers are `gFst` against `runT`, and `gInside` against `outsideT`.

**What an independent reader of the written query would have to establish.** It would read the definition `q` itself, not `q.L`, and return a term of the language. It would have to show four things: each written choice has its own label, tied to its position in the source; a `let` is shared and a definition runs afresh, as written; the order of sites is that of the text; and what it can't read is refused. Only then would a proof of `Follows` speak about the program that was written.

## 6. Measurements

One run of `lake env lean scripts/rep2/measure.lean`, four cores, Lean 4.36.0. These are observations and prove nothing. The kernel's time is the median of five checks of the finished theorem. The command's time includes elaboration and one check.

| Proof | Nodes | Distinct | Kernel | Command |
| --- | --- | --- | --- | --- |
| `gShared`, by hand (REP1) | 553 | 48 | 4.5 ms | |
| `gShared`, by the command | 35 | 10 | 3.1 ms | 21 ms |
| `gTwo`, by hand (REP1) | 303 | 44 | 3.5 ms | |
| `gTwo`, by the command | 35 | 10 | 2.4 ms | 15 ms |

The size of a proof doesn't depend on the query. Three families of growing queries:

| Family | Size | Generator | Kernel | Command |
| --- | --- | --- | --- | --- |
| Choices nested to the right | 8, 16, 32 sites | 0.3, 0.6, 2.4 s | 6, 11, 34 ms | 31, 57, 168 ms |
| A complete tree of choices | 15, 31, 63 sites | 0.8, 2.1, 8.1 s | 11, 23, 51 ms | 58, 109, 222 ms |
| `let x2 := (x1 <\|> x1); let x3 := (x2 <\|> x2); …` | 8, 10, 12 bindings | 1.0, 4.3, 18.6 s | 22, 21, 25 ms | 0.6, 1.6, 6.4 s |

**Shared bodies are expanded again and again, but not by the kernel.** In the last family the time of the existing generator and of the command doubles with each binding. The kernel's hardly grows. The command's first version asked `Meta.isDefEq`, and took 15.5 s at 12 bindings. It now asks the kernel. The rest comes from `addGenTheorem`, which every generator uses and which checks each proof with `Meta` before the kernel does. I left that function as it is.

**Limits.** A difference is looked for at level 2 and up to six decisions deep. The walk goes 100 constructors deep. The largest queries tried are those in the table.

## 7. Design choices that could have gone otherwise

- **A proof built rule by rule for each query.** It would accept some programs that are right but not equal by computation. It would also be longer, and would have to follow the generator's changes. With the general theorem the command only has to find an equation.
- **No cache.** No part of a proof is kept, so none can be used for another environment, supply, level or instance.
- **The command reads the constant `q.L`** and doesn't ask who wrote it. The theorem is about that constant.

## 8. Trusted inputs

The supplied term with its labels, the definitions of `Follows`, `Own.outputs` and the source evaluator, and the kernel. The generator and the command aren't trusted.

## 9. Proposal

A rule for generated `match` functions, one lemma for each function, as in the first row of section 5. It fits best after REP3, whose proofs by hand give its shape. A cheaper check in `addGenTheorem` would remove the doubling of section 6 for every generator; that function is outside this step.

## 10. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `68e2d39` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1832 jobs, no warning |
| `lake test` | passed: 36,608 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage --repin`, then `lake exe coverage` | 5 new pin files, none changed; then passed: 35,840 pairs in 750 modules, 590 pin files agree |
| `lake exe inventory` | passed: 811 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed on the committed files. Three of them read `git ls-files`, so my first run, before the commit, didn't see the new files; CI then found a guard in `REP2Follows.lean` that `check-guard-order.sh` refuses. I rewrote it, and built that module and its three clients again |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `c` | passed (11 and 7 files) |
| `scripts/test-checks.sh b` | the first nine files passed; the last, `153-I21-value-readers.sh`, objected to a line of `scripts/rep2/measure.lean`, and passed once I had changed it |
| `lake env lean scripts/rep2/measure.lean` | section 6 |

One of the new pins records a gap that was known before: the generator has no key lemmas for a pair with a pair field, and `gWhole` is such a pair.

Left to CI: the integration scripts' self-tests and `mypy`. This step doesn't change those scripts.
