# Report: step REP6 (does a generated `match` on a pair do what the source term says?)

24 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-451.md`, REP6 · Started from `e9da3fd` · New modules `Cleap/Bridge/REP6Match.lean`, `REP6Follows.lean` · Tests `Cleap/Tests/REP6Match.lean`, `Cleap/Bridge/E5Fixtures/FollowsMatch.lean` · Measurements `scripts/rep6/measure.lean` · Trace `doc/trace/REP6.md`

## 1. Answer

**Yes, for one `match` on a known pair of bits that returns a field, and the proof is automatic.** `#logic_follows_match q against e as name` proves

`q.name : ∀ n, Follows (Own.outputs a) (q.L n Supply.root) e n`

for the closed query `q`, as generated, and the closed term `e`. It also proves one helper, `q.name.reads`: at every level, the function that the generator wrote for the `match` satisfies the five equations of `Reads` (step REP3), with the arm that the query passes.

| Request | Outcome |
| --- | --- |
| Both fields of `(coin, false)` and of `(false, false) <\|> (true, false)`, by `match`; `gFst`, `gSnd`; a shared choice in both fields; the `match` as a field of the result; its result shared | proved, every level, one helper each |
| `p.2` without a `match`; `gShared` | proved, every level, no helper |
| A swapped consumer; a term whose choice has another number; the second field of the pair with the other shape | refuted |
| The first field of the pair with the other shape | no proof found. The claim is true (`fstOut_in`) |
| An arm that uses an outside name or returns no field; two `match`es; a `match` on something else than a pair of bits; `if`; arguments | not supported, each with its reason |

`#logic_follows` (step REP2) is unchanged.

**Axioms.** None for the general theorem and for what the command adds. `propext` and `Quot.sound` at most for refutations, rounds and counts.

## 2. How the two earlier steps are joined

**From shape to exposure (item 1).** By induction on `AlikePair R S`, with failure, cut and every alternative of a choice:

| Theorem | Says | Needs a normalizer? |
| --- | --- | --- |
| `AlikePair.known`, `knownRef` | no unknown stands where a constructor is asked for, on either side | no |
| `AlikePair.exposes` | the constructors are exposed in step at every map, with `R` and `S` on the fields | no |
| `Alike.exposes_fields` | the same with what probes of the fields ask | the owners' (`Alike.inStep`) |
| `AlikePair.first_step`, `second_step` | REP3's `Exposes.consumer` for each field, for any consumer that reads it | that the probes of bits follow choices (`follow_bit`, `follow_refBit`) |

**The command uses a stronger form.** `AlikePair.consumer`: if two consumers satisfy `Reads` and `ReadsRef`, and what they go on with is alike, then their results are alike. This speaks of values and not of one map. So it also holds where the result of the `match` is shared or stands in a field, as in `inside` and `sharedResult`. REP3's rule gives a step only for the result of the consumer itself.

**One theorem for all terms.** `matched M` is the owners' translation in which given functions `M` stand for `.fst` and `.snd` of a pair of bits. `matched_alike`: if they satisfy `Reads`, the translation of every term is alike to the reference. A query then needs one equation, that `q.L` is this translation. The generated function stands on both sides of it, so the kernel compares the equation without unfolding the `match`, at a variable level.

**The function isn't assumed to be the owner's projection.** They differ: on an unknown pair at level zero one is cut and the other opens it (`hole_zero`, `not_owner_projection`). `Reads` speaks of known pairs only, and `AlikePair` has no rule for an unknown one.

## 3. Evidence for each item

Tests are in `Cleap/Tests/REP6Match.lean` unless another file is named.

| Item | Evidence |
| --- | --- |
| 1 | Section 2. The two examples "the same step by exposure" apply `first_step` and `second_step` to generated clients |
| 2: five equations at zero and successor | `reads_levels`; `sndOut.follows.reads` has the type that is written by hand in the test |
| 2: all-level theorem, registered | `sndOut.follows` and the others; `#registration_check` in the fixture |
| 2: fast path | `openSnd`, `gShared` |
| 3: inside and outside, both fields | `sndOut`, `sndIn`, `fstOut`, `fstIn` |
| 3: rounds, at every level | `second_rounds`: outside three nodes and two answers, cut at two; inside one node and one answer, cut at none. `first_rounds`: three nodes in both, cut at two. Both come from the steps at reached maps, by `Follows.roundOf_eq` |
| 3: counts | `second_counts`: `false` twice and once |
| 3: swapped consumer | `swapped`, whose fields have different values; and `fstOut` against `.snd` |
| 3: changed site | `gSnd` against a term without the unread choice |
| 3: whole pairs only | `wholeIn` follows both terms (`wholeIn_out`); `sndIn` follows only one (`sndIn_out`) |
| 3: hole at zero | `hole_zero`, `hole_fails` |
| 3: three kinds of failure | "refuted", "not supported" and "no proof found" are different messages, pinned |
| 4: rollback and retry | `E5Fixtures/FollowsMatch.lean`: a failure after both declarations, and one between helper and theorem. Each leaves nothing, and the retry adds two. A refuted request, whose helper was proved, leaves nothing either |
| 4: the consumer of the constructor | `seenOut_step`, for any alike pairs and whatever relations hold of their fields. The command refuses it, since C6's language has no term for it |

## 4. What it doesn't say

- **That the term is the written program.** The term and its labels are taken as given, as in REP2. That question is REP7's.
- **That an unproved request is wrong.** `fstOut` against the first field of the other pair shows a true claim without a proof. Its two pairs have different shapes.
- **Anything about unknown pairs, guards, recursion, several arms or nested `match`es.** They have no rule here.
- **That a search ends**, except for the rounds computed above.

## 5. Missing laws

| Shape | Missing |
| --- | --- |
| Two `match`es on pairs of bits | nothing in the theory if they return different fields. If two functions stand for the same projection, `matched` would have to choose between them at each place |
| A `match` on a pair with a pair field | `Matchers` at other types. The proofs are the same; the brief admits pairs of bits |
| An arm that computes or uses outside names | a term for the arm, and `AlikePair.consumer` with a continuation that isn't a projection. The lemma allows it; the translation has only projections |
| `if` | the same for a type with two constructors (`gIf_follows` in step REP3 is one case) |

## 6. Measurements

One run of `lake env lean scripts/rep6/measure.lean`, four cores, Lean 4.36.0. They prove nothing. The kernel's times are medians of five checks; the others are single runs.

**Helpers.** One for a query with a `match`, none without. The helper has 547 nodes, 27 of them distinct, and takes the kernel 1.0 ms, whatever the query. The theorem has 41 nodes, and 27 without a `match`.

| Query | Size | Generator | Command | Kernel, helper | Kernel, theorem |
| --- | --- | --- | --- | --- | --- |
| `match` on nested choices of pairs | 1, 4, 16 choices | 464, 462, 578 ms | 29, 41, 101 ms | 1.0, 1.0, 1.1 ms | 2.9, 5.8, 18.2 ms |
| the same with `p.2` | 1, 4, 16 choices | 75, 99, 203 ms | 17, 31, 87 ms | none | 2.8, 5.8, 17.5 ms |
| `match` on a pair of a value that is shared `k` times over | 6, 8, 10 bindings | 1.0, 2.3, 9.7 s | 0.2, 0.8, 3.2 s | 1.1, 1.0, 1.1 ms | 13.8, 18.3, 21.9 ms |

The `match` adds 12 to 14 ms to the command. The growth in the last row is the one that REP2 found outside the kernel, and step I24 studies it.

**Limits.** A difference is looked for at level 2 and up to six decisions deep, as in REP2.

## 7. Trusted inputs

The supplied term with its labels; the definitions of `Follows`, `Own.outputs` and the source evaluator; the kernel. The generator and the command aren't trusted: which field an arm returns is read by the command, and proved in the helper.

## 8. Recommendation

Keep the command experimental. If it is adopted, join it with `#logic_follows`: it takes every request that one takes, by the same path. The next extension that needs no new theory is several `match`es that return different fields.

## 9. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `e9da3fd` plus this step. The text checks ran with the new files added to git, which three of them need in order to see them.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1856 jobs, no warning |
| `lake test` | passed: 36,900 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage --repin`, then `lake exe coverage` | 5 new pin files, none changed; then passed: 36,938 pairs in 762 modules, 601 pin files agree |
| `lake exe inventory` | passed: 823 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check`, `python3 scripts/value_readers.py` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed (11, 10 and 7 files) |
| `lake env lean scripts/rep6/measure.lean` | section 6 |

One new pin records a gap that was known before: the generator has no key lemmas for a pair with a pair field. `nested` and `ofPair`, two queries that the command refuses, have such pairs.

Left to CI: the integration scripts' self-tests and `mypy`. This step doesn't change those scripts.
