# Report: step REP23 (which continuations distinguish residual pairs?)

25 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-554.md`, REP23 · Started from `699aec0` · New module `Cleap/Bridge/REP23Residual.lean` · Tests `Cleap/Tests/REP23Separate.lean` · Trace `doc/trace/REP23.md`

## 1. Answer

**The tests of the visible fields decide the joint relation, and nothing beyond it.** Two programs that return a pair of bits have the same joint relation exactly when, after every list of tests `field = bit`, both still have an answer or neither has (`rel_iff_tests`). One test for each field is enough (`rel_iff_two`). A single test isn't: the pair `(u, u)` and the pair `(u, v)` pass the same single tests (`one_test_fails`), and "second field `1`, then first field `0`" separates them (`two_tests_tell`).

**No new type was needed.** The source language `Cleap.Source` already has pairs whose fields read unknowns under a condition. The theorem holds for every closed source program of the type "pair of bits", including programs with choices, failure and recursion.

**For most pairs the relation decides every source client too.** If every incomplete result of both programs extends to an answer (`Whole`), the same relation means the same answers for every client `let p := e; t` (`every_client_iff`). The client may read one field, read again, choose, guess unknowns of its own and recur.

**There are three limits, each with a small example.**

1. A client that reads **one field only** sees more when the other field can fail. `(zero, failed)` and `failed` have the same relation, the empty one, and pass the same tests, but the first field of the former can be read (`lazy_tells`). This is why `Whole` is a premise. The brief didn't mention this limit.
2. A client that **counts valuations** of the private bits sees an unused bit (`count_tells`).
3. A client that is **shown a private bit** sees how it is constrained (`hidden_tells`).

**Axioms.** `propext` only, pinned for the headline theorems.

## 2. Definitions

| Notion | Definition |
| --- | --- |
| **Joint relation** | `Joint e x y`: `e` observes the pair `(x, y)`. One derivation gives both fields |
| **Test** | `field = bit`, for the first or the second field |
| **Refinement** | `refine t e` is `let p := e; (field p =:= bit) &> p`. `refines ts e` repeats it |
| **Whole** | every incomplete result other than `⊥` lies below an answer |
| **Residual pair** | `Residual n`: a condition and two fields, three source terms over the same `n` private bits |
| **Its program** | `r.prog` is `let x₁ := free; …; cond &> (fst, snd)` |
| **Extension** | `r.Ext σ x y`: the valuation `σ` satisfies the condition and gives the fields the values `x` and `y` |

`Residual` only names the parts of a source program, so that valuations can be spoken of. It isn't a second meaning: `Residual.rel_iff` proves that the joint relation of `r.prog` is "there is an extension". The same valuation serves the condition and both fields.

## 3. The theorems

**Refinement.** `rel_refine`: refining keeps the relation and removes exactly the pairs that fail the test. `rel_refines`: repeated refinements keep the pairs that pass every test. They compose as programs, by `refines_append`. The order and repeated tests don't matter (`refines_congr`). All tests on one binding give the same relation as one binding for each test (`refines_guards`).

**The main theorem.** Forwards, the relation of the refined program is determined by the relation. Backwards, the two tests `first = x`, `second = y` leave an answer exactly when `(x, y)` is in the relation (`hasAnswer_single`). None of the four pairs of tests can be left out of this list (`each_needed`).

**Every client.** A `let` hands the client one incomplete result of `e`. If both programs are whole, the incomplete results are the values below an answer, and so the relation determines them (`Whole.derives_iff`). A residual pair whose fields have a value wherever the condition holds is whole (`Residual.Defined.whole`), and refinement keeps a program whole.

**Refining the condition.** A test can also be added to the condition of the residual pair. This keeps exactly the extensions that pass the test, valuation by valuation (`Residual.ext_refine`), and gives the same relation as the client's refinement (`Residual.refine_prog`). It needs fields with at most one value under each valuation (`Fixed`), since the condition runs the text of the field again. With a field that chooses, it fails (`choice_fails`).

**An unused private bit.** If a residual pair has one private bit more and ignores it, each extension occurs once for each value of the bit, and the relation is the same (`Unused`, `Unused.sameRel`, `Unused.twice`). `Unused` is a condition on the extensions. A check on the text of the terms would need a renaming lemma for `Cleap.Source`, which the library doesn't have.

## 4. The connection with running programs

`Cleap/Bridge/PairSource.lean` relates the lifted programs `sharedP` and `twoFreeP` to their source terms. Their answers in the search are the open pairs with one unknown in both fields and with an unknown in each. `rel_answers` proves that wherever such a relation holds, the answers are the joint relation, and `answers_iff_tests` restates the main theorem for the answers of lifted programs. `running` applies it: `sharedP` has the answers `(x, x)` and `twoFreeP` has all four pairs. This is the checked correspondence to an existing client.

`answers` means "a value under some well-typed valuation, at some fuel". The theorem isn't about the list that one search returns.

## 5. The cases

| Case | Result | Declaration |
| --- | --- | --- |
| `(u, u)` against `(u, v)`: projections | equal, all full | `same_projections` |
| the same: one test | not told apart | `one_test_fails` |
| the same: one test for each field | told apart | `two_tests_tell` |
| Second field refined to `b`, then the first field read | `(u, u)` gives only `b`, `(u, v)` gives both bits | `second_diag`, `second_indep` |
| `(u, u)` with an unused private bit | the same relation, and every source client agrees | `padded_clients` |
| the same, counted | `(0, 0)` has two extensions against one | `count_tells` |
| Private bit fixed to `0` against unconstrained | the same relation, told apart when the bit is shown | `hidden_tells` |
| `(zero, failed)` against `failed`, one field read | told apart, with equal relations | `lazy_tells`, `not_whole` |
| The test runs the pair again instead of sharing it | wrong: `(0, 0)` survives the test "second field `1`" | `rerun_fails` |
| The condition runs a choosing field again | wrong: `(0, 0)` survives the test "first field `1`" | `choice_fails` |

The last two are controls on refinement itself. A refinement must bind the pair once.

## 6. What a representation has to keep

- For the answers of source clients that read total pairs, the joint relation is enough. The two projections are not.
- If a client may read one field while the other can fail, the incomplete results are needed as well.
- If a client counts, or is shown a private unknown, the extensions have to be kept beside the relation. The relation forgets both.

So one canonical form can't serve all three. A form that is canonical for the relation has to drop the unused bit, and a counting client needs it.

## 7. What isn't proved

- **Lean clients.** Nothing is claimed about a Lean function that is given the residual pair or the search tree as data.
- **Counts and order.** The observation is a set of values. How often or in which order the search finds an answer isn't part of it.
- **Other types.** The fields are bits. The proof uses only that a value of the field's type can be written as a term and tested, so other finite types should work, but that isn't proved.
- **Necessity of `Whole`.** The example shows that the premise can't be dropped. It isn't shown to be the weakest premise.
- **Clients around the program in other positions.** The client binds the pair by `let`. A hole below other binders isn't treated.

## 8. Acceptance

| Item of the brief | Declaration or test | Trusted besides the kernel |
| --- | --- | --- |
| Finite pair, private environment, condition, one valuation | `Residual`, `Residual.Ext`, `Residual.rel_iff` | the source semantics `Derives` and `Obs` |
| Reuse an existing type; correspondence with a client | `Residual.prog`, `library_pairs`, `rel_answers`, `answers_iff_tests`, `running` | the definition of `answers` |
| Same relation iff the same nonemptiness after every conjunction | `rel_iff_tests`, `rel_iff_two` | nothing more |
| Repeated refinements compose | `rel_refines`, `refines_append`, `refines_congr`, `refines_guards`, `Residual.ext_refine` | nothing more |
| Diagonal, independent, unused private bit, second read | section 5 | the examples as the ones that are meant |
| Failure for hidden witnesses and counts | `hidden_tells`, `count_tells` | the reading of `shown` and `Twice` as such clients |
| No claim for arbitrary Lean clients | section 7 | |

Everything is proved. No enumeration or random search was run, since the claims are for all programs.

This step imports nothing from REP16, REP17 and REP18, which were open when it started. It hasn't been compared with CA15D and REP24, which had no result yet.

## 9. Commands and outcomes

Lean 4.36.0, four cores, 25 December, on this step merged with main at `c316fc6`.

| Command | Outcome |
| --- | --- |
| `LEAN_ABORT_ON_PANIC=1 lake build --wfail` | passed, 2140 jobs |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 41,571 declarations, no violations |
| `lake exe coverage` | passed: 41,953 pairs in 904 modules, 653 pin files agree. This step adds none |
| `lake exe inventory` | passed: 965 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c`, `d` | passed |

`check-forbidden.sh` first refused four comments that used the word `partial`, which it bans in every tracked Lean file. The run before the merge had missed this, since the new files weren't tracked yet. The comments now say "incomplete". The self-tests ran before this change of comments, the other checks after it.

Left to CI: the self-tests of the integration scripts and `mypy`. This step doesn't change those scripts.
