# Report: step REP145 (annotations at the reader boundary)

28 December 2026 · Claude for Timothy Barbour · Brief [REP145](../TASK-LEAN-AFTER-1258.md) (PR 1314) · Base `be9e3a71` (PR 1312), which has [REP134](REPORT-REP134.md) (PR 1275) · Lean 4.36.0 · New module `Cleap/Bridge/REP145Copy.lean` · Tests `Cleap/Tests/REP145Queries.lean`, `Cleap/Tests/REP145Client.lean` · Sweep `scripts/rep145/sweep.lean` · Trace [REP145](../trace/REP145.md)

**Adopted.** Tim chose on 28 December 2026 to change the public reader as proposed here. Sections 1 to 7 describe the experiment before that, and section 8 the change. The patches named below are in the [commit of the experiment](https://github.com/trbarbour/cleap/tree/2f1f8e1f75c9192895e1fd256fcde312477749ca/scripts/rep145), as are `case%` and `entry%`.

## 1. Answer

**One case for annotations in `source%` is enough for the nested queries of REP134, but it isn't the best place.** Taking the annotations off where the reader takes up a definition reads more, and its refusals are right in every test.

| Way | Nested queries | Match in a called definition or recursion | Match below a pair | Refusals |
| --- | --- | --- | --- | --- |
| `source%` as it is | refused | refused | refused | hides the reason |
| `case%`: one case, 1 line | read | read | **refused, with a wrong reason** | the reason, but for that one |
| `entry%`: at the entry, 4 changed lines and a function of 3 | read | read | read | the reason |
| `nested%`: REP134's wrapper | read | **refused** | read | can name `q.bare`, which nobody wrote |

* **All old queries stay the same**, term for term, by every way.
* **All annotations are safe to ignore** for the meaning, since Lean's kernel ignores them. The only one that occurs is `save_info`.

**Proposal for Tim, not applied:** `scripts/rep145/entry.patch` with `scripts/rep145/tests.patch`, if nested matches should be read by `source%`. The whole library passes with them, and the build takes as long as before (section 7). The public reader is unchanged.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How the ways were compared

* **The copies are made from the reader's own text** when `REP145Copy.lean` is built. `reader_copy` makes the edits in the text of `Extract.lean`, declares the result in a namespace of its own, and gives it a token of its own. An edit that doesn't fit at exactly one place stops the build. So a copy can't fall behind the original, and it differs in the edits only.
* **`same%`** is a copy without an edit. It agrees with `source%` everywhere, words included, so the copying itself changes nothing.
* **The copies don't reach the commands.** Those ask the public reader through a hook, and the copies don't set it (`hooked`).

## 3. The tests

**The nested queries.** For the seven of REP134, `case%`, `entry%` and `nested%` give one term, by `rfl` (`nested_terms`, `entry_terms`). The form with a name in place of the nested term gives the term of `source%` (`named_terms`).

**The labels.** For six of them and the named form, REP124's `late_agreement%` proves that the generated program follows the text of `entry%`, with the generator's own labels. The seventh, with a bit from outside, has the term that REP134 proved this for. The prover is unchanged, so the reader isn't trusted, and no new assumption about the generator enters.

**Where the ways differ:**

* **A called definition or recursion** (`caller`, `runner`): the wrapper takes the annotations off the query's own term only, so it meets them again in what the query calls.
* **Below a match on a pair** (`fieldFirst`): the reader allows such a match if its body looks at a field first. That test looks at the shape of the body, and the annotation hides it. So `case%` says that the body doesn't look at a field first, and it does.
* **Where the body really doesn't** (`fieldLater`), all ways refuse.

**Old queries:**

| Queries | Number | Read by `source%` | With an annotation | New with `case%` | New with `entry%` |
| --- | --- | --- | --- | --- | --- |
| of the modules that the test imports | 49 | 28 | 14 | 14 | 15 |
| of the library and all its tests | 1,975 | 1,483 | 27 | 27 | 28 |

"New" counts the refused queries for which a copy says something else: a term, or a better reason. No query that was read is read differently, and nothing changes for a query without an annotation in it or in what it calls.

* **13 of the 28 are older than REP134**, in the tests of REP6, REP8, REP11 and REP67. The copies read all of them.
* **The wrapper says something new for 59.** Besides the queries with annotations these are refusals with its own name `q.bare` in them, such as that of `hidden`.

**Annotations everywhere.** Each query's term gets an unknown annotation around every part, also around functions and binders. There are 47 without the recursions.

| Way | Same result as without them |
| --- | --- |
| `source%` | 0 |
| `case%` | 1 |
| `entry%` | 46, and the last refusal differs in the name of the query only |
| `nested%` | 44 |

Lean itself doesn't put annotations at such places today. The test shows which way depends on where they are.

**Malformed binders** (`byHands`): a suspension and an alternative that use the variable that they must not use, a `let` of a function, and an unknown constant. `entry%` refuses each in the words of `source%`, with and without annotations.

**Refusals:**

* **The reason:** for a nested match on two scrutinees `source%` says "unsupported construct" and shows the outer match, which is fine. `entry%` says that only one scrutinee is allowed and shows the inner match.
* **The place** in the file is the same as before. `save_info` holds no place, so none is lost.

## 4. Which annotations are safe

* **For the meaning:** every one. Lean's kernel ignores annotations, and it was asked for each annotated term of the test.
* **For the generator:** it looks through annotations already. Its own mark for a call is used while it writes a program, and no declared query has one.
* **For the editor:** `save_info` is used by Lean before the definition is stored. The reader made no use of it.

## 5. What is not claimed

* **`entry.patch` was built into the whole library, on a private copy only** (section 7). `case.patch` wasn't.
* **Other commands** that ask the public reader would see more queries too. All their tests pass with the patch, but none of them has a new test for a nested match.
* **First unmet obligation:** the agreement for the queries with a call. `late_agreement%` has no rule for calls, so `caller` and `runner` are read and not proved.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,494 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 104,139 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI. Its first run found two places in the client file that read a skeleton by `value?` (check RD1); they use `valueOrProof?` now, and a missing skeleton is an error.

```text
lake build Cleap.Tests.REP145Client
lake env lean scripts/rep145/sweep.lean
```

The second command needs the whole build and takes about 40 seconds. The three modules are registered as examples, by their own entry files. The queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.

## 7. The whole library with `entry.patch`

A separate worktree of the base, with `scripts/rep145/entry.patch` applied to the public reader. It isn't pushed.

* **Without other changes** the build fails in three test files, and only there: `Cleap/Tests/REP76Client.lean`, `REP124Client.lean` and `REP134Client.lean`. Each pins that a nested match is refused, and it is now read.
* **With `scripts/rep145/tests.patch`**, which turns those refusals into positive tests, all pass: `lake build --wfail` (3,488 jobs), `lake test`, `lake exe coverage` and `lake exe inventory`.
* **More than the reader changes:** `agreement%` and `late_agreement%` ask the public reader, so they take nested matches too. No other pinned message of the library changed.
* **Build time: no measurable change.** The 125 files of `Cleap` that name the reader and are the same in both trees were compiled with and without the patch, one after the other, in two rounds. Together they took 732.0 s without and 733.6 s with it in the first round, and 655.9 s and 656.3 s in the second (CPU time). That is 0.2% and 0.1% more, below the 10% by which the rounds differ. A whole build without the patch wasn't timed beside it.

An earlier version of this report said that one test file would change. That was read off the text; the build found three.

## 8. The adopted change

* **`source%` reads a match inside another match**, and so does everything that asks it. `Cleap/Bridge/Extract.lean` has the change of `entry.patch`, and the three test files have that of `tests.patch`.
* **The tests of this step** compare `source%` with `old%` now, a copy of the reader without the change. `case%` and `entry%` are gone. The numbers are those of section 3: of 21 refused queries, 15 are read or refused for a better reason, and the 28 others are read as before.
* **`nested%`** (REP134) asks the public reader for the query without annotations. So it now also reads a nested match in a called definition.
* **The other commands** (`Cleap/Tests/REP145Commands.lean`):
  * For a nested query on numbers, `#logic_print`, `#logic_pairing`, `#logic_derive_claims`, `#logic_graph`, `#logic_graph_sound` and `#logic_graph_covers` all succeed. The search is proved correct for what the reader says (`nestedN.correct`; `propext` and `Quot.sound`).
  * `#logic_pairing` and `#logic_graph` still refuse a result that is a bit, and `#logic_pair_source` a pair with a recursive field. The words are those for the same query with a name for the inner match.
* **Not tested on nested matches:** `#logic_claims_table`, and the experimental readers of REP125 and REP135.
* **Checks:** with success, on `d131e82a` with this change: `lake build --wfail` (3,588 jobs), `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts of section 6 and `scripts/rep145/sweep.lean`.
