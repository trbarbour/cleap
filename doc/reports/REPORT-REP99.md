# Report: step REP99 (can the source text show that choices have labels of their own?)

27 December 2026 · Claude for Timothy Barbour · Brief REP99 of the work packages after #976 (`TASK-LEAN-AFTER-976.md`, #1017) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Lean 4.36.0 · New module `Cleap/Bridge/REP99Labels.lean` · Tests `Cleap/Tests/REP99Pieces.lean` · Trace [REP99](../trace/REP99.md)

## 1. Answer

**Yes, by a check of each piece alone: give each supplier a range of numbers.** In the language of step C6 a choice carries a number, its *label*, and a run shows it. If the environment takes its labels from one range and the pieces from another, no piece has a label of the environment. This stays so when programs are put in for names, and every run shows it.

**Different labels within each piece are not enough.** Two suppliers can each number their choices 1, 2, 3.

| Claim | Status |
| --- | --- |
| Disjoint ranges give the avoidance that steps REP18 and REP87 (#1007) ask for | proved (`within_avoids`) |
| Two pieces have no common label exactly if there are two such ranges | proved (`regions_iff`) |
| Putting programs in for names makes no new label, and keeps the ranges | proved (`fill_labels`, `fill_within`, `fill_avoids`) |
| A run shows only labels of the text | proved (`seen_in_text`) |
| Step REP18's one test for all environments needs no premise on labels | proved (`one_test_next`) |
| Two pieces that agree with labels moved out of the way agree with the labels they have | proved, for each client (`of_apart`, `of_apart_code`); the converse is false (`not_back`) |

**Axioms:** `propext` and `Quot.sound` at most, pinned for five theorems.

## 2. Three disciplines

| Rule | Looks at | Enough? | After copies are put in |
| --- | --- | --- | --- |
| Each piece has labels of its own range | one piece | yes | kept |
| All labels in the whole program are different | the whole program | yes (`distinct_avoids`) | lost |
| All labels in each piece are different | one piece | **no** (`distinct_each`) | lost (`copies`) |

So the range is the rule that separate suppliers can follow. It allows two choices with one number in one piece (`same_number`), which does no harm here.

**Nothing in the source language enforces it.** Any two choices can have one number. I assume nothing about CLeaP's generator, and haven't looked at its numbering.

## 3. The cases of the brief

* **A private toss** (`private_toss`): with a label of the piece's range it is told from the environment's coin. With the environment's label the check refuses it.
* **An alias** (`alias`): `x` has no label and is in every range. Its run does show the environment's label. That is right, as the choice is the environment's.
* **A repeated run** (`repeated_run`): the label is once in the text and twice in the run.
* **Two choices with one number** (`same_number`): fine within a piece, see above.
* **Code from outside** (`code_outside`): if the piece calls code that the environment supplies, the text of the piece says nothing about it. The check has to include the code. For a shared name this isn't needed, since its choices are the environment's.
* **Code that never runs** (`never_run`): its labels are in the text and in no run. So the check can refuse a piece that is fine.

## 4. Renaming

**Both programs renamed alike** agree as before, if no two labels become one (`moved_both`, step REP20). **One of them renamed** is another observation, since a client sees labels (`moved_alone`).

**In between: move the labels of the two pieces only**, and keep those of the environment and the client. This is `apart n`. It gives the pieces a range of their own, whatever they had (`apart_next`).

* If the pieces agree after the move, for some environment and client, they agree there as they are. The way back maps labels together, and that keeps agreement.
* The converse fails for a single client. In an environment that tosses at label 1, `x` and a coin with the label 1 look the same if only the result is asked for. After the move they don't (`not_back`).
* **Not known:** whether the converse holds if the pieces agree for all clients of that environment. This is close to what step REP87 left open.

## 5. Consequences

* **Step REP18.** There the environment of the test is ours to choose. `next` computes a label that neither piece has, so the one test decides all environments and clients for any two pieces of a bit. `every_client` does it for two pieces that may have the environment's label.
* **Step REP87** (#1007, not in this base). Its premise is word for word the conclusion of `within_avoids`. With `of_apart_code` the nine tests should also say *yes* reliably for pieces that do share a label: move the pieces, and run the tests. If they pass, the pieces agree for every client. If they fail, that alone decides nothing. This isn't formalised here, and is a first step for REP103.

## 6. Recommendation

* A supplier of pieces should state the range of its labels, and the check `Within` should run on each piece. It is linear in the text.
* If a piece doesn't follow the rule, move it with `apart` before a test, and don't report the moved labels as those of the source.
* No change to the generator, a command or a default is proposed.

## 7. Limits

* `fill` puts a copy at each use. For a shared name that isn't the same program: one coin becomes two (`copies`). The theorems on `fill` are about labels, not about results.
* The check can refuse more than it must (`never_run`).
* **First unmet obligation:** the converse in section 4 for all clients of one environment.
* **Trust.** As in steps REP18 to REP87: the theorems are about C6's source language, not about CLeaP's generator (REPORT-C6).

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP99Pieces
```

**Shared files changed:** none. The two modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
