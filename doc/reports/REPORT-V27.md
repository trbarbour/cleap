# Report: step V27 (what a unit runs, and how often)

24 December 2026 · `doc/TASK-V27.md` · All three parts done.

Refusal G3 is lifted for a unit by a theorem about values, and values don't show how often a call runs. This step gives the class's terms an evaluator that records each run, proves that the obligation says of runs what this evaluator does, and lets the validator itself compare the unit's arm with the one written from the term. Both mutants that REPORT-V26 left uncaught are now refused.

## 1. What changed

- **The evaluator (V27.1).** `V27Runs.exec` gives a term's value and its events. An event is a site, whether the call is the recursion's, and the tick at which it runs. `exec_value`: forgetting the events gives the present value. `exec_ticks`: no two events have one tick, so an event is one execution.
- **The lemma (V27.2).** A path gives one alternative for each choice. On a path, the events are exactly the runs that are live there, one for one (`exec_runs`). For a unit with the class's obligation (`obl_runs`): the value is the unit's; each event is at a run that the obligation lists, so a dead site has none; no site runs twice; and each listed run whose arms the path selects is run.
- **A class comes with its lemma (H7).** A class names an obligation that has its lemma (`V27Runs.Says`). The dispatcher compares what the class states with that obligation, and refuses a class that states another. Codex found that the first version of this step didn't compare them.
- **The comparison (V27.3).** The class hands the validator a writer. The validator applies it to the term and the table that it was given, and compares the result with the level's arm as its unfolding equation has it. The two have to be one expression, up to the names of bound variables, metadata, and the mark that makes a `let` print as `have`.

## 2. What is trusted

| | Before | After |
| --- | --- | --- |
| Validator, Lean's kernel, register of generated proofs | Yes | Yes |
| What the class states of a unit (`oblType`), and the dispatcher | Yes | Yes |
| The writer of the arm | Yes, inside the decision | Yes, called by the validator |
| The term made from the source, the reader of the arm, and the comparison of the two | Yes | **No.** They give better reasons for a refusal. A wrong term fails the validator's comparison |
| The class's checks of the other arms, the matcher and the fuel level | Yes | Yes |

**A disagreement with H5.** The brief has the writer trusted in place of the whole decision. The last row stays: the validator compares the one arm that makes calls, and it knows no class. The matcher that runs an arm twice is found only by the class's check of the matcher. The list is shorter than before all the same.

## 3. A hole that the comparison would have had

An operation of the table takes results of calls. If it takes one result twice, a term with one call is written as an arm with two, and the comparison agrees. A trusted function that says this of `V23Tests.sameSite`, whose two calls share a site, would then have lifted the very refusal that G3 is for. I tried it, and it was accepted. The reader of the arm had this check, and the reader is no longer trusted. So the writer now refuses an operation that doesn't use each of its results once, in order. `V27Tests` has the attack.

## 4. Tests

| Test | Result |
| --- | --- |
| T1 | The two mutants (in `V26Tests`): both refused, by the arm |
| T2 | The matcher that runs an arm twice: sites 0, 1 against 0, 1, 1. That the values agree is proved for every term and every reading of its calls |
| T3 | Behind a choice, `List.filter`'s term runs sites 0 and 1 on one path, and 0 and 2 on the other |
| T4 | One call read twice: one event. Two calls: two, also with one site. A delayed call: one for each time that it is run |
| T5 | The pins of `V24Exception` stand as they were: the four units keep the exception, and no other level gains it |

## 5. How far it reaches (H4)

The lemma goes from the term to its events, one step of the recursion at a time. The recursion's own invocations are `Inv`, as in step V23, and no evaluator records them. From the term to the arm it is the comparison that carries it, and for the matcher the class's check. A compiled program's cost isn't meant.

## 6. Choices

1. **Which arms the matcher runs is an argument of the evaluator**, a list for each value of the scrutinee. T2 needs it, and there is still one evaluator. The value doesn't depend on it.
2. **A path fixes the alternative by the choice's identity**, so two selections on one choice agree. `SelectsB` allows more, and everything that runs is among what it lists (`follow_selects`).
3. **The validator reads the arm from the unfolding equation**, as it does the sites, and not from the elaborated definition that the class reads. The level has to have one arm with sites, and no site outside it.
4. **A checked term is read back from its quotation** (`V27Write.checkedTm`), and the answer is quoted again and compared. So a rule has no need to read the source again (H6).
5. **Edited outside the brief's list:** `V24Exception.lean` and `V25Without.lean`, where a checker made by hand needs a writer too. No pinned text moves there.

## 7. Proposal

The class's check of the matcher could go the same way as the arm: the class writes the matcher and the validator compares. The lifter writes one matcher for a Boolean, so there is one text to write. After that only the other arms and the fuel level would rest on the class's own checks.
