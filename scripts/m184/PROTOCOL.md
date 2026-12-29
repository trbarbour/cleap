# Step M184: how much a table's evidence excludes, said on request, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1379.md`, M184. Tree: main 792233c3.

**The question.** Step M177 turned 282 answers of the tables into trees that Lean's kernel accepts. If a copy of `#logic_neg_show` says on request what they exclude, is that right, in the words that the user reads? Does the reply stay as it is without a request? What does shortening the evidence gain or lose? And what does it cost?

**Known before this was written.** Nine requests were tried while the words were written: `gap` 3 and 5, `repeated` 1, `deep` 6 = 5, `M9Client.upTo` 2, `M9Client.part` 5 1 1, `M7Client.parity` 1 and `M7Client.twiceBeside` 1 = 2. After the first look the range of an unknown was put into one condition (`3 ≤ a ≤ 4`), with a proof that it says the same, and
the names of the guards' unknowns were corrected in queries with inputs.

## The requests

Step M177's 2,145 requests about 55 queries, from its own program. For each:

- **the reply** of `#logic_neg_show`, and what `#m184_show` prints without and with the request;
- **for converted evidence, two trees**: the full one, as the table's nodes give it, with all guards, and the short one, without the splits that aren't needed and with the shown guards alone. For each the kernel is asked on its own: does the check accept it, on the original term and on the term with the shown guards only? What does it exclude, how many cases has it?

## Rules

- **Stop** and tell Tim first if an explanation contradicts a result.
- **Byte for byte**: without the request the reply is that of `#logic_neg_show`. With it the reply begins with the same text.
- **The text is read back** by `run.py`, as a person would read it: what is excluded, by which guards, what each shown guard says, and what each case assumes. A program without Lean tries the numbers (step M177's, complete where the guards bound every unknown). A result that is excluded is a failure. So is a guard whose printed text isn't the
  guard at that place in the source, or a number that keeps to the conditions of no case or of two.
- **The 33 requests that step M177's program couldn't cover fully**, because the guards leave an unknown unbounded: the kernel's own statement about the original term is checked once more, by itself, and the program tries numbers up to 40.
- **Every other answer** gets one reason, and the same kind of reason as in step M177's record.
- **Full against short**: is what they exclude the same, more or less? A short tree that excludes less than the full one is a failure.
- A control: the judge gets explanations with a wrong side, a wrong place of a guard and a changed number in a case. How often it notices is counted.

## Time

`run.py time`, one process alone, five rounds in turn: the reply of `#logic_neg_show`, and the explanation alone. The 29 requests that step M177 timed, and every fortieth of the others with evidence. Medians. Without a request nothing more is computed. An explanation whose median is over 100 ms is named.

One JSON line for each request is kept in `runs.jsonl` and in `times.jsonl`.

## Changed after the run

A review found two faults that no request here could show. The guards of a query written by hand lost their unknowns, since those have no names: they are numbered now, as in the rest of the reply. And the answer was elaborated a second time for the explanation, where a limit could have cost the finished reply: it is elaborated once now. All requests were asked and timed
again with the repaired command, and the records are from that second run. No question or rule was changed.
