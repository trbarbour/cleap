# Step M195: what is measured, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-1440.md`, M195. Base: main 9af8c368 (#1504), where `#logic_neg_confirm` has step M176A's reader. No command, reader, limit or rule changes here.

**Frozen results stay.** Step M176A's conditions 3 and 4 failed: evidence that is left to Lean took 1.083 of the time before, with 1.03 allowed, and six medians were over 100 ms slower. Nothing measured here replaces that. The new figures stand beside it.

**The question.** Is the command slower than it was when the reader hands the evidence over to Lean? What do reading, elaborating and the kernel's check take, each? Is what an editor shows right at long evidence, and how long does it wait?

**A trial came first**, on 28 days with two rounds, to see that the programs work. It showed 1.0 ms for the reader's look, about 235 ms for Lean's elaboration against 14 for the reader's, about 235 for the kernel's check, the same hover and definition at 494 places, and a shorter wait after an edit. So the conditions below aren't blind for that request.

## Terms and answers (`Cleap/Tests/M195Tests.lean`, in the build)

The term, message, statement, axioms and proof from `#m176_before`, which leaves all evidence to Lean, and from `#logic_neg_confirm`:

- `macro_rules` and `elab_rules` for each kind of notation that the reader takes for granted: `scoped`, in its namespace, before the namespace is opened, opened, and after; and `local`;
- notation that is added beside Lean's own, and a `scoped` instance;
- a computed part first, in the middle and last, also in evidence of 33 and 41 lines, in wrong evidence, and under redefined notation.

## Times (`Split.lean`)

Ordinary limits. One round isn't counted. The way that comes first changes in each round.

- **cohort**: step M176A's 13 long requests with a call as the last word, so the reader sees everything and then hands over. The whole command as a user gives it, 12 rounds in two processes. Three ways: the command as it was, the command now, and **the command as it was a second time**. The second time is a control: it differs from the first by scatter alone. Reported: step M176A's own figures (the sum of the medians, and the medians over 100 ms slower) for each three rounds, as many as it had, and for all; and the paired differences for each request.
- **look**: what the reader does before it hands over, alone, 20 times.
- **parts**: request, evidence, the kernel's check, and the rest, for the same text elaborated by Lean and by the reader, 6 rounds. For evidence that is written out also the reader without anything for an editor. Heartbeats, which count allocations, for the evidence.
- All of it also for six **new requests** that no step has measured (`requests.py`).

## Editor (`editor.py`)

Lean's server with 28 and 100 days, 9 exams, and the dense request with 90 unknowns. For the command before and now, and for a command whose reader tells an editor nothing, as a control:

- hover and definition at all places of the first and the last line and at 300 others, taken at random with a fixed seed;
- whether the hover at a number says this number and its type; the uses of each constructor, against their number in the text;
- the wait for each hover, the wait until the file is checked after an edit (6 edits), and memory.

## Conditions

1. The same term, message, statement, axioms and proof everywhere.
2. M176A's limits are applied again, 1.03 together and 100 ms for each median, over all 12 rounds. Whether they hold is reported with the control beside them. If the control breaks a limit too, the limit can't tell the two commands apart on this machine.
3. The look takes at most 1% of the whole command for each request.
4. The kernel's check takes the same either way: 0.95 to 1.05 together.
5. An editor gets the same hover, definition and uses everywhere, and the control is seen to differ.
6. The median wait for a hover, and that after an edit, are at most 1.1 of those before, for each of the four requests.
7. Each median over 100 ms slower is named, whatever it is.

Budget: two hours.

## Added after the counted run

The kernel's check of the reader's term had a median over 100 ms above that of Lean's for 10 exams (+746 ms), and for 95 days without anything for an editor (+346 ms). The two terms are equal, so I counted what the check allocates, for both requests (`beats.tsv`). `Split.lean` records this only since then.
