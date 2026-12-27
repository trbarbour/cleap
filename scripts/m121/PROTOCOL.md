# Step M121: what is measured, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-976.md`, M121. Base d4b040b4. Nothing in the finders, the check or the command is changed.

**The questions.** How long are the derivations that this tree accepts? How far back does a line refer, seen from the line and from the start of the list? How many lines are used more than once? Is there an application whose
derivation has 50 lines or more, none of them padding? What part of the time is reading a derivation, and what part is checking it?

## The corpus

| Part | From | Made by |
| --- | --- | --- |
| `landed` | every theorem and definition of the tree that applies `check`, `checkGuards`, `checkValue` or the command's `Evidence` to a derivation without free variables | `Scan.lean`, read from the compiled modules |
| `m23` | `scripts/m23/derivations.tsv`, 1,469 requests | step M23's elimination |
| `m30` | `scripts/m30/found.tsv`, 1,773 requests | step M30's finder |
| `m88` | step M88's five sets and its family `doubled`, made again by `scripts/m88/run.sh` | the translation, with shared rows |
| `batches` | a bakery that sells the same day, bakes whole batches and lacks one batch of oven time | step M46's finder, as it is |
| `exams` | exams that all clash, with one slot too few, and one guard for each clash and slot | step M46's finder, and where it stops a derivation written by `apps.py` |

Examples (`example : …`) leave no constant, so `Scan.lean` can't see them. Every derivation is worked out again by `lengths.py`, which shares no code with Lean. One that isn't accepted there ends the run.

## Seen and unseen

The tools were written while `batches` ran with 5 to 84 days and `exams` with 2 to 7 slots. `batches` with 70 and 91 days (seeds 6 and 7) and `exams` with 8 and 9 slots were added after that and changed nothing in the
finder's limits or in the derivations' form. One rule came after a first look at all of them: some roundings could go, so the derivations are reduced before they count (measure 3). It can only lower the numbers.

## The measures

1. **Lines**: median, 90th and 99th percentile, most. **References**: how many lines back (1 is the line before), and how many from the start (0 is the first line). The end's reference counts, from behind the last line.
2. **Uses**: lines used twice or more, and lines used by nothing.
3. **Padding.** A derivation counts for the question of 50 lines only if every line is used, no row is derived twice, and no rounding can be left out. For the last, each division is replaced by its parent row in the lines that use it.
   If the final row still can't hold, the rounding was padding, and it is left out, from the end on, until every rounding is needed. What is left is the derivation that counts (`-reduced`).
4. **Finder limits**: the usual ones (8 rounds, 1,000 steps, 60 facts, 1,000 divisors), then 50, 100,000, 2,000 and 100,000. A stop is a failure and is listed.
5. **Time** for `batches` and `exams`, medians of three, for the derivations without padding: parsing and elaborating the derivation as source text, making the same term by program, the kernel's check of `check n rows D = none`, and the compiled check.

A length of 50 is reached if a derivation of an application passes measure 3 with at least 50 lines and the kernel accepts it. Times are for one machine with nothing else running.
