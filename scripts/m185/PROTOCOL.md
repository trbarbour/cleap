# Step M185: where the evidence reader stops, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-1379.md`, M185. Base: main 792233c3 (#1437). The reader is the term `written% w` of step M176, used by its name only. `lean` is the same evidence `w` without it. PR 1438 isn't built, timed or changed here.

**The question.** Does `written% w` give Lean's own term, and so the same theorem, at the places where the reader stops reading or builds a term in another way? What does it cost when it gives up late? What does an editor show?

**A trial came first**, without a protocol: brackets, numbers and lists of the kinds below, one time each. It found two things that I hadn't expected, and the rules below take them as known:

- a local `macro_rules` that gives another meaning to `[…]` applies to `lean` and not to `written%`;
- a number of 10,000 digits takes twice as long.

## Terms (`Cleap/Tests/M185Tests.lean`)

Both ways elaborate the same syntax. The terms are compared by `==` and as they are displayed; two failures by their messages.

- **Brackets**, 16 and 17: around a number, a negative number, a source, a rule and the whole evidence. One pair where the reader allows none: a line, a row, a pair, the derivation.
- **Lists** with 32 and 33 entries: numbers, parts of a sum, lines, and all three at once.
- **Zeros and digits**: `-0` in each of its places, `(-0)`, `-(0)`, `0x0`, `1_000`, `- 1`.
- **Large numbers** with 20, 309 and 3,000 digits, of both signs.
- **Local instances**: `OfNat` for one number, `Neg`, an instance that is a variable, and one that is missing.
- **Computed entries** among written ones: in the first, a middle and the last place, and as multiplier, divisor, constant, source and end.
- **Notation with another meaning**: `macro_rules` for a list, a negative number, a pair and `⟨…⟩`.

## Proof scope (the same file)

`#logic_neg_confirm` with both ways: the same messages, statement and axioms, and nothing left behind by a refusal. Accepted and refused evidence, with 17 brackets, 33 lines, `-0`, numbers of 40 digits, a computed entry and a local instance.

## Time (`Edges.lean`, `run.sh`)

Elaboration of the evidence alone, under Lean's ordinary limits, with nothing else running. Five rounds after one that isn't counted; which way is first changes. Medians.

- **Late fallback**: everything is written out but for the last word. Rows of 32, 90 and 200 numbers, 32 and 91 lines.
- **Late failure**: every number is written out, but there is no `Neg Int`, and the only negative number is the last.
- **Large numbers**: 309, 3,000, 10,000 and 20,000 digits.
- The same shapes written out, for comparison.

## Editor (`editor.py`, `Editor.lean`)

A `lean --server` process opens the file, and the answers are recorded for `lean`, `written%`, and `written%` with a computed last word: hover and "go to definition" at each kind of token, the references of `Rule.div`, and the coloured tokens. A mistake in a word (`.dib`) is asked for too.

## Rules

1. **Stop** and tell Tim if a theorem, statement or axiom differs, or if evidence is accepted for another request.
2. The terms are the same everywhere but under notation with another meaning.
3. Late fallback and late failure cost at most 3% of `lean` in the sum. Every median more than 100 ms slower is named, whatever it is.
4. The editor's answers are recorded. No condition: this is what a decision would need.

Budget: an hour.
