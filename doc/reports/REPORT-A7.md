# Report: step A7 (a branch that ignores its predecessor, and three alternatives)

doc/TASK-A7.md. All four parts are done, in the brief's order. Trace: `doc/trace/A7.md`. `doc/DESIGN.md` is not edited.

**Result.** A match on a number pairs when a branch ignores its predecessor, and when it has the alternatives `0`, `succ 0` and `succ (succ w)`: both halves, the claims and the public graph, by the existing commands. A match the user nests on the predecessor pairs too, since the lifter compiles it into the same matcher. For one program of each row the graph of the lifted program is proved at every input (`h1_sound`, `h1_covers`, `h3_sound`, `h3_covers`).

## 1. The two questions of the brief

**Did Lean ever merge alternatives in a way Z2 had to refuse?** No. The reader asks the compiled match: it applies the match to `succ p` with `p` a variable, and reduces. If that gives an alternative, the predecessor is not inspected, and the source is one case. If it is stuck on `p`, the source has a second case there. So merged alternatives need no rule of their own. Tried: alternatives in another order, catch-all patterns in the second and third place, `succ p` after `succ (succ w)`, equal alternatives. Where Lean gives `0`, `succ 0` and `succ (succ _)` one value but inspects the predecessor, the source inspects it too, and `succ failed` has no result in either.

**The next refusal a user meets** is a recursion that inspects the predecessor of its argument, such as `half`. Four alternatives are the other. Each is refused by `source%` in words that name the shape.

## 2. A fault found in the reader

`match y with | zero => zero | p => p` was read as `caseNat y 0 p` with `p` the predecessor. The pattern `p` is the whole number. The reader took the number of the alternative from the compiled match and guessed its argument. **No false theorem came of it**: the lifted program has the whole number there, so pairing refused the program as a mismatch. It shows why the source reader and the prediction are kept apart from the lifter. The reader now takes the argument from the compiled match as well (`numAltOf`), and the program pairs (`catchAll`).

The printer of the user's source chose its names from the same kind of guess. It now lends the names of a match only where the match passes the predecessor itself.

## 3. Decisions, theorems and tests

| # | What was built | Where |
| --- | --- | --- |
| Z1, H1 | `IsSkip` and its reference form. The rules pair the ignoring branch once, with its variable undefined. The generator computes that the branch does not read the variable; completeness follows from that (`Demandless.of_unread`), so no premise about the predecessor is left. | `A7Case.lean`, `A7Rules.lean` |
| Z2, H2 | `numMatchOf`. `three_iff`: the nested case derives `v` exactly if `v` is undefined or the alternative that some value of the scrutinee selects derives it, with `select` defined on partial numbers. | `Extract.lean`, `A7Rules.lean` |
| Z3, H3 | `IsThreeAt`: the equations of the two functions of the matcher, each checked by `rfl`. They say which field each continuation is given and what each hole continues with. The rules `Snd.caseThree`, `Cmp.caseThree` and `CmpF.caseThree` pair the successor branch twice, at the predecessors `zero` and `succ w`. | `A7Case.lean`, `A7Rules.lean` |
| Z5 | `refineAll` is unchanged. At the inner case the generator looks up the predecessor, finds a known constructor, and takes its branch. | `PairTarget.lean` |
| Z6 | A mismatch adds a line that names the branch by step P21's record, such as "in the branch `succ zero` of the match in `threeSkip` (number 2 of 3 of the match at [1, 1])". A position of the source term names no matcher, so the record is used only where the program calls one matcher with that many alternatives; otherwise the line gives the constructors and the number. | `alternativeAt`, `recordedBranch` |
| Z7 | A matcher of three is `caseV` over `caseL`, that is, one more function around the evidence for two. Four would put another `caseV` between them. Not served. | `A7Case.lean` |

Axioms: `propext` and `Quot.sound` only (pins in `A7Tests`). No `sorry`.

T3 has a control: the lifter's matcher written by hand is accepted, so the refusals of the two mutants come from the change. For the first mutant `mutOuter_none` proves that no evidence exists.

T5: no pin of a target or a rule count of an older program changed. What changed in older tests: the text of the table's refusal; the added line on the alternative; and `PairGenTests.caseFlat`, pinned as refused, which now pairs.

## 4. One source, two compiled forms

A match of three and two nested matches have the same source term. The lifter gives one matcher when nothing stands between them, and two otherwise (`between`: an atom stands in the way). So the source term cannot say which form the program has, and the generator reads it off the program (`readThrees`): it predicts two matchers, and where the first mismatch is a case against a matcher of three, it marks that case and tries again. The choice only selects among predictions made from the source; the program must still equal the prediction exactly.

A matcher of three needs fuel 2 where a case needs 1: one level for the number's hole and one for the predecessor's (`caseV_nested`). `Gen.caseFuel` is 2 only for a program with such a matcher.

## 5. Where this departs from the brief

- `Cleap/Bridge/Printer.lean` and `Cleap/Bridge/GraphGen.lean` are edited and are not on the brief's list. The first is section 2's second fault. In the second, one line keeps the record of the merged cases.
- V21's evidence for a list matcher is not reused. It is about supplies; here the equations of the matcher are what is needed.

## 6. Not done

- A readable graph for a case on a public or free number: the reason printed is as before. Step G12 reads a case on a shared choice, and with this step's rows that covers both new shapes (`G12Undef.matched`, which G12 had pinned as refused; `A7Tests` `choice3`).
- An unknown that no part of the program uses is refused by an unproved side condition (`q.ctx ?m = …`), which does not name the shape. It is not a matter of matchers, and is unchanged here.

## 7. The rebuild set

Edited library modules: `Cleap/Bridge/Extract.lean`, `Cleap/Bridge/Printer.lean`, `Cleap/Meta/PairTarget.lean`, `Cleap/Meta/PairGen.lean`, `Cleap/Bridge/GraphGen.lean`. New: `Cleap/Bridge/A7Case.lean`, `Cleap/Bridge/A7Rules.lean`. The first is below every source term, and the others below every generated pairing. The runtime, the lifter and the source semantics are not touched.

## 8. Proposals

| # | Proposal |
| --- | --- |
| P1 | A recursion with three alternatives (`half`). The term for it needs a recursion whose step sees two predecessors, or the course of values; that is a question about the source language before it is one about the table. |
| P2 | Refuse an unused unknown by name (section 6), or pair it: its value is never demanded. |
