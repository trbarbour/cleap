# Report: step REP7 (recover the source of a generated query from its text)

24 December 2026 · Claude for Timothy Barbour · Brief: [REP7](../TASK-LEAN-AFTER-451.md#rep7) · New modules `Cleap/Bridge/REP7Text.lean`, `REP7Read.lean` · Tests `Cleap/Tests/REP7Read.lean`, `REP7Refused.lean`, `Cleap/Bridge/E5Fixtures/REP7Written.lean` · Trace `doc/trace/REP7.md` · Base `e9da3fd`

## 1. Answer

**For a small closed language, the term no longer has to be supplied by hand.** A block

```
#logic_written
@[logic] def pick : Bool := false <|> true
@[logic] def q : Bool × Bool := (pick, pick)
#logic_written_end
```

declares `pick` and `q` as usual, and adds `q.written`, the text of both. `q.written.source` is a typed C6 term, and `#logic_follows q against q.written.source as follows` proves that the real lift follows it at every level.

**The labels are checked apart from that.** The exchanged labels of `p5`, which REP2's command accepts, are refused by places written by hand, at the first demanded event: the text begins at 1 and that term at 2 (`relabelled_fails`).

**From text to term there is a theorem.** `Block.candidate_iff`: the candidate is the only term that stands for the text, where names, operand order and the place of every choice are part of "stands for".

| What is compared | How | Strength |
| --- | --- | --- |
| Lean's syntax and the text | `readBlock`, a total function of the syntax alone | trusted program, tested against texts and offsets written by hand |
| The text and the term | `Block.candidate_iff` | proved, for every block |
| The text and the body that Lean declared | `declaredAs`, at each use of the command | trusted check; it can refuse and never changes the text |
| The term and the lift | `#logic_follows` (REP2) | proved per query, every level; labels not seen |
| The term's labels and the lift's identities | `agreesOn` with a table written by hand, then `frozen_events` | proved for every answer at every level, given the table |

## 2. The accepted syntax

| Part | Accepted |
| --- | --- |
| Declaration | `@[logic] def name : type := body`, with a doc comment or without, no arguments |
| Type | `Bool`, `t × t`, parentheses |
| Body | `true`, `false`, `a <\|> b`, `(a, b)`, `let x := a; b`, a name of one part, parentheses |

A name means its innermost `let`, or else an earlier declaration **of the same block**. Everything else is refused at its place: arguments, `match`, `if`, application (a redex included), projections, `have`, a type on a `let`, longer tuples, dotted names, `true` or `false` as a binder, other attributes, a definition from outside the block, syntax that Lean parses in several ways, and tokens that a macro wrote. All refusals but `if`, a dotted binder and a few parts of a declaration (such as `where`) have a pinned test. A refused block declares nothing.

**Positions.** A choice is at the byte offset of its `<|>` from the first character of its body, together with the number of its declaration. Its label is its rank in the order of the text, from 1, over the whole block. An operator stands between its operands, so in `(a <|> b) <|> (c <|> d)` the outer one is 2. The generator numbers it last. `wNest` tests the difference.

## 3. Three things that are easily confused

| | What it is | Type |
| --- | --- | --- |
| Source position | one operator in the text | `Pos`; the label is its number in `Block.origins` |
| Dynamic invocation | the *n*th run of that operator in one run of the program | `Invocation` |
| Decision identity | the number under which the search keeps the decision | `KicsLean.ID` |

`wSwap` shows that no two of them coincide. In `let x := flip; let y := flip; (x, y) <|> (y, x)` one operator has two identities, `[0, 0]` and `[0, 1]`. The first invocation of it is `[0, 0]` if the outer choice takes the left operand, and `[0, 1]` if it takes the right one.

## 4. The cases of the brief

All in `Cleap/Tests/REP7Read.lean`, each with a table of origins and a table of identities that stand before the command.

| Case | Program | Result |
| --- | --- | --- |
| One shared choice read twice | `wShared` | the term is `p4`; one event |
| Two choices | `wTwo` | the term is `p5`; `two_places` for every answer |
| Two fresh calls: one label, two runs | `wBoth` | the term is `twice`; label 1 for `[0, 0]` and for `[0, 1]`; the text of `wTwo` is refuted, though it has the same traces |
| One call that is shared | `wOnce` | one event; each of `wOnce` and `wBoth` refutes the other's text |
| Unused choice | `wUnused` | no event, one origin |
| Shadowed binder | `wShadow`, `wHidden` | the innermost binder; the reading with the outer one is refuted |
| Renamed binder | `wAlpha` | other text, the same term, the same lift; `Text.resolve_rename` in general |
| Exchanged labels | `relabelled` | follows; fails at event 0 |
| One label for two operators | `merged` | follows; fails at event 1 |

**Neither comparison suffices alone.** A wrong label on a choice that nothing demands (`unusedM`) passes both `#logic_follows` and every table of events, because it never occurs. Only the origins and `Block.StandsFor` see it.

**The oracle has to be fixed first.** Against `placeOf relabelled`, which is read off the wrong term, the wrong term agrees. That is a test too.

## 5. The boundary: `viaRedex`, `viaLet`, `twoCalls`

They take an argument and use `match`, so the reader refuses them. Their distinction stays a regression by answers in `REP7Refused.lean`: 0, 2 for the first two and 0, 1, 1, 2 for the third. The closed Boolean counterpart is there as well. `(fun r => (r, r)) pickB` is refused as an application, and its lift equals that of `let r := …; (r, r)`. So the generator treats the redex as Q16 says, and the reader does not claim it.

## 6. What stays unverified

1. **Between the characters and the syntax**: Lean's parser, including any notation in scope.
2. **Between the syntax and the text**: `readBlock`. It is short and total, and has no access to the environment. It is still a program that is tested and not proved, because Lean gives its syntax no meaning that could be stated.
3. **Between the text and the declared body**: Lean's elaborator, compared by `declaredAs`. A client's macro that exchanges the two parts of a pair leaves the syntax as it was, and is caught here. The comparison is a program. It doesn't look at the site numbers that the notation inserts.
4. **Between the declared body and the lift**: the generator isn't trusted. An error there makes `#logic_follows` fail, unless the reader makes the same one. A shared error in *sharing* would also have to pass `declaredAs`.
5. **That C6's evaluator is what the author means** by these programs, as before.
6. **The tables written by hand.** They fix the correspondence between offsets, labels and identities, and nothing checks the author of the table.

**Trusted inputs**: the syntax that Lean's parser returns, `readBlock`, the definitions of `Stands`, `Follows` and the source evaluator, the tables written by hand, and the kernel. The candidate isn't trusted, and neither are the numbering and the generator.

## 7. Findings

- **`lake env lean FILE` isn't the build.** It leaves out the options of `lakefile.toml`, `backward.match.sparseCases = false` among them. With it `#registration_check` reports a lemma of Lean's (`_sparseCasesOn_1.else_eq`) on any `@[logic]` definition with a choice. In `lake build` nothing is left over, and the fixture is checked there.
- **REP2's report still says that the labels are "taken as given"** when the term is a recovered one. That is right for that command, which can't know where its term came from.

## 8. Design choices that could have gone otherwise

- **Reading the skeleton `LogicSkel.q` instead of the syntax.** It would be easier, and already resolved. But it is what the generator reads, so both would share an error of Lean's elaboration, such as the reduced redex of Q16. It has no positions either. It is used for the comparison only.
- **A second traversal of the term as a check of its labels.** The brief rules it out, and section 4 shows why.
- **The offset as the label.** There would be no numbering to prove right, but tables by hand would be hard to read, and a change of layout would change every term.
- **Emitting the term.** The command emits only the text, as data. The term is computed from it by a function with a theorem.
- **Definitions outside the block.** Their text could be kept in an extension. Refusing them needs no state, and shows the whole program in one place.

## 9. Proposals

None for production. If the reader is extended, `match` on a known pair comes first, once REP6's result is reviewed; the text language would need patterns, and C6 has the projections.

## 10. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `e9da3fd` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1858 jobs, no warning |
| `lake test` | passed: 37,399 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage --repin`, then `lake exe coverage` | 6 new pin files, none changed; then passed: 36,699 pairs in 763 modules |
| `lake exe inventory` | passed: 824 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `python3 scripts/value_readers.py`, `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a` | passed |

Left to CI: groups `b` and `c` of `scripts/test-checks.sh`, the integration scripts' self-tests and `mypy`. This step doesn't change those scripts.
