# Report: step A8 (an unknown that is never used, and a recursion that steps by two)

doc/TASK-A8.md. All four parts are done, in the brief's order. Trace: `doc/trace/A8.md`. `doc/DESIGN.md` is not edited.

**Result.**

- A private unknown that nothing reads no longer stops a query. The query pairs, and the unknown leaves the readable graph. It is still allocated, and the other roots don't move.
- `half`, and any recursion with the alternatives `zero`, `succ zero` and `succ (succ n)` whose one call is at `n`, is read and paired: both halves, the claims and the public graph, by the existing commands. For `half x` with `x` public it is proved that the search finds `n / 2` at the input `n`, and nothing else (`h3_sound`, `h3_covers`).
- The source language has the constructors that it had. No eliminator is needed.

## 1. What the brief asked to be told

**Was H3 reached, and by which rule?** Yes, by `A8RecTwo.Snd.rec2` and `A8RecTwo.CmpF.rec2`. Z9's stop was not needed. The rules don't relate the lifted function to the pair of adjacent results at all. They relate it to the direct recursion `Iter2`, and `rec2_iff` goes from there to the term. The lifter compiles three alternatives into two mutually recursive functions, one on the number and one on what is left below a successor. Read with one state (`Bool`), they are a structural recursion on the program's term, and the value recursed on is the term's own value, or its successor in the second state. Each constructor is then one case of `Iter2`. Completeness goes by induction on `Iter2`: a step by two selects two constructors, and costs two levels of fuel at most. Neither an extensionality principle nor a new measure occurs.

**What remains refused**, each by name:

| Shape | Refused by |
| --- | --- |
| A call one below the parameter, alone or beside one two below | the lifter, see section 3 |
| Four alternatives or more | `source%`, which now lists the alternatives of both recursions it reads |
| A call that changes another argument | `source%` |
| Two calls at `n` | `source%`, see section 2 |
| A step that is not built from number constructors (a call of addition, a match, an atom, a choice); two fixed parameters or more | the generator's table, as for a recursion that steps by one |
| An unread binding of a number query that is not a number; one of a pair query whose type has no hole in the table | the generator: "`p` is never used, and its type ..." |

## 2. Where this departs from the brief

**The readable graph is where a value is needed, and only there (Z2).** The pairing itself needs none: in the source and in the rules the unread variable is simply undefined, for every type. So "a private type without a value keeps the refusal" has no instance of its own. The rule for the graph, `exists_unused`, does take the value explicitly. What is still refused is refused for another reason: the environments of a number query hold numbers only, and the pair readers need a hole of their table for each binding.

**What counts as never used.** An unknown read only by a binding that itself is never read (`let y := free; let z := succ y; x`) is treated as never used. The rule would otherwise stop one `let` later, with the same message as before. `needs` computes this, with its theorem `derives_unneeded`.

**Exactly one call at `n` (Z7).** The brief's words, "whose recursive calls are all at `n`", admit two. The term binds one result, and the step would read it twice. In the program each call makes its own choices, so with a step that chooses, the two differ. The recursion that steps by one has the same restriction for the same reason. It could be lifted for steps that allocate nothing.

**Inside another binding's value.** An unused unknown there is dropped, and the unknowns after it in the same value stay (`inner` in `A8Tests`). Codex found that the pairing refused this shape: the list of the value's roots left out the rest of the value as well.

**The names.** The term is `Tm.rec2`, beside `Tm.add`.

## 3. Findings

**A call at `succ n` never reaches the reader.** The lifter compiles the three alternatives into two levels, and Lean finds no structural recursion for a call one below, since the inner level has only `n` as a subterm. The message is Lean's own about termination, and speaks of generated names (`fib.G`, `n_3`). The reader has a refusal by name for this shape, but no program gets that far. A refusal by name in the lifter would need `Lift.lean` or `CaseTree.lean`, which this step was asked to leave to P22 (proposal P1).

**A term rewritten in constructors loses the defined term.** Two places write a source term out in constructors: the refinement of a number matched again under its own match (step A6), and the open term of a graph. There `Tm.rec2` appears unfolded. `foldRecTwo` recognises it again: it proposes the step and accepts it only if `pStep` of it is the step that is there, by definition. The kernel checks the same equality when the term is used. Positions in messages are translated both ways (`unfoldPath`, `foldPath`).

**A mutant in step G4 now pairs.** `G4Query.qaM` allocates a pair and reads another one. Its refusal, "the shared binding 1 is `free` and unused", was pinned. It is now paired with its own source term, and its separate hand-written equation was replaced by the generated one. The claims about it are unchanged.

## 4. Decisions, theorems and tests

| # | What was built | Where |
| --- | --- | --- |
| Z1, Z2, H1 | `needs`, `Demandless.of_unneeded`; `let_unneeded_iff`, `Snd.letUnread`; `exists_unused` with its value, `sread_unused_nat`, `sread_unused_pair` | `A7Rules.lean`, `A8Unused.lean` |
| Z3 | The program and its context are not touched. `mid` prints the roots of an unused unknown between two used ones. | `A8Tests` |
| Z4, Z5 | An unknown that a guard or one arm reads is not dropped. An unused public input stays in the interface, and the graph holds at each of its values. | `A8Tests` `guardOnly`, `arm`, `pub` |
| Z6, Z8, H2 | `Iter2`, `Tm.rec2`, `rec2_iff` from the brief's appendix; `half_iff`: the total results of `half s` are the halves of the numbers that `s` derives | `Source/RecursionTwo.lean` |
| Z7, T5 | `recTwoOf` | `Extract.lean`, `A8Tests` |
| Z9, H3 | `rec2G`, `rec2L`, `iter2_rec2L`, `iter2_cmp`; `IsRec2P.toRef`, whose evidence is the defining equations of both generated functions, each checked by `rfl` | `A8RecTwo.lean` |

T3: `half` at 0 to 5 by a run; `half failed` and `half (succ failed)` have no result, and `half (succ (succ failed))` is a successor, seen by a match that ignores its predecessor. A shared unknown read again after the call, a hole at the argument and one two levels down are paired with their claims, and so are a recursion with a fixed parameter on either side and `half` of `half`.

T4: with the step computed from the second result, `half` gives 2 at 3 (`halfSnd_three`). With the starting pair exchanged, the number modulo two gives 1 at 0 (`paritySwap_zero`). `half`'s own starting results are equal, so exchanging them changes nothing there. A program with its two alternatives exchanged is refused against `parity`'s term.

Axioms: `propext` and `Quot.sound` only (pins in the modules and in `A8Tests`). No `sorry`.

Pinned messages of older modules that changed, all in the intended direction:

- `G4Query`: the mutant `qaM`, whose first pair is never read, was refused and is now paired. Its
  hand-written `guard_shape` is gone, because the emitter now derives the same statement.
- `G12Table`: two rows (a public input, a number as result, an unused `free` or an unused choice, no
  guard) go from "no" to "yes" under pairing, and note (16), which only they used, is gone.
- `PairRouteClient`: the client's closure has five more modules (149 to 154), listed by name.
- `A7Tests`: the refusals of `half` are removed; `A8Tests` pairs it instead.

No program that was paired before changed its target or its number of rules: no other pin moved.

## 5. The rebuild set

Edited library modules: `Cleap/Bridge/Extract.lean`, `Cleap/Bridge/Printer.lean`, `Cleap/Bridge/A7Rules.lean`, `Cleap/Bridge/GraphGen.lean`, `Cleap/Meta/PairTarget.lean`, `Cleap/Meta/PairGen.lean`, `Cleap/Meta/PairEnvEmit.lean`. New: `Cleap/Source/RecursionTwo.lean`, `Cleap/Bridge/A8Unused.lean`, `Cleap/Bridge/A8RecTwo.lean`. The first is below every source term. The runtime, the lifter, the case compiler and the source semantics are not touched. `Printer.lean` and `GraphGen.lean` are not on the brief's list: the first prints the new term, and the second is where the quantifier of the unknown leaves the graph.

## 6. Not done

- A readable graph for a recursion that steps by two (`k = n / 2`). The request keeps its open statement and says which construct stopped it, as for every recursion other than addition.
- A step that is itself a match or a call.

## 7. Proposals

| # | Proposal |
| --- | --- |
| P1 | Refuse in the lifter, by name, a recursion that calls itself one below a pattern of two successors. Today a user meets Lean's termination message with generated names. |
| P2 | A recursion that calls itself at both `n` and `succ n` (`fib`). The pair of adjacent results serves its source term as it stands. The work is in the lifter, which has no structural recursion for it. |
| P3 | Two calls at one argument, for steps that allocate nothing. |
