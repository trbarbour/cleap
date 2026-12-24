# Report: step REP8 (a written `match`, followed from its syntax to a proof)

24 December 2026 · Claude for Timothy Barbour · Brief: [REP8](../TASK-LEAN-AFTER-476.md#rep8) · New modules `Cleap/Bridge/REP8Text.lean`, `REP8Read.lean` · Tests `Cleap/Tests/REP8Read.lean`, `REP8Refused.lean`, `Cleap/Bridge/E5Fixtures/REP8Written.lean` · Trace `doc/trace/REP8.md` · Base `c524fd6`

## 1. Answer

**For one `match` on a known pair of `Bool`s that returns a field, the proof now starts from the text.** The block

```
#logic_written_match as follows
@[logic] def q : Bool := match (false <|> true, false) with | (a, _) => a
#logic_written_match_end
```

declares `q` as usual, and adds:

| Name | What it is |
| --- | --- |
| `q.written` | the text, read from the syntax alone: the pattern, the arm, and the place of everything |
| `q.follows.reads` | at every level, the function that the generator wrote for the `match` satisfies the five equations of `Reads`, for the field **that the text names** |
| `q.follows` | `∀ n, Follows (Own.outputs a) (q.L n Supply.root) q.written.source n`, at the root |

Nobody supplies a term. `#logic_written` (REP7), `#logic_follows` (REP2) and `#logic_follows_match` (REP6) are unchanged and serve as controls.

**Axioms.** None for what the command adds. `propext` for the theorem about texts. `propext` and `Quot.sound` for the statement about every answer.

## 2. From text to term

`MText` is REP7's language with one more form, `matchPair`. It holds the byte of the keyword, both parts of the pattern (a name or `_`) with their bytes, and the name in the arm with its byte. **It doesn't say "projection".** The rules say that (`Binds`, `MStands.matchPair`): the name in the arm means the binder of the pattern with that name, before anything outside.

| Theorem | Says |
| --- | --- |
| `MBlock.candidate_iff` | if no two choices were written at one place, the candidate is the only term that stands for the text |
| `needs_nodup` | the premise can't be dropped: with two choices at one place, two terms stand for one text |
| `MBlock.occurrences_proj` | the projections of a term that stands for the text are its `match`es, in order, each at the field that its arm names |
| `Block.candidate_toM` | a text without a `match` has the candidate, or the refusal, that it had in REP7 |

The theorems hold for any number of `match`es, nested ones included. The command takes one.

**No premise is needed about the places of `match`es**, because C6's projections carry no label. So a wrong byte for a `match` can't make a term wrong, and no theorem would notice it. Those bytes are compared with tables written by hand.

## 3. The accepted syntax

REP7's table, and in a body `match e with | (l, r) => x`.

| Part | Accepted | Refused by name |
| --- | --- | --- |
| Value `e` | any body of the language of type `Bool × Bool`; it doesn't see the pattern | another type; a nested `match` |
| Pattern | a pair of names or `_` | a name twice, a value, a pattern inside a pattern, `⟨a, b⟩`, one name for the pair |
| Arm | a name of the pattern, also in parentheses | a captured name, a constant, a nested `match`, anything that computes |
| Arms | one | two or more, or several patterns for one arm |
| Options | none | `h :`, `motive`, `generalizing`, several values |

A block has exactly one `match`, in the query or in an earlier definition of the block. A wildcard binds nothing. The names of a pattern hide the same names outside.

## 4. What is compared, and what is trusted

| Step | How | Strength |
| --- | --- | --- |
| Characters to syntax | Lean's parser, with the notation in scope | **trusted** |
| Syntax to text | `readMBlock`, a total function without access to the environment | **trusted**; tested against texts and bytes written by hand |
| Text to term | `MBlock.candidate_iff` | proved |
| Text to the body that Lean declared | `declaredAsM`: node by node, both binder names and the variable that the arm returns | **trusted check**; it can only refuse |
| Lean's matcher | `opensPair`: for variables `x y f` the kernel computes `m (x, y) f` to `f x y` | computed by the kernel, called by the check above |
| The `match` to its generated function | the only function `d.M1.L` of the definition `d` where the text has the `match` | **trusted record**, see section 6 |
| That function to the field of the text | `q.follows.reads` | proved |
| Query to term | `q.follows` | proved, every level |
| Labels to identities | `agreesOn` with a table written by hand, then `frozen_events` | proved for every answer, given the table |

Two residual steps stay outside: that C6's evaluator is what the author means, and that the tables written by hand are right.

## 5. Evidence

In `Cleap/Tests/REP8Read.lean`. The tables of places stand before each command.

| Case | Program | Result |
| --- | --- | --- |
| Both fields, choice inside the pair and choice of pairs | `wFstIn`, `wSndIn`, `wFstOut`, `wSndOut` | proved; the terms equal the ones that REP6 was given by hand |
| Every answer at the places of the text | `sndOut_places` | proved at every level |
| Exchanged labels | `wNest` with `nestT 2 1` | the query follows it; the table refuses it at the first event (`relabelled_fails`); it doesn't stand for the text |
| Unused choice | `wUnused` | no event for it. A wrong label on it passes the proof **and** the table; only the comparison with the text refuses it (`unused_label`) |
| Shadowing | `wShadow`, `wInner` | the innermost binder; the reading with the outer name is refuted |
| `match` in a definition that runs twice | `wCalls` | one occurrence, one function, two identities with one label |
| Result shared, value from a definition, usual layout | `wResult`, `wPart`, `wLayout` | proved |
| Unknown pair at level zero | `hole_zero` | as in REP6: the generated function is cut, the owner's projection opens it. `Reads` says nothing there |

In `Cleap/Tests/REP8Refused.lean`, all with pinned messages:

| Kind of failure | Cases |
| --- | --- |
| *not read* | nested `match` in the value and in the arm, capture of a `let` and of a definition, constant arm, and the other refusals of section 3; a block that a macro writes |
| *no correspondence* | a macro that exchanges the binders, the arm or the value; a matcher that hands the fields over exchanged; a function that returns the other field; the function of another definition |
| *refuted* | the text of another program: another decision, or another value after the same decision |
| *no proof found* | the two shapes of the first field. The claim is true (`fstOut_in`) |
| *not supported* | a query that makes no choice |

**Registration and rollback** (`E5Fixtures/REP8Written.lean`): a kernel failure is injected after everything, after the first declaration, and between the helper and the theorem. Each leaves nothing, the definitions included, and the retry adds everything. A request that fails after its helper was proved leaves nothing either.

## 6. Several `match`es later

**A successful proof doesn't say which function stands where.** `twoFirst` has two `match`es that both return the first field. The kernel accepts the proof with `M1` at both places, and with `M2` at both places (`either`), because it unfolds the two functions to the same thing. So the association can't be read off a proof.

It has to come from a record made before, and there is one: `MBlock.occurrences`. The generator numbers its functions within one definition, and in the examples tried its order is that of the record: the `match` in a value before the one that takes the value apart, then those in the arm. That is observed and not proved. The next step would be:

1. Pair the *k*th occurrence in a definition with `d.Mk.L`, and refuse if the numbers of the two differ.
2. Check at each use in `d.L` that this very function stands there, by name and not by unfolding.
3. Give `Matchers` one function for each occurrence. Two that return different fields fit the present `Matchers`. Two that return the same field need a translation that knows its place in the term.

Lean's own matcher doesn't help: it makes one `match_1` for a definition and uses it for all `match`es of the same shape.

## 7. Findings

- **A definition without a choice breaks the comparison of identities, in REP7's command too.** C6 numbers every call. The generator numbers a call only if its code takes a supply. After `(fixed, false <|> true)`, where `fixed` makes no choice, the choice is number 1 in C6 and 0 in the lift, and the claim is refuted. The program isn't wrong: only the numbers differ. My report on REP7 didn't mention this. The new command says so in its message.
- **Meta and the kernel differ on interchangeable functions.** With the function of another definition the kernel accepts the equation, and the registration of the theorem fails on it with a type mismatch. The command now refuses it before that, from the record.

## 8. Design choices that could have gone otherwise

- **A second language and not a change of `Text`.** The brief keeps the earlier commands as controls. The price is a second copy of the resolver and its proof; `Block.candidate_toM` keeps the two together.
- **The pattern in the text and not a projection.** Then the translation to a projection is a rule with a theorem, and no silent act of the reader.
- **`Bool × Bool` in the language itself**, so that another type is refused at the text and not at the lift.
- **One command and not three.** A user sees one request that succeeds or fails as a whole. Its last part, `prove`, takes its parts as arguments, and the tests exchange them one by one.

## 9. Proposals

1. Let C6's language number only the calls that take a supply, or compare identities up to an order-preserving renaming. Until then a definition without a choice isn't covered.
2. Two `match`es that return different fields, with checks 1 and 2 of section 6.

No change for production.

## 10. Commands and outcomes

Lean 4.36.0, four cores, 24 December, on `c524fd6` plus this step, with the new files added to git.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1924 jobs, no warning |
| `lake test` | passed: 38,795 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage --repin`, then `lake exe coverage` | 4 new pin files, none changed; then passed: 38,221 pairs in 796 modules |
| `lake exe inventory` | passed: 857 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `python3 scripts/value_readers.py`, `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a` | passed (11 files) |

Left to CI: groups `b` and `c` of `scripts/test-checks.sh`, the integration scripts' self-tests and `mypy`. This step doesn't change those scripts.
