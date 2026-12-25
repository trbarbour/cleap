# Report: step REP30 (can one written pair be tied to all five observations?)

25 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-588.md`, REP30 · Started from `e246aad5c` · New module `Cleap/Bridge/REP30Origin.lean` · Tests `Cleap/Tests/REP30Tools.lean`, `REP30Made.lean`, `REP30Origin.lean` · Trace `doc/trace/REP30.md`

## 1. Answer

**Yes, if the pair's text is kept once, beside the five queries.** One string per family of queries is enough. From it an inspector finds everything else again: the term, the places of its choices, and the five generated programs. It accepts the honest bundles and refuses `borrowedFive`, `wildFive` and every other case of the brief.

**No, from the generated programs alone.** `(false, false) <|> (true, true)` and the same text with one more space have the same five programs, constant by constant. The operator stands at byte 15 in one text and at byte 16 in the other. The term of the proofs is the same too, and `no_offsets` proves that no function of the term gives the places.

**What an acceptance says**: these five programs are what the generator writes for this one text, and the bundle is about them and about the term of this text. It is a check by a program, and no theorem. It doesn't say who wrote the programs or the string (section 6).

No command is added. The producer and the inspector are functions in a test module.

## 2. The design

Four choices, each with what spoke against the others.

| Choice | Taken | Rejected |
| --- | --- | --- |
| What the record holds | the text, and nothing else | hashes of the bodies: they say that something changed, and not what the body should be. The term: it lacks the places. Names: they follow from the family's name |
| How a body is checked | the generator writes the five again from the text, and the bodies are compared as expressions | definitional equality, which takes `inWild.L` for the constructor test of `inside` |
| How the text gets in | a string, parsed once | a new command, which the brief excludes. Lean's parser gives places in the string, as it would in a file |
| When the record is written | last, after the five, in the same module | later, by someone else: the inspector refuses a record from another module |

**The producer** (`produce`) parses the string and puts that one piece of syntax into five definitions: the pair, `match … with | (a, _) => a`, `| (_, b) => b`, `| (_, _) => false`, and `let p := …; (p.2, p.1)`. It adds all five and the record, or nothing.

**The inspector** (`inspect`) looks at seven things.

| Part | What is compared | Trusted |
| --- | --- | --- |
| text | in REP7's language, a pair of `Bool`s, closed, with a choice; `<\|>` stands at each recorded byte | Lean's parser, REP7's reader |
| record | `p.text` is the text that the client expects | |
| names | `p.whole`, `p.first`, `p.second`, `p.seen`, `p.reverse` have lifts, in the record's module | the environment |
| meaning | Lean's elaboration of `p.whole` is the text, node by node | `declaredAs` (REP7) |
| slots | the bundle has the constant `p.first.L` for the first projection, and so on | Lean's unfolding of the bundle, which stops at a lift |
| term | the bundle's index is the candidate of the text, labels included | the kernel, on data |
| bodies | each lift, with all functions of its own | the generator, as it is now |

**Places need no check of their own.** `Five.origins` proves the bundle's table right for its term. `Block.candidate_iff` (REP7) says that the term with its labels is the only one that stands for the text. So an identity leads to a label, and the label to a byte: `Five.place_written`, with `out_place` as the example.

## 3. Proved

| Statement | Meaning |
| --- | --- |
| `Block.candidate_place` | every place that the term gives to an identity is the place of an operator in the text, for any block of REP7's language |
| `Five.place_written` | the same for a bundle: its table gives the label, and the text has the operator |
| `candidate_moved` | moving the operators to other bytes leaves the term as it is |
| `no_offsets` | so no function of the term gives the places |
| `harmless` | three bundles that the inspector refuses show the same as the honest ones |

The axioms are `propext` and `Quot.sound` at most, pinned. `no_offsets` needs none.

## 4. The cases of the brief

`outside` is `(false, false) <|> (true, true)`, and `inside` is `let x := false <|> true; (x, x)`. The first five are bundles that the kernel accepts.

| Case | Kernel | Inspector |
| --- | --- | --- |
| honest, for both pairs | accepts | **accepts** |
| `borrowedFive`: four of `inside`, the fifth of `outside` | accepts | refuses, for either text, and names the program |
| `wildFive`: a constant for the constructor test | accepts | refuses |
| no query for the second field, the first stands in its place (`twice`) | accepts: `inside` has one bit in both fields | refuses |
| changed place: the honest programs, with the label 2 in the term and in the table (`moved`) | accepts | refuses: not the term of the text |
| a program with another name and the same value | accepts | refuses |
| the same under one family's names (`mixed`, `loose`, `doubled`, `lacking`) | | refuses, by the body, or because `second` is missing |
| stale: the record has the new text and the programs are from the old one | | refuses: another meaning |
| stale: the client expects a newer text than the imported record has, by one space | | refuses |
| a record that another module adds later | | refuses |
| a notation that meant something else where the queries were declared | | refuses |

**Behaviour isn't provenance.** By `harmless`, the first three refused bundles show every client what the honest bundles show. Nothing that a client can see would refuse them, and for a client's theorem nothing has to.

## 5. What can be found without a record

`pairOf` reads the five lifted bodies and no text. The generator binds the pair once in each query, so in an honest family **the same expression stands in all five**, and each `match` uses a function of its own query. That is enough to refuse `borrowedFive` and `wildFive`.

| | Found from the bodies | Lost |
| --- | --- | --- |
| The five observe one pair | yes | |
| Each query has its own function | yes | |
| Which field a function returns | not by `pairOf`: `doubled` passes. The proofs of the bundle say it, up to behaviour | |
| Place of an operator, spaces, parentheses | | yes |
| Whether the pair was written once or five times | | yes: REP11's five separate queries give the same expression |

**A finding about names.** REP15 checks the names of the generated functions. That can't be extended to every constant below them. Lean keeps one `match_1` for each form of `match`, so `p.second` may use the one of `p.first`, or one from another module, depending on what was declared before. The first version of the inspector refused honest families for this reason. The comparison now replaces each of Lean's own matchers by its body. The generator's functions `q.M1.L` aren't shared in this way.

## 6. Where it ends

* **The first false claim that passes** is `forged`: programs made from one text, beside a record of the same text with one more space. The record was written by hand in the same module. Bodies and term can't show it, by section 5.
* **`byHand`**: five queries and a record, all written by hand. The inspector accepts, and its claim is true. It doesn't claim that the producer was used.
* An environment extension wouldn't close this, since any Lean program can write to one. What a real command adds is that the record is written by the command and not by a person. Trust in the record is trust in the module that has it.
* **The file on disk** isn't looked at. Whether an `.olean` belongs to the present source is Lake's question.
* **Compiled code** isn't compared. The bodies are those that the kernel has.
* **Another version of the generator** makes the inspector refuse old programs, since they aren't what it writes now.

**Covered**: closed pairs of `Bool`s with at least one choice, in REP7's language (values, choices, pairs, shared `let`). **Not covered**: a pair that uses other definitions, a pair without a choice (its lift takes no supply, and `Queries` needs one), arguments, other types.

## 7. What follows

**For Tim: whether to have a command** that builds the five from one text. This prototype shows what it would need: the producer, one string as the record, the inspector as its last step, and the evidence of REP26 (the four `#logic_follows_match`, the table, and the constructor test's equations), which the tests here still write by hand. It would extend no trusted evidence: the bundle's theorems don't depend on the record.

If provenance matters only as "all five observe one generated pair", `pairOf` does it without a record.

## 8. Tests of the inspector

Each check was taken out in turn, and the tests failed every time: the comparison of the text, the missing query, the module, the meaning, the bodies, the slots, the term, `pairOf`'s comparison, the treatment of Lean's matchers, and the clean-up after the generator has run again.

**Finite controls**: the cases of section 4, and the equality of the bodies of `out` and `far`. **Kernel proofs**: section 3, and the bundles of section 4. No timing claim is made. The inspector takes about a second for a family, nearly all of it for writing the five again.

## 9. Commands and outcomes

Lean 4.36.0, four cores, 25 December, on `e246aad5c` plus this step with its imports, inventory lines and pins.

| Command | Outcome |
| --- | --- |
| `LEAN_ABORT_ON_PANIC=1 lake build --wfail` | passed, 2210 jobs |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 42,377 declarations, no violations |
| `lake exe coverage`, after `--repin` | passed: 44,113 pairs in 939 modules, 660 pin files agree. This step adds three pin files, for the queries of its tests |
| `lake exe inventory` | passed: 1000 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `python3 scripts/gen-e3-company.py --check`, `python3 scripts/value_readers.py` | passed |

The two test modules with generated queries take about half a minute each to build, because twelve families are declared and eight are written again.

Left to CI: the self-tests of the checks and of the integration scripts, and `mypy`.
