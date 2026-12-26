# Report: step REP34 (can one text produce the five observations with all their evidence?)

25 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-625.md`, REP34 · Started from `c353322b` · New module `Cleap/Bridge/REP34Assemble.lean` · Tests `Cleap/Tests/REP34Producer.lean`, `REP34Made.lean`, `REP34Five.lean`, `REP34Registration.lean` · Timing `scripts/rep34/cost.py` · Trace `doc/trace/REP34.md`

## 1. Answer

**Yes.** One line, `run_cmd produceFive p "<text>"`, declares the five queries, keeps the text once, proves everything that REP26's bundle needs, and runs REP30's inspector last. Nothing is written by hand. If any step fails, the inspector included, nothing stays. Ten different texts are produced in the tests.

**Recommendation: no public command now.** Keep the producer as a test tool, and use the new theorem `Five.assemble`. It takes the term's own table of places, so it removes the handwritten tables without a generator (section 6 has the count). What a command would add to that is the record and the inspector's answer, and no client outside the tests asks for either yet.

**This step's tests emit recorded declarations**, through `addGenDef`, `addGenThm` and `#logic_follows_match`. No command, attribute or deriving handler is added.

## 2. What is produced

In this order, all or nothing:

| Name | What | Level |
| --- | --- | --- |
| `p.whole`, `p.first`, `p.second`, `p.seen`, `p.reverse` | the five queries, with one piece of syntax | |
| `p.text` | the record: the string | text |
| `p.written`, `p.term` | the text with its places, and its term, both as data | text |
| `p.read` | theorem: `p.term` is the candidate of `p.written` | text |
| `p.place` | theorem: every entry of the term's table is an operator of `p.written` | text |
| `p.whole.follows` and three more | the four `match` obligations, by REP6 | behaviour |
| `p.seen.tests` | theorem: the constructor test's function has its five equations | behaviour |
| `p.five` | the bundle, `∀ n, Five p.term n` | behaviour |
| | REP30's inspector, on what stands in the environment | text and structure |

**Neither table is written.** `placeOf e` is right for every term `e`: REP11's `origins_placeOf` proves it for the four queries, and REP17's `covers_of_placed` for the constructor test. `Five.assemble` puts them together. A test compares the result with REP26's handwritten bundles: the same terms, the same entry, the same answers to every client.

## 3. Which claim needs what

| Claim | Needs the text | Needs the five bodies | Needs the proofs | Checked by |
| --- | --- | --- | --- | --- |
| the five show what the term shows, and clients can't tell two such bundles apart (`Five`, `five_iff_clients`) | no | no | yes | the kernel |
| all five observe one generated pair (`pairOf`) | no | yes | no | a program |
| an identity leads to an operator's byte in `p.written` (`p.place`) | yes | no | yes | the kernel, about the data `p.written` |
| the string has this `p.written` | yes | no | no | Lean's parser and REP7's reader |
| the five are what the generator writes for the string | yes | yes | no | the inspector, a program |

No claim in one row follows from another row, as the next table shows. **The inspector is outside every proof**: `p.five` has the same axioms and the same statement without it.

| Case | Kernel | `pairOf` | Inspector |
| --- | --- | --- | --- |
| produced: six texts | accepts | one pair | accepts |
| the same programs, asked for with other blanks, or with `α` for `x` | accepts | one pair | refuses: another text |
| borrowed: four queries of one pair, the constructor test of the other | accepts | refuses | refuses |
| a wildcard for the constructor test, where the pair is there already | accepts | refuses | refuses |
| the bundle of another family with equal programs | accepts | one pair | refuses: other names |
| a matching record attached afterwards, same module | | one pair | **accepts** |
| **a wrong record attached afterwards, same module** | accepts, places included | one pair | **accepts** |
| a matching record attached in another module | | one pair | refuses |

**The wrong record** (`forged`): the queries were made from one text, and the record and all the evidence from the same text with other blanks. Every theorem is true. `forged.place` leads to byte 33, where the recorded text has its operator. The text that was used has it at byte 15. So no producer can certify history by what it leaves behind: the evidence is about the record, and the record is as good as the module that has it.

## 4. Places

* **Blanks and comments**: `(false, false) <|> (true, true)` has its operator at byte 15. With a comment, a line break and more blanks it is at byte 33. The term and the five programs are equal, constant by constant.
* **Characters of several bytes**: `let x := …` and `let α := …` have the same number of characters before the operator, and the bytes are 15 and 16. The comment `/- é, ∀ -/` makes the difference three: byte 33 is character 30. Counted in characters, both places would miss the operator, which the tests check.
* **A limit**: a string with `\r\n` in it is refused. Lean's parser turns it into `\n` before it counts, so each place after it would be wrong by one. The reader compares the bytes at each place with `<|>`, and that catches it.

## 5. What stops the wrong queries

The step that declares the queries can be replaced in a test. Each row is one mistake there.

| Mistake | Stopped by |
| --- | --- |
| `whole` is from another text | the comparison of its meaning with the text |
| a projection from the other pair, or the wrong projection | REP6: no proof found |
| the constructor test of the other pair | its equation fails |
| a wildcard for the constructor test | it has no function of its own |
| **one query from `let x := …; let y := x; (y, y)` in the family of `let x := …; (x, x)`** | **only the inspector** |

In the last row the kernel has accepted the bundle, and rightly, since the behaviour is the same. This is the one thing that running the inspector last adds to the evidence.

## 6. Failures and retry

* **Injected**: a kernel failure after the queries, after the first declaration, after the bundle (just before the inspector), and after the inspector. Each leaves no declaration, no recovery axiom and no entry of any extension. A retry under the same names adds all 249 constants.
* **The inspector refuses** after all the evidence stands: nothing stays, and the producer then succeeds under the same names.
* **Real ones**: a notation that means something else, a name that is taken, a second run.
* **Registration**: every constant that the producer adds itself is recorded for the audits. A record that is dropped on purpose is found.

Two findings about generated definitions, useful to anyone who writes such a command:

1. **`addGenDef` makes no code.** A client that evaluates `p.text`, or computes with `p.term`, then gets an error or a panic in Lean's compiler. The producer therefore asks for the code itself. I didn't look at which landed commands leave data without code.
2. **`#registration_check` would refuse such a command.** It admits the plain copies of `@[logic]` definitions only if the command's syntax has as many `@[logic]` definitions. A command that writes the five itself has none. The test gives the number, and without it the check fails. A public command would need a change to this audit rule.

## 7. Cost

One family for `(false, false) <|> (true, true)`. Each figure is the wall time of one new Lean process, imports included. All arms have the same imports.

| Arm | Written by hand beside the queries | First round, s | Median of six more, s | Least to most, s | `.olean`, KiB |
| --- | --- | --- | --- | --- | --- |
| imports only | | 0.78 | 0.70 | 0.68 to 1.02 | 1 |
| five queries by hand | | 2.41 | 2.35 | 2.26 to 2.79 | 728 |
| with evidence as in REP26 | 11 items, 21 lines | 2.43 | 2.56 | 2.42 to 2.69 | 797 |
| with evidence by `Five.assemble` | 7 items, 10 lines | 2.44 | 2.47 | 2.37 to 2.91 | 765 |
| producer without the inspector | none | 2.80 | 2.88 | 2.51 to 3.12 | 766 |
| **producer** | none | 4.50 | 4.54 | 4.00 to 5.18 | 766 |
| producer, two families | none | 7.80 | 7.58 | 7.33 to 8.79 | 1271 |

* **The queries are the cost**, and not the evidence: 1.6 s of 2.5 s. The evidence takes 0.1 to 0.2 s.
* **The inspector costs 1.7 s**, since the generator writes the five again. So a produced family takes about 4 s after the imports, against 2 s by hand.
* **It leaves nothing in the `.olean`.**

Seven rounds, the order reversed in every second one, no failed run. Lean 4.36.0 with the project's options, Linux 6.18, an Intel Xeon at 2.30 GHz with four cores, nothing else running. The first round isn't a cold start, because the libraries had been read before. Differences below 0.3 s are within the spread. The rounds were measured before the producer's two replaceable steps became plain arguments; the work it does is the same.

## 8. Whether a command earns its cost

| For | Against |
| --- | --- |
| no evidence by hand, and no copy of the text to keep equal in five places | with `Five.assemble` seven short items are left, and six of them read the same for every pair |
| the record and the inspector's answer come with it | nobody outside the tests uses a family of five yet |
| | it covers closed pairs of `Bool`s in REP7's language and nothing else |
| | an entry in the lists of generators, four rollback tests and a changed audit rule |
| | the inspector writes the queries a second time |

I would look at this again when a client outside the tests needs a second family, or when pairs of other types can be read. If a command is wanted then, `produceFive` is its body.

**Not covered**: arguments, other types, pairs without a choice, pairs that use other definitions. **Not claimed**: that a produced family was made by the producer.

## 9. Tests of the tests

Each part was changed in turn, and the tests failed every time: the inspector left out, asked before the evidence, or not shown the bundle; the comparison of the meaning, the names and the wildcard left out; no `atomically`; a record with one more space; the wrong projection; no code for the data; a constant that isn't recorded. The first run missed the inspector that isn't shown the bundle. `REP34Five` has a test for it now.

**Finite controls**: sections 3 to 6. **Kernel proofs**: `Five.assemble`, `same_answers`, `harmless`, and the produced theorems. The axioms are `propext` and `Quot.sound` at most, pinned.

## 10. Commands and outcomes

Lean 4.36.0, four cores, 25 December, on `c353322b` plus this step with its imports, inventory lines and pins.

| Command | Outcome |
| --- | --- |
| `LEAN_ABORT_ON_PANIC=1 lake build --wfail` | passed, 2258 jobs |
| `lake build --no-build --wfail` | passed |
| `lake test` | passed: 42,686 declarations, no violations. An earlier run failed, see below |
| `lake exe coverage`, after `--repin` | passed: 45,937 pairs in 963 modules, 666 pin files agree. This step adds four, for the queries of its tests |
| `lake exe inventory` | passed: 1024 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh` | passed |
| `scripts/checks.d/100-E9-test-options.sh` | passed |
| `python3 scripts/gen-e3-company.py --check`, `python3 scripts/value_readers.py` | passed |
| `mypy --strict scripts/rep34/cost.py`, `python3 scripts/rep34/cost.py 7` | passed |

**The failed run**: the producer's two replaceable steps were first a structure. Lean proves theorems about each structure, and with a `CommandElabM` in a field these mention `Classical.choice`, which the audit refused. They are arguments now, and no exception was asked for.

`REP34Five` and `REP34Registration` take about a minute each to build, and run side by side. Left to CI: the self-tests of the checks and of the integration scripts.
