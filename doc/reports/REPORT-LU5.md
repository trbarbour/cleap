# Report: step LU5 (a first run from the guides, and a warning for a choice after guards)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1147.md`, LU5 · base: main 087b1f36 with the repair of PR 1205, Lean 4.36.0 · rule: `Cleap/Meta/ChoiceScope.lean` · tests: `Cleap/Tests/LU5Tests.lean` · protocol, scripts, runs and patch: `scripts/lu5` · trace: `doc/trace/LU5.md`

**The guides work as written. A clean checkout gave its first answer after three and a half minutes, and a small desk schedule of my own was answered rightly at the first try. The mistake with brackets still gives a wrong plan without a word. A warning catches it, and speaks for only 2 of the repository's 2,016 logic definitions, which show the mistake on purpose.**

- **This was a scripted rehearsal.** No new reader was available, and I know the code. It shows that the instructions are right, not that they are easy.
- **Adopted:** Tim chose on 27 December 2026 to have the warning on for everyone (section 4).
- **Still open:** the new tutorial section, after a person has tried it.

## 1. The first run

| Step | Time |
| --- | ---: |
| Clone | 3 s |
| Build the first example | 202 s |
| **First answer** (`at13`: "has a result: 1") | 3 s, **208 s in all** |
| Build `#logic_neg_find` | 65 s |
| The guide's three questions with it | 1 s |
| The tutorial's own query | 2 s |
| **A desk of my own**, six questions | 3 s |

These are times of the machine. Reading and typing come on top. Every block of the first session and the tutorial's first block gave what the guide says.

**The desk.** Ada and Ben cover Monday (5 hours) and Tuesday (4). I changed the tutorial's query and asked. All replies agree with a list of all plans (12, and none without Ben's Monday):

| Question | Reply |
| --- | --- |
| Is there a plan? | yes: Ada 1 and 2 hours, Ben 4 and 2 |
| And if Ben is away on Monday? | no: `aMon ≤ 3`, `bMon ≤ 0` and `5 ≤ aMon + bMon` can't hold together |
| Can Ada have 0 hours on Monday? | no: `bMon ≤ 4`, `5 ≤ aMon + bMon` and `aMon ≤ 0` |
| Can she have 1? | yes |

**What the guides don't say.** I then tried ten things that a reader might write. Some are fine:

| Written | What happens |
| --- | --- |
| `atom!(5 ≤ aMon + bMon)`, `atom!(3 * aMon + …)`, `desk.input (benMon := 0) …` | works, but the guides show no sum, no product and no names |
| a `noncomputable def` around a request | works |
| the same as a plain `def` | "Failed to find LCNF signature for desk.replyAny". The word `noncomputable` isn't mentioned |
| `5 ≤ aMon + bMon` without `atom!`, or `aMon + aTue` as the result | "failed to synthesize HAdd N N", then five more errors that follow from the first |
| `atom!(5 - bMon ≤ aMon)` | "unexpected token '-'; expected logicRel", then five more |
| a pair as the result | "run `#logic_pair_source` first", then two more |
| a choice with the tutorial's list of rules | "unanswered", and the reason names the missing rule `alternatives`, which helps |
| **a choice without brackets** | **a plan with 4 hours for Ben on the day he is away**, and no message |

Two more things have to be known: a question about one value is about the query's *result*, so Ben's Monday needs another query; and `#logic_neg_find` needs a table although it doesn't use it.

`scripts/lu5/tutorial.patch` adds one section to the tutorial for all this, with the desk as its example. I ran its blocks in the printed order in the clean checkout, the deliberate mistake included, and compared the replies with the text.

## 2. The trial of the warning

The trial's linter stood in `scripts/lu5/Warn.lean`, and only files that import it had the warning. It is replaced by the one in section 4. The numbers here are the trial's.

`g &> x <|> y` means `(g &> x) <|> y`. For step LU3's example the warning stands at the `<|>`:

```text
these guards hold only for the alternative on the left of this `<|>`: `atom!(a ≤ ma)`, `atom!(b ≤ mb)`, `atom!(need ≤ a + b)`, `atom!(1 ≤ a)`
`<|>` binds more loosely than `&>`, so `g &> x <|> y` means `(g &> x) <|> y`.
• If one of them is meant for the other alternatives too, open a bracket after it, and give an alternative with guards of its own brackets too: `g &> ((h &> x) <|> y)`.
• If not, write brackets around each guarded alternative: `(g &> x) <|> y`.
Either way this message goes away.
```

- **How it works.** `boundaries` reads the text of a definition, where the brackets still are. It is an ordinary function of the syntax. A Lean linter called it on each command, with an option to switch it off.
- **It changes no meaning.** The tests' definitions were compiled without the linter, with it, and with it switched off: 395 constants, the same by the hash of each type and term. A linter runs after the definition is made.
- **Both repairs mean what the message says.** With the brackets of the last line `loose` is the same definition (`rfl`). With the first repair the generated graph has `b ≤ 2` before both alternatives.
- **Where it speaks and where not** is as fixed in the protocol, all cases: nested choices, rows of three (one message, at the first place), `let`, `match`, arguments, `=:=`, comments with brackets in them. It is silent for both kinds of brackets, for choices without a guard before them, and in ordinary Lean code.

**How often would it disturb?** Of the 2,016 definitions marked `@[logic]` in the checked-in files 515 have a choice. It speaks for **2**: `loose` in LU1's tests and in LU3's client, both written to show the mistake. So this code always has the brackets already. All of it was written in this project, so it says nothing about how often a user leaves them out.

**What it doesn't do.** It can't know what is meant: someone who wants guarded alternatives in a row must write brackets, or switch it off. It reports one place for each row, so a second place in the row shows only after the first is settled. In a build with `--wfail` a warning is an error, and the two examples would need the option.

## 3. What I recommend

1. **Adopt the warning** in the library, on by default, for definitions marked `@[logic]`. This is a message that every user sees, so it is Tim's decision. Precedence stays as it is.
2. **Let one person who doesn't know CLeaP try the patched tutorial** before it goes in. That is the test that I can't do.
3. The message for a plain `def` could say `noncomputable`. It comes from Lean's compiler, so the tutorial is the cheaper place.

## 4. Adopted: on for everyone

- **Every file with `@[logic] def` has the warning.** The linter is in `Cleap/Meta/Surface.lean`, beside the syntax `&>`, and the rule is in `Cleap/Meta/ChoiceScope.lean`. The message is the trial's, with Lean's own line about the option at its end.
- **`set_option linter.cleap.choiceScope false`** switches it off for a file, or with `in` for one definition. `linter.all` does so too.
- **It reads logic definitions only.** The trial read every command. In the library's largest files that took up to 0.26 s. Now the same files take under 3 ms.
- **It still changes no meaning:** 496 constants of the tests are the same with the option on and off. The new `mutual` block needs the option line on both sides: any `set_option`, also an unrelated one, changes the number in one lemma's name.
- The two examples that show the mistake on purpose have the option. Nothing else in the repository needed a change.

## 5. Reproduce

```sh
lake build Cleap Cleap.Tests.LU5Tests
python3 scripts/lu5/check.py same && python3 scripts/lu5/check.py count
git apply scripts/lu5/tutorial.patch      # at the root of a checkout, then follow the tutorial's section 5
```

`scripts/lu5/first/runs.jsonl` has each command of the first run with its time, its source and its replies. The messages about generated declarations are left out.

**Trusted:** for the replies, Lean's kernel, and for the count, the parser and the script. **Axioms:** nothing is proved here except one equality by `rfl`.
