# Report: step M38 (rounding derivations at the command's boundary)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-625.md`, M38 (PR 654) · base: main c353322, Lean 4.36.0 · model and proofs: `Cleap/Bridge/M38Rule.lean` · queries: `M38Client.lean` · tests: `M38Tests.lean` · trial: `scripts/m38` · trace: `doc/trace/M38.md`

**A derivation with rounding can be a certificate of the command's kind, for the guards and for a requested value, and it excludes on the original request. The part of the command that builds replies takes it as it is. What is missing is small: 19 changed lines in step M19's evidence let `#logic_neg_confirm` prove an exclusion that no multipliers give. I tried that on a copy.**

- **Two rules, kept apart.** One is about the guards and says "no result". The other also uses the equation of a requested value and says "not this value".
- **Two premises at most.** The check passes, and for the second rule the value is total. The user supplies no rows, dimensions or signs.
- **Nothing is lost.** Every certificate that a table has today stays the reply. "No rule applies" is given up only where the new finder stops.
- **Wrong evidence is refused with its place and reason**, after each of the changes that the brief asks for.

No rule, table, command or default is changed here.

## 1. The design

| Choice | Taken | Why not the other |
| --- | --- | --- |
| Where the rules live | a library of their own, `libRound`, added with the existing `RuleLib.sum` | as one more kind under `guardsClash` and `valueClash` (step M18's `extend`), every table that has these rules today could lose "no rule applies" without having asked for anything |
| One rule or two | two roots, `guardRounding` and `valueRounding`, with a certificate constructor each | with one root the scope would have to be found from the lines of the derivation. Now a certificate about a value can't be used for "no result" |
| Which reply comes first | the old checker's (`beside`) | with step M33's finder first, old replies would change their evidence |
| Who finds derivations | any function with step M30's type of reply, where an exclusion needs an accepted derivation and a point needs a proof | a finder that is trusted, or one that has to prove something about terms |

`beside` takes **any** two checkers, so it also works for a query with hints or with a supplied checker.

## 2. What each rule needs

| | For the guards (`guards_licence`) | For a value (`value_licence`) |
| --- | --- | --- |
| Says | no total value is a result | this value is no result |
| **Reading of the term** | the rows are `system (numIx ρ) 0 e`: the leading private numbers and the guards after them, built from the request | the same with `valueSystem`: two more rows where the result is read as one private number and a constant. Where it isn't read, the rows are those of the guards |
| Direction used | every result gives a solution of the rows (`system_sol`) | the same with the equation (`valueSystem_sol`) |
| **Dimensions** | none to supply. Each row of a request has one coefficient for each unknown (`widths`), so the check never refuses a row for its length (`find_width`) | the same |
| **Definedness** | no premise: the statement is about total values | `Total v`, which a request to the command has as a field |

What isn't needed, and what happens at the edges:

- **The other direction isn't used.** The rows may say less than the term. `rows_say_less` has a term without a result whose rows have a solution. Then no derivation passes, and the reply claims no result either.
- **`Total v` can't be left out.** The undefined value is derived by every term, and the check of the evidence passes there for `tight` (`total_needed`).
- **The input needn't be total** (`input_undefined`). The command itself answers only at total inputs.
- **A term with choices** has no rows after its first choice. A derivation for each alternative would be another step.
- **A derivation about a value that names no row of its equation** is one about the guards, and `guards_of_value` turns it into the stronger rule. Step M28 has a rarer case, where a derivation that uses the equation still excludes every value. This rule doesn't see that.

## 3. An example that multipliers miss

`tight` is step M30's `E:669`, written as a query for the public commands. It has the same rows (`same_rows`).

| | Reply to "is there any result?" |
| --- | --- |
| Rule `freeN`, with any multipliers | refused, for all lists (`no_multipliers`) |
| The command today | undecided: "no certificate found" |
| `beside`, with step M30's finder | "no result", with a derivation of three lines, one of them a division by 2 (`tight_replies`) |
| The derivation alone, without a search | the same status, as an answer of the command's type (`tight_answer`), and `Excl` for the original input and term (`tight_none`) |

For a value: `oddRest` of step M23 has results, and 0 is none of them. The derivation needs the equation, and no sum excludes 0 (`odd_zero`, `odd_answer`).

## 4. Changes and refusals

Each line changes one thing. Lines are counted from 0.

| Change | Evidence about the guards (`tight`) | Evidence about a value (`oddRest` at 0) |
| --- | --- | --- |
| Another row | another sum follows in line 0 | the same |
| A row that isn't there, or the line itself | refused by that reason | the same |
| Divisor 1 | line 1 says another row | the same |
| Divisor 0, or 3 | refused; for 3 with the coefficient that it doesn't divide | the same |
| Another unknown or row as the second source | another sum, or no such unknown | the same |
| The requested value | passes for each value, as it says "no result" | refused at 1, a result. Refused at 2 too, which isn't one |
| A constant in the program | refused: line 0 no longer follows | the public number 8 for 7: refused |
| The scope, or a table without the rule | "not enabled" | "about one value" |

**In three of the changed requests there is a result, and there no derivation at all passes**, of either rule (`nothing_passes`).

**What stays** (`M38Tests`, last part):

- **Old certificates**: `round3H` keeps its multipliers, though the new finder has a derivation too (`old_first`, `beside_keep`).
- **Tables without the new rules** have their old status for every value and every request, but for the checker's name (`same_without`, `beside_off`).
- **"No rule applies"** stays where the finder has a point, since a point refuses every derivation. Where it has a derivation the value is excluded instead. Where it stops the reply says "no certificate found", and names the two new rules as open (`misses`).
- **A finder with a wrong derivation** changes nothing but that name and those two rules (`wrong_finder`).

## 5. The smallest missing interface

The shell (`reply`, `replyAny`, their statuses, `Absent`, step M19's `Enabled`) takes any `RuleLib`, so nothing is missing there. The public commands know the library `libXV` by name. Given an answer over the larger library, `#logic_neg_show` says "the table's roots do not reduce" and `#logic_neg_confirm` says "the table isn't one of the command's library". Both refusals are in the tests.

| | What has to change | How I know |
| --- | --- | --- |
| **A. A theorem from supplied evidence** | two constructors in `M19Cert.Evidence`, with their root, scope, check and two proofs: 19 changed lines in one file. `#logic_neg_confirm` itself stays as it is. The roots are `guardsClash` and `valueClash`, as step M15 chose for its sum | tried: `scripts/m38/run.sh`. Both examples are proved, three wrong requests are refused, and step M19's tests pass. `M33First` matches on the evidence and needs the two new cases |
| **B. The table's own replies** | two roots and two certificates in `ValRule`, the lines for them in its search and inventory, and in `NegTableGen` the names and the readers and writers for roots and certificates. Before that, step M23's check has to move, since `M23Round` imports `ValRule`, by way of `M15Sum`. All that it takes from there is `firstNeg` and its lemma | read, not tried |

**A changes no reply and no claim about a table**, since that command states an exclusion and nothing about the table. The two new refusals say only "it doesn't check". The line and the reason are in `Refused`, and a reader for them would be more work.

**B needs a finder as well.** In this model a miss runs the finder up to three times (for the certificate, for the claim and for the open rules). A reply of the command should ask once and keep the answer.

## 6. Recommendation

For Tim to decide, in this order:

1. **P1. Take A.** It gives a user the exclusions of steps M23 and M30 at once, from a derivation that any program may have found.
2. **P2. Take B only together with a finder** (REPORT-M33, P1). Without one no table would ever use the rule. Use two roots of their own, so that no present table changes.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m38/run.sh DIR` for the trial (13 s here after a build). `lake build Cleap.Bridge.M38Tests` for the rest. No times are claimed.

**Run locally**, all with exit code 0, on Lean 4.36.0, with main b28f1b6 merged: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, and the trial.

**Compiler settings:** the package's own.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M38Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel. A finder isn't trusted, nor is the text of a derivation.

**Open:** derivations for a term with choices; evidence in the command's words, with the line and the reason; and whether users have such requests (REPORT-M33, P4).
