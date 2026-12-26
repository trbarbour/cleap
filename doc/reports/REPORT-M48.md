# Report: step M48 (what breaks if the command accepts a supplied derivation)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-654.md`, M48 (PR 692) · base: 790d90c, Lean 4.36.0 · statements: `Cleap/Bridge/M48Reason.lean` · reader: `M48Read.lean` · tests: `M48Tests.lean` · patches and trial: `scripts/m48` · trace: `doc/trace/M48.md`

**Letting `#logic_neg_confirm` accept a supplied derivation (option A of REPORT-M38) breaks two places, both in step M33's comparison and none in the product. One is a proof that Lean's build reports. The other is a measuring program that no build or CI job compiles. Each needs a line or two. No existing table, reply or theorem changes.**

- **The patch is ready as data**, `scripts/m48/extend.patch`: 37 changed lines in four files. It also names the first wrong line and the reason, which step M38's 19 lines didn't.
- **A separate command works too** (`separate.patch`). It breaks nothing, and costs 105 changed lines and a second command to keep.
- **I recommend the first.** Adoption is Tim's decision, together with one question of policy (section 6).

This study changed no rule, table, command or default. **Tim has since adopted the first way**, under the present entries (section 9).

## 1. What breaks

I applied the patch to a copy of the pinned tree and built everything, then the measuring programs of the steps that use this evidence. I did the same on main e734dbd, which has steps M39 to M45.

| Place | What happens | Seen by |
| --- | --- | --- |
| `Cleap/Bridge/M33First.lean`, `Against.no` | the proof has no case for the two new kinds of evidence. Two lines | `lake build` |
| `scripts/m33/Finders.lean`, `text` | the same for a printer. One line | **nobody**: this program is outside the build and CI. I found it by building it |
| `scripts/m33/Prove.lean`, `byEvidence` | compiles, as it ends in `\| _ => none`. A derivation in the new form would count as "no theorem". No finder there makes one | reading |
| `M19Cert.whyNot`, with step M38's patch as it was | compiles, as it ended in `\| _ => .fails`. So a refusal had no reason. The new patch names every case | reading, and `scripts/m38/trial.txt` |
| `scripts/m38/confirm.patch` | no longer applies, since its change is there | reading |

**Imports:** `M19Cert` then imports `M23Round` through `M48Reason`. There is no cycle, since `M23Round` needs only `M15Sum`, as `M19Cert` does today.

**Two ways to say the same.** `M33First.Against` has a derivation of its own beside step M19's evidence. After adoption that constructor is superfluous. It does no harm, and removing it is a change to a finished study.

## 2. What stays the same

| Compared before and after | Result |
| --- | --- |
| Rules of every generated table, read from the compiled tree (`tables.lean`) | 116 tables, the same |
| What `#logic_neg_confirm`, `#logic_neg_show` and the rest print, where a test pins it | the same: the whole build and `lake test` pass |
| Step M33's three finders on its client requests | the same output, byte for byte |
| Step M19's measuring program | runs, with as many lines as in the copy with the separate command |
| Module inventory, coverage and its pins | pass. No pin changes |
| Registration, rollback and retry of `#logic_neg_confirm` | its fixture passes unchanged |

The clauses for the old evidence are untouched in root, scope, check and proof.

## 3. Requests that must be told apart

`scripts/m48/run.sh` makes these of both variants. Lines, rows and unknowns are counted from 0.

| Request | Extended command | Separate command |
| --- | --- | --- |
| "No result", evidence about the guards | proved | proved |
| "Not this value", evidence with the equation, or about the guards | proved | proved |
| "No result", evidence with the equation | refused: "it is about one value, and the request is about every value" | refused: "line 0 … uses row 3, and the request has no such row" |
| The undefined value | can't be asked: the request needs a proof that the value is total | the same |
| **Borrowed** from another value, another query or another public input | refused at line 0, with the row that follows there | the same |
| One wrong line; two wrong lines; an end that can hold | refused at that line; at the first of the two; at the end | the same |
| A table without `guardsClash` | refused: "the table doesn't have the rule guardsClash" | **proved** |
| A request for the list of all rules | refused | refused |
| An injected failure after the work, and after the first declaration | nothing is left. The retry adds two declarations | the same |
| A refusal, and a name that is taken | nothing is left | the same |

**The undefined value is why a proof of totality is needed.** Every term derives it, and the check of `D669` passes there (`M48Tests.undefined`).

## 4. The first wrong line, without trust in the message

- **What the check returns is proved to be right.** It names line `i` with a reason exactly where every line before `i` follows and line `i` fails for that reason (`check_line`). It names the end exactly where every line follows and the end isn't there or can hold (`check_last`).
- **The words are only a message.** The command reads the refusal by reduction and prints it. The theorem comes from the check, by the kernel. A fault in the reader could give a wrong or missing text and never a theorem.
- **A result has a refusal for every derivation** (`not_of_derives`), so nothing about a request follows from a refusal. The message says that other evidence may exist.
- **All ten reasons are read back as they are** (`M48Tests.readsBack`). A new reason in step M23 stops the tests until it has a case there.

## 5. The two designs

| | Extend `Evidence` | A command of its own |
| --- | --- | --- |
| Files changed; new files | 4; none | 4; a module, a fixture and their two inventory entries |
| Changed lines | 37 | 105 |
| Clients that match on evidence | break where they name every case (two places) | none |
| The theorem | step M19's `AbsentBy` and `ExcludedBy`: the rule is enabled, the evidence checks, the exclusion holds | new ones, `NoneBy` and `NotBy`: the derivation checks, and the exclusion holds |
| **The table's list of rules** | respected | not read |
| Registration | nothing new | a fixture, two lines in `E8Rollback` and one in `Audit/Registration` |
| For a user | one command for all evidence | two commands, and the kind of evidence decides which |
| Taking it back | reverse the patch. Theorems made with derivations go | the same, and the new module goes |

**For the extension:** the break is small and Lean reports it, users have one command, and a table's rules keep their meaning. **For the separate command:** finished studies stay as they are, and a derivation needs no rule. The second point is also its weakness: a table that left the rule out would no longer say what may be used about it.

One trap of the separate command: `Audit/Registration` finds a forgotten generator module only by a name like `*Gen*`. `M48ConfirmTests` would be missed if nobody added it to the list by hand.

## 6. Recommendation, and what is left to decide

1. **P1. Adopt `extend.patch`**, if supplied derivations are wanted. It has the reason for a refusal, and the repair of both places in step M33. Its trial, `extend.lean`, can become its test.
2. **P2. Which rule permits a derivation?** This is a question of policy. The patch takes `guardsClash` for the guards and `valueClash` for a value, as step M15 did for its sums. So the 52 tables with the first rule and the 19 with the second would accept derivations at once, though their own search has no rounding. No reply changes by that. The other way is a rule of its own for each (as in `M38Rule`). Then no present table accepts a derivation, and `ValRule` and `NegTableGen` have to change, which is part of option B. **I recommend the present rules**: the claim is about the same guards and the same equation, and the evidence is in the statement for anyone to see.

Option B, a finder in the command, isn't touched, as the brief asks.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m48/run.sh DIR`, about ten minutes after a build. `lake build Cleap.Bridge.M48Tests` for the statements. No times are claimed.

**Run locally**, all with exit code 0, on Lean 4.36.0, with main 33310d4 merged: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, and `scripts/m48/run.sh`. Left to CI: `scripts/test-checks.sh`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M48Tests`. The two theorems of the trial have the same. No hole, choice or audit exception.

**Trusted:** Lean's kernel. The supplied derivation, its text and the message aren't.

**Open:** a derivation for a term with choices, as in REPORT-M38; and whether users have such requests at all (REPORT-M33, P4).

## 9. Adopted (26 December 2026)

**`#logic_neg_confirm` now accepts `.guards D` and `.value D`.** What this report calls rounding is **exact integer bound tightening** in the decision, [`doc/DECISION-M48.md`](../DECISION-M48.md), and that is the name to use. Tim chose option A with the present entries: `guardsClash` permits a derivation about the guards, and `valueClash` one with the equation of the requested value. An entry permits a claim, not a way to prove it. So the 71 entries of section 6 now permit more evidence than before.

What changed is `extend.patch` as it is, with documentation, tests and the audit pins of one test query. It applied to main b2cd9800 without a change.

| Condition from the reviews (PRs 726 and 754) | Where it holds |
| --- | --- |
| A value exclusion keeps the proof that the value is total | `ExcludedBy.of` still has that premise. `M48ConfirmTests`: the request for the undefined value, and `never_undefined` |
| Totality isn't needed for "no result", and evidence about one value never gives it | the refusal for `oddRest` |
| A table without the entry is refused | `M48ConfirmTests`: `bare`, `pinnedOff`, and `entries`, where the evidence itself is right |
| The programs of step M33, which no build compiles | they compile, and their 216 lines of replies to the client requests are the same byte for byte. The programs of steps M19 and M39 compile too |
| No automatic search, reader or default changes | the diff. Without `by`, the command still proposes only certificates and sums |

The trial's requests are now tests with pinned messages, in `Cleap/Bridge/M48ConfirmTests.lean`. `scripts/m48/run.sh` and `scripts/m38/run.sh` need a tree from before the adoption.
