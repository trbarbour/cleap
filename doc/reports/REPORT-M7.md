# Report: step M7 (a repeated unknown; any witness under coupled guards; a maximum)

22 December 2026 · brief: `doc/TASK-M7.md` (PR 317) · design: `doc/DESIGN.md` D41, D43 (not edited) · new modules: `Cleap/Bridge/M7One.lean`, `M7Least.lean`, `M7Fixed.lean`, `M7Any.lean`, `M7Alts.lean`, `M7Member.lean` · clients: `M7Client.lean`, `M7Max.lean` · tests: `M7Tests.lean`, `M7MaxTests.lean` · trace: `doc/trace/M7.md`

**Status: M7.1 to M7.4 complete. H1 to H4 hold; T1 to T7 pass, through the public commands.** M7.1 and M7.2 landed as one change (PR 322), M7.3 and M7.4 as another.
- **Near the root:** nothing changed in `Keys`, `Connect`, `Lift` or `Capability`.
- **Axioms:** `propext` and `Quot.sound` only, pinned in `M7Tests` and `M7MaxTests`.

## 1. What the replies say now

`a + a` with `lo ≤ a ≤ hi`, and with a second unknown under `2 ≤ b`, `2b ≤ a`:

```
has a result: 4, with a = 2 (checked: every guard holds there, and the result is the requested value)

certified: this value is excluded, by the rule outsideImage (…)
reason: no preimage: every result at this input is a multiple of 2

certified: this value is excluded, by the rule valueClash (…)
reason: the value fixes one private unknown, and with it guard 2 fails at a = 2 and b = 2 and above, where the other guards allow nothing smaller
```

"Is there any result?" for `lo ≤ a`, `lo ≤ b`, `a + b ≤ h` at `lo = 2`, for `h = 4` and `h = 3`; for `a ≤ b`, `b + 1 ≤ a`; and for `5 ≤ a + b`:

```
has a result: 4, with a = 2 and b = 2 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)

certified: no result at this input, by the rule guardsClash (tree guardsClash(guard 3, private numbers at least 2, 2); every total output excluded)

reason: undecided: still climbing after 200 steps towards numbers that satisfy the guards

reason: undecided: guard 1 pushes up two or more private unknowns, so the search left it out; it fails at a = 0 and b = 0, the least numbers for the guards that were searched
```

The maximum of `a ≤ p` and `b ≤ q`, each side with its own guard (`(b ≤ a &> a) <|> (a ≤ b &> b)`), at 5, for `p = 3`, `q = 9` and for `p = q = 3`:

```
has a result: 5, with a = 0 and b = 5 (checked: every guard holds there, and the result is the requested value)
the result is alternative 2 of 2 (right)

certified: this value is excluded, by the rule alternatives (tree alternatives(valueClash(guard 1, private numbers at least 5, 0), valueClash(guard 2, private numbers at least 0, 5)); …)
reason: each of the 2 alternatives excludes it:
  alternative 1 (left): the value fixes one private unknown, and with it guard 1 fails at a = 5 and b = 0 and above, where the other guards allow nothing smaller
  alternative 2 (right): the value fixes one private unknown, and with it guard 2 fails at a = 0 and b = 5 and above, where the other guards allow nothing smaller
```

**M7.4, end to end, with no hand proof (acceptance 1).** `#logic_graph maxF public p q` generates, by step G13.3,

```
maxF.graph_iff : selGraph maxF.sel maxF.body (p, q) v ↔ ∃ a b, a ≤ p ∧ b ≤ q ∧ (b ≤ a ∧ v = a ∨ a ≤ b ∧ v = b)
```

(numbers written without `Val.ofNat`), `#logic_neg_table` the replies above. For a reader, `max_iff` in `M7MaxTests` restates it: the results are the `max a b` with `a ≤ p`, `b ≤ q`, which are the numbers up to `max p q`. `replies_graph` shows that the replies speak of the same graph: the certificate puts 5 outside it at (3, 3), and the member's numbers put 5 in it at (3, 9).

## 2. Findings

**F1. The reply that M6 pinned as undecided needed more than X1.** `M5Tests.dbl` returns `a + a`, and has a second private unknown `b` that only the guards read. `onePoint` gives `a`; whether some `b` fits is then a question about the guards alone, which is the question of M7.2. So the two parts meet: the value fixes one number, the search of X3 finds the rest. This gives a fourth rule, `valueClash` (X4's certificate at a fixed number). With two private numbers it always decides, if the search ends (`fixed_decides`, `fix_two`): with one of them fixed, a guard can push up only the other.

**F2. X1 needed no new rule.** The one-unknown reader sits behind the old one (`imgU?`), so `valueGuard`, `outsideImage` and the member's proposal serve `c·a + k` as they stand. Two new reasons: a multiple of the coefficient, or that and a constant more.

**F3. Refuting is sound with guards left out; proposing is not.** A guard outside X4's class is left out of the search. If the others clash, there is no result, whatever the omitted guard says. If they don't, the numbers found are only a proposal, and the check at those numbers includes the omitted guard. So `k ≤ a + b` is answered at `k = 0`, and undecided by name at `k = 5` (X5).

**F4. The certificate is short and nothing in it is believed.** It is the guard and the numbers reached. The checker runs the search again and compares, so a certificate that names a guard that can be met, or another point, is refused (T4).

**F5. An endless climb costs nothing noticeable.** 200 steps, each over a few guards. No bound from the constants was proved (X6), and the text claims nothing from running out.

**F6. An alternative is a term, not a new kind of line.** X7 asks for a path, guards and a result. The alternative computed here is a source term without choices, with the path beside it. So `alts_iff` holds for every term with no side condition, the rules of steps R4, M5 and M7.1 apply to a line as they stand, and the root `alternatives` adds only the list. A shared choice (`let c := A <|> B`) is decided where it is bound, so two entries that disagree on one choice can't be written (X8).

**F7. A maximum needs no cover of a fibre.** X9 expects a line without an upper end for the unknown that the side doesn't return. The rule of F1 already serves: the value fixes the side's own number, and the other number is a question about the guards. T5's exclusion is two certificates of `valueClash`.

**F8. A minimum and a maximum of three need nothing more.** The minimum is the mutant of T6 with the guards exchanged. `max3` has three private numbers and two guards a side; at 5 it has a member from each side, and at `p = q = r = 3` an exclusion by three certificates (`t5_three`).

**F9. T6, what each mutant does.** Guards exchanged, and one list of guards for both sides: each answers "5 is not a result" at `p = 3`, `q = 9`, which is wrong for a maximum. One alternative left out: a certificate is refused at any length but the list's, and no certificate at all is accepted where the value is a result (`t6_none`).

**F10. A side that is a constant was in no rule.** `lo + lo` with `lo` public reads no private number, and no reader took a sum without one. `constOut?` evaluates it; without it, `once` at 3 was undecided. It belongs to `outsideImage`, and changes no older reply's status in the tree.

**F11. Three of the new queries have no generated key proof.** `maxF`, `exchanged` and `max3` guard a side of a choice, and the walk that writes key proofs fails at such a guard, as it did for `M4Tests.maxLo`. The graph, the replies and the claims of this step don't need it; a claim that does would (P4).

## 3. How many guards of the tree are in the class of X4?

Nearly all. Counted over the leading guards of every query with a table of rules:

| Queries | Leading guards | Outside the class |
| --- | --- | --- |
| 51 before this step | 88 | 1: `2a + 3b = k` (`M6Client.coins`) |
| 59 with this step's client | 105 | 2: the one above, and `k ≤ a + b`, written for T3 |

An equation counts as two constraints; `2a + 3b = k` is outside because one of them pushes up both unknowns. The tree's queries were written as tests, so this says what the class covers, not what users will write.

## 4. Pinned replies that changed

| Where | Before | Now |
| --- | --- | --- |
| `M5Tests.x4_replies` (`dbl` at 3) | no rule applies | excluded: no preimage, every result is a multiple of 2 |
| `M6Tests` (`dbl` at 3) | undecided, result not read | as above; the test of an unread result now uses `a + a + b` |
| `A5Tests.t2` (`twoSat`, any) | no rule applies | has a result: 0, with `y = 1`, `z = 1` |
| `A5Tests`, `A4Tests` (four unanswered "any" replies) | no reason | the same status, with a reason. In three the reason is that the guards clash and the rule isn't in the table; in one, still climbing |
| `M4Tests.agree_value`, `M5Tests.agree_domains` | the value reader refuses `y + y` and `lo + y` | it reads them |
| `A4Tests` (T4, a theorem) | an absence certificate is never from the value library | or it is `guardsClash`, the one value rule about every value |
| `R4Tests` (`twoPubV`, the table's message) | no generated witness | a witness from the least numbers |

| `M4Tests` (`maxLo`, the table's message) | no generated witness | a witness from the first alternative whose guards have a least solution |
| `A5Tests` (inventory) | 19 rules, 3 of the value library | 22 rules, 6 of the value library |

The list of the library's rules grew by three in every message that prints it. `ValRule.pre?_sound` now uses `Quot.sound` beside `propext`.

## 5. Choices made, and disagreements

- **Files.** The brief names `M5*`, `M6*`, `WitnessLaw`, `NegTable*` and `M7*`. The two rules had to go into `ValRule.lean`, where the value library lives; `A4Tests`, `A5Tests`, `M1Tests`, `M2Tests`, `M4Tests`, `R1Client`, `R1Tests` and `R4Tests` changed by their pins and by the cases for new certificates.
- **X3 says to check with `reachOk`.** That function checks a given value. For "any" the value isn't given, so `valueAt?` evaluates it at the numbers, and its soundness gives the same `Reaches`.
- **The old selection law comes first.** Where it applies (one unknown, or two that no guard relates) its witness and its completeness are unchanged; the least numbers serve the other bodies.
- **"Any" is complete only as `least_decides` says** (every guard in the class, a sum as the result, the search ended). So no `witness?_complete` is emitted for these bodies, and the message says so.
- **`linesOk` of step M6 isn't used.** Its lines share one list of guards, and are fibres. The new one has the same name in `ValRule`, and takes a certificate of any value rule for each line. M6's stays, as its theorems are in use.
- **The changed text of a certificate (X10).** The list of alternatives isn't in the certificate; the check computes it from the term. A certificate that is too short is refused by the check, not by its type.
- **"No result at all" of a term with choices is not certified.** `guardsClash` needs a rule for a list too, with every side clashing. Such a request is answered undecided, with each side's reason (P3).
- **No bound for the fuel** (X6): the fixed number.

## 6. Proposals

| # | Proposal |
| --- | --- |
| P1 | A bound for the fuel where one exists. For guards with coefficients -1, 0 and 1 (differences), a search that passes the sum of the constants is on a cycle, and that should give a certificate of "no result" for `a ≤ b`, `b + 1 ≤ a`. Until then this pair is undecided. |
| P2 | A guard that pushes up two unknowns (`k ≤ a + b`): try each unknown in turn from the point reached. A search, but the check stays. |
| P3 | "No result at all" for a term with choices: `alternatives` with a `guardsClash` for each side, for a request without a value. The theorem is `lines_iff`; what is missing is a value-free use of the root. |
| P4 | Key proofs for a guard inside a side of a choice (F11). A maximum is the natural program that needs them. |
