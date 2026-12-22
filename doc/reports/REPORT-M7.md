# Report: step M7 (a repeated unknown; any witness under coupled guards; a maximum)

22 December 2026 · brief: `doc/TASK-M7.md` (PR 317) · design: `doc/DESIGN.md` D41, D43 (not edited) · new modules: `Cleap/Bridge/M7One.lean`, `M7Least.lean`, `M7Fixed.lean`, `M7Any.lean` · client: `M7Client.lean` · tests: `M7Tests.lean` · trace: `doc/trace/M7.md`

**Status: M7.1 and M7.2 complete. H1 and H2 hold; T1 to T4 pass, through the public commands.** M7.3 and M7.4 follow as a second change (M7.4 waits for part G13.3).
- **Near the root:** nothing changed in `Keys`, `Connect`, `Lift` or `Capability`.
- **Axioms:** `propext` and `Quot.sound` only, pinned in `M7Tests`.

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

## 2. Findings

**F1. The reply that M6 pinned as undecided needed more than X1.** `M5Tests.dbl` returns `a + a`, and has a second private unknown `b` that only the guards read. `onePoint` gives `a`; whether some `b` fits is then a question about the guards alone, which is the question of M7.2. So the two parts meet: the value fixes one number, the search of X3 finds the rest. This gives a fourth rule, `valueClash` (X4's certificate at a fixed number). With two private numbers it always decides, if the search ends (`fixed_decides`, `fix_two`): with one of them fixed, a guard can push up only the other.

**F2. X1 needed no new rule.** The one-unknown reader sits behind the old one (`imgU?`), so `valueGuard`, `outsideImage` and the member's proposal serve `c·a + k` as they stand. Two new reasons: a multiple of the coefficient, or that and a constant more.

**F3. Refuting is sound with guards left out; proposing is not.** A guard outside X4's class is left out of the search. If the others clash, there is no result, whatever the omitted guard says. If they don't, the numbers found are only a proposal, and the check at those numbers includes the omitted guard. So `k ≤ a + b` is answered at `k = 0`, and undecided by name at `k = 5` (X5).

**F4. The certificate is short and nothing in it is believed.** It is the guard and the numbers reached. The checker runs the search again and compares, so a certificate that names a guard that can be met, or another point, is refused (T4).

**F5. An endless climb costs nothing noticeable.** 200 steps, each over a few guards. No bound from the constants was proved (X6), and the text claims nothing from running out.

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

The list of the library's rules grew by two in every message that prints it. `ValRule.pre?_sound` now uses `Quot.sound` beside `propext`.

## 5. Choices made, and disagreements

- **Files.** The brief names `M5*`, `M6*`, `WitnessLaw`, `NegTable*` and `M7*`. The two rules had to go into `ValRule.lean`, where the value library lives; `A4Tests`, `A5Tests`, `M1Tests`, `M2Tests`, `M4Tests`, `R1Client`, `R1Tests` and `R4Tests` changed by their pins and by the cases for new certificates.
- **X3 says to check with `reachOk`.** That function checks a given value. For "any" the value isn't given, so `valueAt?` evaluates it at the numbers, and its soundness gives the same `Reaches`.
- **The old selection law comes first.** Where it applies (one unknown, or two that no guard relates) its witness and its completeness are unchanged; the least numbers serve the other bodies.
- **"Any" is complete only as `least_decides` says** (every guard in the class, a sum as the result, the search ended). So no `witness?_complete` is emitted for these bodies, and the message says so.
- **No bound for the fuel** (X6): the fixed number.

## 6. Proposals

| # | Proposal |
| --- | --- |
| P1 | A bound for the fuel where one exists. For guards with coefficients -1, 0 and 1 (differences), a search that passes the sum of the constants is on a cycle, and that should give a certificate of "no result" for `a ≤ b`, `b + 1 ≤ a`. Until then this pair is undecided. |
| P2 | A guard that pushes up two unknowns (`k ≤ a + b`): try each unknown in turn from the point reached. A search, but the check stays. |
