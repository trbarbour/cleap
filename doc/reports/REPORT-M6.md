# Report: step M6 (the acceptance test: a request for a value answered either way)

22 December 2026 · brief: `doc/TASK-M6.md` (PR 307) · design: `doc/DESIGN.md` D41, D43 (not edited) · new modules: `Cleap/Bridge/M6Member.lean`, `Cleap/Bridge/M6Lines.lean` · client: `Cleap/Bridge/M6Client.lean` · tests: `Cleap/Bridge/M6Tests.lean` · trace: `doc/trace/M6.md`

**Status: M6.1 to M6.4 complete; M6.5 stops at the theorem on lines, as the brief allows. H1 to H4 hold; T1 to T7 pass (T7 on the lines of a maximum, not on a query).**
- **Near the root:** nothing changed in `Keys`, `Connect`, `Lift` or `Capability`.
- **Axioms:** `propext` and `Quot.sound` only, pinned in `M6Tests`.
- **The two questions of the brief** are answered in section 3.

## 1. What the replies say now

`sum2` (`lo ≤ a`, `lo ≤ b`, result `a + b`) at `lo = 2`, for 5; and `capped`, the same with `a + b ≤ h`, at `h = 4`, for 5:

```
has a result: 5, with a = 2 and b = 3 (checked: every guard holds there, and the result is the requested value)

certified: this value is excluded, by the rule fibreCover (…)
reason: each of the 6 preimages fails a guard (v is the value):
  a from 0 to 5 and b from 5 to 0: guard 3, a + b ≤ h, fails (a from 0 to v)
```

| Query | Results among 0 to 7, with `(a, b)` | Excluded |
| --- | --- | --- |
| `sum2`, `lo = 2` | 4 (2, 2), 5 (2, 3), 6 (2, 4), 7 (2, 5) | 0 to 3 |
| `upTo`: `lo ≤ a ≤ b`, `lo = 2` | the same | 0 to 3 |
| `downTo`: `b ≤ a ≤ hi`, `hi = 10` | all: 0 (0, 0), 1 (1, 0), 2 (1, 1), 3 (2, 1), … | none |
| `coins`: `2a + 3b = k`, `k = 12` | 4 (0, 4), 5 (3, 2), 6 (6, 0) | the rest |
| `parity`: `2a = 2b + 1`, `a ≤ hi` | none | all |

At 3, `parity` is excluded by two pieces of its one equation: `a` from 0 to 1 is below the half, `a` from 2 to 3 is above it (X4).

## 2. Findings

**F1. One checker for any number of unknowns.** `reachOk` binds the proposed numbers, evaluates every leading guard and evaluates the result. Its soundness needs neither the fibre nor the coefficients, so it serves queries with one private unknown and with none. The replies of M1 and M4 gained their members from the same function (section 4). The brief's `member?` checked guards along the fibre; checking them at the numbers themselves is shorter and rests on less.

**F2. The member is a field beside the rules' conclusion, not a fourth conclusion.** "No rule applies" and "5 is 2 + 3" are both true, and the first is what the table's exactness proves. `Explained.member_unanswered` shows that a member never stands beside a certified or an excluded conclusion. The status reads the member first, so no rule is searched when there is one.

**F3. Every coefficient needed no new idea, only the right statement of a bound.** `Along.lower_spec` and `Along.upper_spec` say what a bound means (`L ≤ t` exactly when the guard's term is on the side that holds), and every later proof uses only that. The division is in the proof of these two and nowhere else. The covers, their completeness and the limit of two pieces carried over unchanged. A guard fails on an interval if it fails, on the same side, at both ends, whatever its coefficient.

**F4. A bound with a coefficient other than -1, 0, 1 is a number in the certificate.** So such a certificate belongs to one input and value. The symbolic certificates of M5 (T3 at 10⁶) are unchanged.

**F5. The display's depth (X6).** `#logic_neg_show` evaluates with a recursion depth of at least 4096, for itself only (`showDepth`). `sum2U` now has `freeN` and `fibreCover` in one table, and its member, its exclusion and its absence all print at the default depth. In practice a member no longer reaches `freeN` at all (F2).

**F6. The provenance of a generated witness (X5).** `WitnessLaw` returns the law with the witness (`SelectionLaw`), and the text follows it. For `sum2`: "a witness generated from the lower endpoints of the private intervals". The text for one unknown is unchanged.

## 3. The brief's two questions

**Which hypothesis of X3 fails most often in the tree's tests?** The requested value. Three pinned replies are left undecided. In two, the value asked is a pair, not a number (`R1Client`, `R1Tests`). In one, the result is not read: `a + a`, one unknown read twice (`M6Tests`, on `M5Tests.dbl`). No guard of a query with a total numeric input was unread. Three replies are few, so this is a count and not a trend.

A total numeric input makes every operand a number, so the third hypothesis (every guard read) can't fail in a reply. It fails only on an environment with an undefined number (`M6Tests.x3`).

**What does X7 need from the source?** No form of maximum that the graph reads exists.
- **The nearest is a choice between guarded alternatives:** `(atom!(b ≤ a) &> a) <|> (atom!(a ≤ b) &> b)`. The query compiles and `#logic_graph` accepts it, but no `graph_iff` is generated ("a result that is not built from the inputs (`choice`)"), and a value request says that the result is not read.
- **So the reader needs step G12's lines**: one line for each alternative, with that alternative's own guards. `linesOk` takes one list of guards for all lines. With a list for each line, `linesOk_excl` and `lines_decided` keep their proofs, since each line is decided alone.
- **What is ready:** `maxLines_ok` (the two lines of `max a b = v`, sharing `(v, v)`), `linesOk` (one cover for each line; a certificate with a line left out is refused), `decideLines`, and H4 (`lines_excluded_iff`).

## 4. T6: what changed in earlier tests

- **Unanswered values that are results** now show their unknowns: `M1Tests.t4` (4 at `y = 4`), `M4Tests.t1_status` (4 and 6, at `y = 2` and `y = 4`) and `t6`, `M5Tests.t1_status`, `t4_zero`, `t4_status`, `x6`.
- **`R4Tests`**: `mutLo` at `(1, 3)` answers 1 with "y = 1" (it was unanswered). `a1_status` names the source of members on both sides.
- **`A5Tests.t6`** compares the rules' statuses (`ruleStatusAt`), as before.
- **No excluded or certified status changed.**
- **An unanswered value request** has a new line saying which hypothesis fails.
- **`M5Tests.sum2A` is gone**: its table is part of `sum2U`'s.
- **`.generated`** carries the law. The tests of one unknown are unchanged, because that law is the default.

## 5. Choices made, and disagreements

- **X1's order.** The member is looked for before every rule; the cover stays where the table lists it. The statuses of excluded values therefore don't change (T6). The two orders can't give different answers, since a member and an exclusion can't both exist.
- **X1's four cases as one type** are `ValueAnswer.Answer`, for two private numbers. A reply keeps its own type and is not replaced by it: the exclusions of a reply come from the table's rules.
- **One unknown (beyond the brief).** `member?_complete_one` and `member?_complete_none` are completeness for one and for no private unknown, where the value reader gives one preimage.
- **A result that doesn't read its one unknown** gets a member from its guards' lower endpoint. That is sound by the check; completeness is not proved there.
- **T7 is on the lines**, with the guards of `sum2U`, since no query returns a maximum.

## 6. Proposals

| # | Proposal |
| --- | --- |
| P1 | When G12 has lines for a choice, give `linesOk` one list of guards for each line and connect it to that reader. The maximum then follows from F6 of M4 without a new theorem. |
| P2 | A witness for "any" under a guard that relates the two unknowns. The member's decision has a value; "any" does not, so it needs the least value of the line's family. Out of scope here. |
| P3 | A sum with a repeated unknown (`a + a`), or with coefficients in the result, is the one numeric result that the tests ask about and the reader refuses. The fibre is still a line, with a condition on divisibility. |
