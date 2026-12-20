# Task brief: step A4 (before the command moves to the extended library: roots, absence, support two)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M2-R3-A3-U3-G8-P17-E11-I5-V18-CB2.md` (its section 2, on A3), `doc/reports/REPORT-A3.md`, and `doc/DESIGN.md` D43

## Goal and scope

Step A3 gave one certificate language (`libX`) with vectors, parity and the case split. `#logic_neg_table` still uses the older library with the value rule (`libAV`). Exchanging the checker today would lose two things. This step removes both obstacles, then exchanges it.

Parts, in stop order:

- **A4.1** A search directed by the enabled roots.
- **A4.2** A search for absence that takes no value.
- **A4.3** The value rules composed with it.
- **A4.4** The command on the extended library.
- **A4.5** The support-two lemma.
- **A4.6** The rule inventory, recorded.

You may edit `Cleap/Bridge/AbsCases.lean`, `AbsSearch.lean`, `AbsRules.lean`, `ValRule.lean` (the composition), `NegTable.lean` (`ofCheck` and the checker's absence fields), `NegTableGen.lean` (the library the command names) and their tests. `doc/TASK-R4.md` edits the request side and `ValRule`'s rules; whichever is selected second for merging is refreshed then.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0 at `055c352`, for `e := .pair .failed .failed`:

```lean
#eval ((ckX pairProposer).check ⟨[.pairFst], _⟩ .nil e v).isSome                  -- true
#eval ((ckX pairProposer).check ⟨[.pairSnd], _⟩ .nil e v).isSome                  -- false
#eval ((ckX pairProposer [.pairSnd .fail]).check ⟨[.pairSnd], _⟩ .nil e v).isSome -- true
#eval ((ckX pairProposer).absent ⟨[.pairFst], _⟩ .nil e).isSome                   -- false
#eval (ckX pairProposer).absentExact ⟨[.pairFst], _⟩ .nil e                       -- false
```

Without a hint, `ckX` takes one tree and filters its root. `TableChecker.ofCheck` sets `absent` to nothing and `absentExact` to false.

For the support-two claim, against the real `pairProposer` with `refutesN`'s criterion restated on rows (admitted multipliers, combined coefficients non-negative, combined constant positive): over two unknowns, coefficients and constants in −2..2, both relations, trial multipliers in −5..5, 31,302 pairs of rows have a refutation and the proposer has a refuting candidate for every one; over three unknowns, coefficients and constants in −1..1, trials in −4..4: 9,108, none missed. Finite evidence, not a proof.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| T1 | Root-directed | `ckX`'s search takes the table and looks for a certificate whose root is enabled. It never takes a first tree and filters. Subproofs come from the fixed library; a disabled root may appear below the top and is named when it does. |
| T2 | Value-free absence | A function from a table, an environment and a term to a no-result certificate, with its soundness (every total output excluded) and with exactness stated per request and enabled roots where it is proved. `ofCheck` no longer supplies an absence search that always fails for a library that has absence rules. |
| T3 | Specialisation | The value-facing check for a no-result certificate is derived from T2 (R3's conversion). The rules about one output are composed with it afterwards, as a second summand. |
| T4 | No hiding | As R3: a success about one value never answers a request about existence. |
| T5 | Exchange | Only after T1 to T3: `#logic_neg_table` names the extended library. Every reply of R1, R2, R3, M1 and M2 is unchanged in outcome; printed explanations change only where a new root is the first enabled one, and each such change is listed. |
| T6 | Admissibility changed | Accepting further subtrees under `letFree` changes what counts as evidence. The compatibility theorem for old certificates is kept, and the change is recorded as a change to tables. |
| T7 | Two joint rules | `AdmA.guardJoint` at the top level, and the bounds-only restriction under `letFree`, are described as two rules in the inventory. An outer conjunction is tested apart from its universally quantified counterpart. |
| T8 | Exactness | Local: a complete search for a restricted support doesn't license "no rule applies" where the table admits certificates of any support. A mixed procedure may prove that no enabled scheme applies at a given input; otherwise "no certificate found". |
| T9 | Supplied checkers | The compatibility adapter stays explicit. A user's checker for one summand doesn't decide the extended table. |
| T10 | Support two | A theorem: if some multiplier list with at most two non-zero entries satisfies `refutesN`, then `findRefutN pairProposer` succeeds. For any number of unknowns. Constructive: the maximal lower bound on the ratio is found by a finite fold comparing fractions by cross multiplication; no division, no choice. If it is false, the counterexample is the result. No new two-row proposer is written before this is settled. |
| T11 | Limits | The three-row system and the parity equation stay as tests of what support two doesn't cover. |
| T12 | Inventory | A table in the owner's module documentation: each root, its printed tree, its demand premises, its scope, and which change of evidence introduced it. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| B1 | T1: soundness, and that an empty result excludes every enabled root within the search's stated fragment | Required for A4.1 |
| B2 | T2 and T3 | Required for A4.2, A4.3 |
| B3 | T10, or its counterexample | Required for A4.5 |

## Tests

| Id | Test |
| --- | --- |
| U1 | The two failed fields, each root alone, no hints: certified both times. |
| U2 | Through the public command, both requests: `between (3, 1)`; a parity contradiction; a case split; the three-row contradiction with its certificate supplied. `any` gets an absence answer in each without a supplied witness or hint where the search covers it. |
| U3 | A table with a value rule and an absence rule where only the value rule applies: `any` isn't certified (T4). |
| U4 | T7's pair: an outer conjunction, and the same atoms under a private binding. |
| U5 | The three-row system without a certificate: "no certificate found"; exactness not claimed. |
| U6 | T5's comparison over every earlier reply. |

## Acceptance criteria

1. One checker behind the command; the older one kept only as a compatibility test.
2. No classical axiom; axiom pins unchanged or explained.
3. `doc/NEGATION.md` isn't edited; the report proposes its list of rules from T12.

## Out of scope

A proposer beyond pairs. A general linear solver. Disequality.

## What to report back

`doc/reports/REPORT-A4.md`, and the entry `doc/trace/A4.md`: T10's proof shape or counterexample; where exactness is and isn't proved; T5's list.
