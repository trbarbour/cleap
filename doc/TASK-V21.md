# Task brief: step V21 (what the refusal protects, stated on the body before inlining)

21 December 2026 (second round) · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V20-M4-G10-A5-P19-E13-I7-I8-I9.md` (section 1, V20), and `doc/DESIGN.md` Q25

**Near the root:** `Cleap/Meta/PairTarget.lean`, the validator's part (about 125 modules downstream). `doc/TASK-A6.md` edits the prediction part: land one, then refresh the other.

## Goal and scope

V20 proved an invariant for `List.filter` and the comparison now says that production's refusal "isn't needed" for it. That sentence isn't supported by the theorem. This step corrects it, states the obligation that would support it, and proves it for the same example.

Parts, in stop order:

- **V21.1** The comparison corrected, with the twin as a regression test.
- **V21.2** The obligation, on occurrences before inlining.
- **V21.3** The obligation proved for `List.filter`.
- **V21.4** A matcher on lists: its evidence generated.
- **V21.5** `forward.L` as a record.

You may edit the validator's part of `PairTarget.lean`, `Cleap/Bridge/V20*.lean`, `Regions.lean`, `V18Lams.lean`, and new `Cleap/Bridge/V21*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

**Run in Lean against `Cleap.Bridge.V20Filter` on `main` at `2be31e9`:** a body that makes **two independent recursive calls at one supply** (the appendix) satisfies every premise of `filterClass_inv`, each equation by `rfl`, and `G3Inv` holds of it for every fuel, predicate and list (`propext`, `Quot.sound`). So does its twin that binds the call once and reads the result twice. Refusal G3 exists to tell these two apart.

The reason: the class takes its contexts `C₁`, `C₂` as arbitrary functions of the result, and `F (rec s) (rec s)` is the context `fun r => F r r` applied to `rec s`. After inlining the two bodies are one term, so no theorem whose premises are those equations can separate them. A pure function's dependence can't count uses either: `p 0` and `xor (p 0) (p 0)` depend on `p` at the same arguments, while the program with two supplies, `xor (p 0) (p 1)`, differs from the second (checked).

Read, not run: `#logic_g3_class` itself isn't fooled today. The validator reads `u.G` before inlining and matches each occurrence once, so the twin's third occurrence has no use in the record; and the command tries only two contexts, each of which reads its result once. The gap is between the theorem and the sentence that cites it.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | The sentence | `#record_compare` reports the raw verdicts and, apart, "invariant proved (H3: …)". It doesn't say that the refusal isn't needed until H1 below is registered for that unit. Its pins change once, here. |
| W2 | What counts as evidence | The registered theorem's type is checked against this unit, its level and its digits, and production's refusal is checked to be G3, by its typed reason. A theorem registered under the expected name with another type, and a refusal for another reason, both leave the discrepancy standing. |
| W3 | The obligation | In the body before inlining, on each path, each supply is given to at most one independent call. A binding whose whole value is one call counts as one call, however often its result is read. A closure containing a call counts once for each time its consumer may run it on a path. Erasing the occurrences gives the generated equations. |
| W4 | Occurrences are data | A tree of occurrences read from `u.G.eq_def`, with each call's position, supply and binding. That reading is a metaprogram's; the theorem is about the data, with a check by the kernel that erasing it gives the body. Nothing rests on printing a record and reading it back: where a theorem needs that identity, an equality is checked. |
| W5 | Consumers | A matcher's "at most once on a path" comes from its equations (H2 of V20), and replaces the trusted list of consumers for it. |
| W6 | Contexts | Read from the body under its binders, with scope checked and the equation by the kernel. The number of uses of the result is recorded. The recogniser may accept a context that uses its result twice only when that result is one binding; discarding a result is permitted and recorded. |
| W7 | The small interface | The premises that `filterClass_inv` consumes are its stable interface. The validator is one producer of them. |
| W8 | The next matcher | On a lifted list: empty and `cons`, narrowing, failure, guard, cut, choice; the continuation receives the right head and tail as well as being the selected one. One new type in this step. `zipWith` waits until evidence composes for its nested selection. |
| W9 | `forward.L` | A returned parameter is recorded as a value whose arrows are the parameter's. The six "no record" cases of V20's census that go through it are the test. Capture of an earlier arrow's supply isn't begun. |
| W10 | Mode | Comparison only. Production's refusal stands, also for `List.filter`, whatever is proved here. Lifting it is a later decision, with the exact class. |

## Theorems

| # | Statement |
| --- | --- |
| H1 | For `List.filter`: W3's obligation, from the occurrence data and the matcher's equations. |
| H2 | H1 with V20's `G3Inv` gives the statement G3's documentation makes: independent calls have disjoint supplies. |
| H3 | The twin fails H1's obligation, and its sharing counterpart satisfies it, while both satisfy `G3Inv`. All four proved. |
| H4 | W8: selection and dependence for the list matcher. |

## Tests

| Id | Test |
| --- | --- |
| T1 | The twin as a lifted program: production refuses, the validator refuses, the comparison cites nothing. Its counterpart with the `let`. |
| T2 | W2: an unrelated theorem under the expected name; a unit refused for another reason. |
| T3 | One closure run once on each of two exclusive branches (accepted) and twice on one path at the same argument (refused). The review's discriminator. |
| T4 | A context that duplicates its result and one that discards it, each from a binding and from two calls. |
| T5 | The census before and after, with each change explained. |

## Acceptance criteria

1. No message says that a refusal isn't needed without H1 for that unit.
2. Axioms: `propext`, `Quot.sound`. No `sorry`; `partial def` in metaprogram code only.

## Out of scope

Switching production. Capture of earlier supplies. Unknown list elements.

## What to report back

`doc/reports/REPORT-V21.md`, and the entry `doc/trace/V21.md`: what the occurrence data needed that `readOccs` didn't have; which of G3's other refusals the same obligation would cover.

## Appendix: the twin

Compiled in this round against `Cleap.Bridge.V20Filter`. `mL`, `mG` are a matcher of the class written by hand, `lift` the fuel levels, `F` any binary function on lists; `gShared` is the same body with `let r := gShared F k n (site 0 s) p t; F r r` in the first continuation. Both satisfy `IsFilterG … (fun _ r => F r r) List.L.cons`, every field by `rfl`.

```lean
/-- TWO independent recursive calls given one supply: what G3 must refuse -/
def gTwice (F : LL α → LL α → LL α) (k : Supply → Pred α → LL α → LL α) (n : Nat) (s : Supply) (p : Pred α) : LL α → LL α
  | .nil => .nil
  | .cons h t => mL n (fun _ => F (gTwice F k n (Cleap.Supply.site 0 s) p t) (gTwice F k n (Cleap.Supply.site 0 s) p t))
      (fun _ => _root_.List.L.cons h (gTwice F k n (Cleap.Supply.site 1 s) p t)) (p (Cleap.Supply.site 2 s) h)
  | .choice i ars alts => NonDet.choice i ars fun j => gTwice F k n s p (alts j)
  | .fail => NonDet.fail
  | .hole i => _root_.List.L.narrow i (k s p)
  | .guard g c x => NonDet.guard g c (gTwice F k n s p x)
  | .cut => NonDet.cut

theorem twice_inv (F : LL α → LL α → LL α) : ∀ n p x, G3Inv (lift (gTwice F)) 2 0 1 n p x :=
  filterClass_inv (isL _) (twice_class F) mML mMG (by decide) (by decide)
```
