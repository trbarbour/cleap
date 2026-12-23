# Task brief: step M9 (the splitter corrected, and a refutation by splitting)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I13-I14-I15-V24-P23-A9-G14-M8.md` (section 6), `doc/reports/REPORT-M8.md` section 6, and `doc/DESIGN.md` D41, D43

**Near the root:** none. `Cleap/Bridge/M7Any.lean`, `M8*.lean`, `NegTable*.lean`, `ValRule.lean`, and new `Cleap/Bridge/M9*.lean`. **After stage A of step I17.** It may be written before, in new files.

## Goal and scope

Where a guard pushes up two unknowns, step M8 looks for a witness by sharing out what the guard lacks. The review found that the bound on the shares isn’t the one promised, that the reply gives a wrong number, and that one branch too wide throws away the others. After that, the same shares can say “no”, with a certificate.

Parts, in stop order:

- **M9.1** The corrections. Worth landing alone, and first.
- **M9.2** A refutation by a checked tree of shares.
- **M9.3** The value’s own equation in the cycle of a line.
- **M9.4** Better words when a rule that is left out would answer.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run on 4.25.0 with `Cleap.Bridge.LeastPoint` as it is at `7af40ee`. Constraints are lists of coefficients with a constant, `Σ c · x + k ≤ 0`.

| Guards | The search’s answer | Remark |
| --- | --- | --- |
| `64 ≤ a + b` | found (0, 64) | 65 ways were listed; the promise is 64 |
| `130 ≤ 2a + 3b` | “lacks 65” | the guard lacks 130; 65 is the largest share of the first unknown |
| `131 ≤ 3a + 2b` | found (0, 66) | the order of the coefficients decides how many ways there are |
| `1 ≤ a + b` and `100 ≤ c + 100a`, unknowns in the order c, a, b | “lacks 100” at (0, 0, 1) | the sibling (0, 1, 0) was pending and satisfies both |
| `5 ≤ a + b`, `a ≤ 1`, `b ≤ 1` | tried everything, nothing left | correct, and says nothing |

**The checked tree is proved** (appendix; `propext`, `Quot.sound`): a tree whose leaves are clashes of the climb and whose nodes share out one guard. If the check accepts it at a point, no solution is above that point. It accepts the last row’s tree with its six children, and refuses it with five, and `2 ≤ a + b` with the middle child dropped. **Not run:** cycles at the leaves; making the tree by the search; the public commands.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| D1 | Three numbers | What the guard lacks, the largest share of the first unknown, and the number of ways, which is one more. They are separate fields with separate names. The limit is on the number of ways, compared before the list is made. |
| D2 | Which unknown is shared out first | The one that gives fewer ways, so the larger coefficient. The cover holds for either order, so this is a choice of the search and the certificate records it. |
| D3 | A branch too wide | Its reason is kept, and the search goes on with the others within the number of points. A witness found is a witness. If none is found, the reply is undecided, with the first reason kept and how many branches were left. |
| D4 | The certificate | A finite tree. A node names a guard by its position. The checker computes the shares itself and asks for one child for each, in order. A leaf is a clash, found by the climb from the leaf’s own bounds, or a cycle whose edges include those bounds. |
| D5 | Trust | The tree is a proposal. Nothing about the search is needed for “no”. A leaf refutes its own bounds and nothing more; only the whole tree refutes the root, and the root is zero. |
| D6 | Budget | Running out while searching gives no tree. No budget is ever a “no”. A theorem that the search ends isn’t claimed. |
| D7 | Bounds inherited by a cycle | An edge from zero with the bound as its weight, for each unknown, added by the checker and marked as a bound and not as a guard, so that a message can tell them apart. |
| D8 | The value’s equation (M9.3) | Two inequalities for that line only, tagged as the value’s. A refutation that uses a tagged edge excludes the value and never all results; the type of the certificate says which it is. An equation that isn’t a difference is left to the rules that exist. |
| D9 | Words (M9.4) | `parity` or `freeN` is named only after it was run on this request at this input and answered. The verdict stays that of the table that was chosen. It has a budget of its own. |
| D10 | The least point | State the corollary that `M8Diff`’s overview promises (`point_least`: the vector returned is below every solution), or make the overview name the lemmas that exist. The corollary is better if it is short. |

## Tests

| Id | Test |
| --- | --- |
| T1 | The five rows above, at the level of the vectors, so that no other rule hides the result: 63, 64 and 130 with both orders of the coefficients, and the pending sibling. |
| T2 | A tree with a child missing, one too many, two exchanged, a guard’s position out of range, a leaf that doesn’t clash, and a cycle with an edge that isn’t there or with a forged bound: each refused. |
| T3 | `5 ≤ a + b`, `a, b ≤ 1`: “no result” through the public command, with the tree in the reply’s evidence. |
| T4 | The same with `b ≤ 4`: a witness and no tree. |
| T5 | A search that runs out of points on a system without solutions: undecided. |
| T6 | A program that returns `a` under `a ≤ 1`: 2 is excluded, 0 is admitted, and there is a result. The same in one side of a choice, where the other side gives 2: not excluded. |
| T7 | The three replies of `REPORT-M8` that said less than the library knew. |

## Acceptance criteria

1. M9.1 changes no witness and no “no” that was given before, but for searches that were cut short.
2. A “no” rests on a certificate that the checker accepted, and its scope (a value, or all results) is in its type.

## Out of scope

Guards that push up three unknowns; sums with coefficients over several unknowns as a theory; a proof that the search ends.

## What to report back

`doc/reports/REPORT-M9.md`, `doc/trace/M9.md`: sizes of the trees on the test programs, what remains undecided and why.

## Appendix: the tree, as run

```lean
import Cleap.Bridge.M8Split
import Cleap.Bridge.M8Diff
namespace Cleap.Bridge.LeastPoint
mutual
inductive Tree where
  | climb
  | split (at_ : Nat) (kids : Kids)
inductive Kids where
  | nil
  | cons (t : Tree) (ts : Kids)
end
mutual
def Tree.ok (gs : List Con) : Tree → List Nat → Bool
  | .climb, x => match solve (inClass gs) fuel x with | .clash _ _ => true | _ => false
  | .split i ks, x => match gs[i]? with
    | none => false
    | some c => c.cs.length == x.length && match pairs? c.cs with
      | none => false
      | some p => ks.ok gs (share (dot c.cs x + c.k) x p)
def Kids.ok (gs : List Con) : Kids → List (List Nat) → Bool
  | .nil, [] => true
  | .cons t ts, x :: xs => t.ok gs x && ts.ok gs xs
  | _, _ => false
end
mutual
theorem Tree.sound {gs : List Con} {y : List Nat} (hy : Sol gs y) : ∀ (t : Tree) (x : List Nat),
    t.ok gs x = true → ¬ LE x y
  | .climb, x, h, hl => by
    unfold Tree.ok at h
    split at h
    · rename_i g p hs
      exact (solve_spec (fun c hc => (List.mem_filter.mp hc).2) (fun c hc => hy c (List.mem_filter.mp hc).1) hl).1 g p hs
    · cases h
  | .split i ks, x, h, hl => by
    unfold Tree.ok at h
    split at h
    · cases h
    · rename_i c hc
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      split at h2
      · cases h2
      · rename_i p hp
        obtain ⟨z, hz, hzy⟩ := share_cover hp hl (eq_of_beq h1) (hy c (List.mem_of_getElem? hc))
        exact ks.sound hy _ h2 z hz hzy
theorem Kids.sound {gs : List Con} {y : List Nat} (hy : Sol gs y) : ∀ (ks : Kids) (xs : List (List Nat)),
    ks.ok gs xs = true → ∀ x ∈ xs, ¬ LE x y
  | .nil, [], _, _, hx, _ => nomatch hx
  | .nil, _ :: _, h, _, _, _ => by cases h
  | .cons _ _, [], h, _, _, _ => by cases h
  | .cons t ts, x :: xs, h, z, hz, hl => by
    unfold Kids.ok at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hz with e | e
    · exact t.sound hy x h1 (e ▸ hl)
    · exact ts.sound hy xs h2 z e hl
end
#print axioms Tree.sound
def g5 : List Con := [⟨1,[-1,-1],5⟩,⟨2,[1,0],-1⟩,⟨3,[0,1],-1⟩]
def g2 : List Con := [⟨1,[-1,-1],2⟩,⟨2,[1,0],-1⟩,⟨3,[0,1],-1⟩]
def ks : Nat → Kids | 0 => .nil | n+1 => .cons .climb (ks n)
#guard (Tree.split 0 (ks 6)).ok g5 [0,0]
#guard !(Tree.split 0 (ks 5)).ok g5 [0,0]
#guard !(Tree.split 0 (ks 3)).ok g2 [0,0]
#guard !(Tree.split 0 (ks 2)).ok g2 [0,0]
end Cleap.Bridge.LeastPoint
```
