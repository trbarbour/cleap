# Task brief: step M10 (guards that stay undecided, two cures)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-M9.md` (sections 5 and 7), `doc/REVIEW-LEAN-THROUGH-373.md` (section 4) and `doc/DESIGN.md` D41, D43

**Near the root:** none. `Cleap/Bridge/M7Any.lean`, `M8*.lean`, `M9*.lean`, and new `Cleap/Bridge/M10*.lean`.

## Goal and scope

Two kinds of request that step M9 left undecided have an answer that is near. A guard with an unknown pushed up and a bound known is a difference in disguise. And where a guard has too many ways to be shared out, a witness is often among a few that are spread over the list.

Parts, in stop order:

- **M10.1** Edges weakened by the bounds already reached, in the cycle of a leaf.
- **M10.2** A bounded trial of a guard that has too many ways, for a witness only.
- **M10.3** A measurement, with no code: after M10.1, how many of the refusals “three unknowns” are left, in generated systems and in the programs of the tree. The review wants this before the certificate is extended.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run on 4.36.0 with `Cleap.Bridge.M9Cases` as it is on `main`. The prototype is in the appendix.

| Guards | Now | With both cures |
| --- | --- | --- |
| `1 ≤ a + b`, `c + a ≤ d`, `d + b ≤ c` | undecided | no result: one split, a cycle in each of two cases |
| `c + a + 1 ≤ d`, `d ≤ c` | undecided, still climbing | no result: a cycle at the root |
| `64 ≤ a + b` | undecided, 65 ways | (0, 64) |
| `100 ≤ a + b`, and with `a ≤ 10` | undecided | (0, 100) |
| `100 ≤ a + b`, `b ≤ 10` | undecided | (100, 0) |
| `100 ≤ a + b`, `a ≤ 60`, `b ≤ 60` | undecided | (40, 60), by a way from the middle; a trial of the two ends alone doesn't find it |
| `1000 ≤ a + b`, `a ≤ 505`, `b ≤ 505` | undecided | undecided: the eleven witnesses fall between two ways that are tried |
| `100 ≤ a + b`, `a ≤ 10`, `b ≤ 10` | undecided | undecided, though it has no result |

`dot_weak` is proved, and at present uses `Classical.choice` through a tactic. **Not run:** the checker with the weakened edges, and the public commands.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| D1 | Which guards give a weakened edge | Those with at most one negative coefficient, which is `-1`. Every other coefficient is nonnegative |
| D2 | Who computes the weight | The checker, from the guard and the leaf's bounds. A certificate names the guard and the end of the edge and never carries a weight of its own |
| D3 | What a cycle with such an edge refutes | The leaf, whose bounds it used. At the root the bounds are zero. This is the rule of step M9 for bound edges, and the edge is marked in the same way |
| D4 | The trial's cases | At most 64: a third from each end, and the rest spread evenly between, without repeats. The number of ways is compared with the limit before a list is made, as now |
| D5 | What the trial may conclude | A witness, which is checked as any other. If none is found the case counts as left open with its first reason: **a trial never contributes to a “no”**. Its type has no way to say so |
| D6 | Budget | The trial has a budget of its own, so that it can't use up the points of a refutation. Its ways and the pending siblings take turns, so that neither waits for the whole of the other |
| D7 | Bounds | An edge uses bounds that were established in its own branch before it. A bound that rests on the edge, or on a sibling, isn't available to it. The original guard stays for the check of a witness, since the weakened one follows from it and not the other way round |
| D8 | Axioms | At most `propext` and `Quot.sound`; the prototype's proof is redone without choice |

## Tests

| Id | Test |
| --- | --- |
| T1 | The eight rows above, at the level of the vectors, and the first six through the public commands |
| T2 | A cycle with a weakened edge from a guard with two negative coefficients, with a coefficient `-2`, with the bounds of a sibling, with a bound that rests on the edge itself, and with an edge into an unknown that has coefficient zero: each refused by the checker |
| T3 | The last two rows say “undecided” with the number of ways as the reason. A witness just outside the ways that are tried is not found, and nothing is refuted |
| T4 | A system that M9 refutes is still refuted, with the trial switched on and a small budget |
| T5 | The conditions of `settled_exact` at each caller, negation above all: a request with an open case never becomes a “no”, whichever budget runs out |
| T6 | `3a + b ≤ c` with `a ≥ 2` known: the edge has the weight that all terms give and not only one |

## Acceptance criteria

1. No witness and no “no” of step M9 changes.
2. Every “no” rests on a certificate that the checker accepted, and mentions no trial.

## Out of scope

A certificate for three unknowns pushed up at once; a complete search of a guard that is too wide; sums as a theory.

## What to report back

`doc/reports/REPORT-M10.md`, `doc/trace/M10.md`: which programs of the tests change their reply, and what remains undecided and why.

## Appendix: the prototype, as run

`ends2` is the later version, with ways from the middle.

```lean
import Cleap.Bridge.M9Cases
namespace Cleap.Bridge.LeastPoint
open Cleap.Bridge.Diff
/-- raising: every coefficient but `q`'s is ≥ 0, `q`'s is -1 (or there is none), `p`'s is positive -/
theorem dot_weak : ∀ {cs : List Int} {x y : List Nat} {q : Option Nat} {p : Option Nat}, LE x y → cs.length = x.length →
    (∀ i, i < cs.length → some i ≠ q → 0 ≤ cs.getD i 0) → (∀ i, q = some i → cs.getD i 0 = -1) →
    (∀ i, p = some i → 1 ≤ cs.getD i 0) →
    dot cs x + ((p.elim 0 fun i => (at0 y i : Int) - at0 x i)) - (q.elim 0 fun i => (at0 y i : Int) - at0 x i) ≤ dot cs y
  | [], _, _, none, none, .nil, _, _, _, _ => by simp [dot]
  | [], _, _, none, some i, .nil, _, _, _, hp => by have := hp i rfl; simp at this
  | [], _, _, some i, _, .nil, _, _, hq, _ => by have := hq i rfl; simp at this
  | c :: cs, _, _, q, p, .cons (x := x) (y := y) (xs := xs) (ys := ys) hxy hl, hn, h0, hq, hp => by
    let dn : Option Nat → Option Nat := fun o => match o with | some (i+1) => some i | _ => none
    have ih := dot_weak (cs := cs) (q := dn q) (p := dn p) hl (Nat.succ.inj hn)
      (fun i hi he => h0 (i+1) (Nat.succ_lt_succ hi) (fun e => he (by rw [← e])))
      (fun i hi => by rcases q with _ | _ | j <;> simp [dn] at hi; subst hi; exact hq (j+1) rfl)
      (fun i hi => by rcases p with _ | _ | j <;> simp [dn] at hi; subst hi; exact hp (j+1) rfl)
    have hc0 : some 0 ≠ q → 0 ≤ c := fun h => h0 0 (Nat.succ_pos _) h
    have hcq : q = some 0 → c = -1 := fun h => hq 0 h
    have hcp : p = some 0 → 1 ≤ c := fun h => hp 0 h
    show c * (x:Int) + dot cs xs + _ - _ ≤ c * y + dot cs ys
    have a0 : ∀ (u v : Nat) (us vs : List Nat), (at0 (v::vs) 0 : Int) - at0 (u::us) 0 = v - u := fun _ _ _ _ => rfl
    have aS : ∀ (i u v : Nat) (us vs : List Nat), (at0 (v::vs) (i+1) : Int) - at0 (u::us) (i+1) = at0 vs i - at0 us i := fun _ _ _ _ _ => rfl
    have m0 : 0 ≤ c → c * (x:Int) ≤ c * y := fun h => Int.mul_le_mul_of_nonneg_left (by omega) h
    have m1 : 1 ≤ c → c * (x:Int) + (y - x) ≤ c * y := fun h => by
      have := Int.mul_le_mul_of_nonneg_left (show (x:Int) ≤ y by omega) (show 0 ≤ c - 1 by omega)
      rw [Int.sub_mul, Int.sub_mul] at this; omega
    rcases q with _ | _ | j <;> rcases p with _ | _ | i <;> simp only [dn, Option.elim, a0, aS] at ih ⊢
    · have := m0 (hc0 nofun); omega
    · have := m1 (hcp rfl); omega
    · have := m0 (hc0 nofun); omega
    · have := hcq rfl; subst this; omega
    · have := hcq rfl; have := hcp rfl; omega
    · have := hcq rfl; subst this; omega
    · have := m0 (hc0 (by simp)); omega
    · have := m1 (hcp rfl); omega
    · have := m0 (hc0 (by simp)); omega
#print axioms dot_weak
/-- the edges that a constraint gives once lower bounds `x` are known -/
def weak (x : List Nat) (c : Con) : List Edge :=
  let neg := (List.range c.cs.length).filter fun i => c.cs.getD i 0 < 0
  let q? : Option (Option Nat) := match neg with | [] => some none | [i] => if c.cs.getD i 0 = -1 then some (some i) else none | _ => none
  match q? with
  | none => []
  | some q =>
    let w0 := dot c.cs x + c.k + (q.elim 0 fun i => (at0 x i : Int))
    let dst := q.elim 0 (· + 1)
    ⟨.ofCon c.guard, dst, 0, w0⟩ :: (((List.range c.cs.length).filter fun i => 0 < c.cs.getD i 0).map fun i => ⟨.ofCon c.guard, dst, i+1, w0 - at0 x i⟩)
def E' (gs : List Con) (x : List Nat) := edgesAt gs x ++ gs.flatMap (weak x)
def ends2 (l : List (List Nat)) : List (List Nat) := -- at most 64: 21 from each end, 22 spread between them
  let mid := (l.drop 21).take (l.length - 42)
  l.take 21 ++ (l.drop 21).reverse.take (min 21 (l.length - 21)) ++
    if mid.length ≤ 22 then mid else (List.range 22).filterMap fun i => mid[i * (mid.length - 1) / 21]?
def look' (gs : List Con) (x : List Nat) : Look ⊕ (List (List Nat) × Open) :=
  match solve (inClass gs) fuel x with
  | .climbing => match cycleOf? (E' gs x) x.length with
    | some p => .inl (.step (.cycle p.1 p.2) [])
    | none => .inl (.stuck (.climbing x))
  | .least y => match fails? y gs 0 with
    | some (_, c) => match look gs x, pairs? c.cs with
      | .stuck w, some p => .inr (ends2 ((List.range (up (dot c.cs y + c.k) p.1.2 + 1)).map fun (t:Nat) => raiseAt p.2.1 (up (dot c.cs y + c.k - p.1.2 * t) p.2.2) (raiseAt p.1.1 t y)), w)
      | l, _ => .inl l
    | _ => .inl (look gs x)
  | _ => .inl (look gs x)
def search' (gs : List Con) : Nat → List (List Nat) → Shared
  | _, [] => .refuted []
  | 0, _ :: xs => .undecided .spent (xs.length + 1)
  | k + 1, x :: xs => match look' gs x with
    | .inl (.found y) => .found y
    | .inl (.step s ys) => (search' gs k (ys ++ xs)).step s
    | .inl (.stuck w) => (search' gs k xs).stuck w
    | .inr (ys, w) => (search' gs k (ys ++ xs)).stuck w
end Cleap.Bridge.LeastPoint
```
