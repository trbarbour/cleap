# Task brief: step M8 (no result at all, through choices; systems of differences decided; two unknowns pushed up)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I12-V23-P22-G13-M7-A8.md` (section 2, M7 P1 to P3), and `doc/DESIGN.md` D41, D43

**Near the root:** none. New `Cleap/Bridge/M8*.lean`, and the `M7*`, `ValRule.lean` and `NegTable*.lean` modules. **Not `AbsCases.lean`:** step I14.2 splits it. If both must touch it, I14 goes first.

## Goal and scope

Step M7 answers "is there any result?" for a term without choices, and "is it this one?" for a term with them. Three requests are left undecided that have a small, checkable answer: whether a term **with** choices has any result; two guards that chase each other for ever, such as `a ≤ b` and `b + 1 ≤ a`; and a guard that two unknowns can meet together.

Parts, in stop order. Each is worth landing alone:

- **M8.1** "No result", for a term with choices.
- **M8.2** Systems of differences: a solution, or a cycle that refutes.
- **M8.3** A guard that pushes up two unknowns, as a search for a witness.
- **M8.4** When rounds suffice: the theorem that M8.2 always ends with one or the other.

You may edit the modules above. M8.1 may land by itself.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run in Lean 4.25.0; the code is in the appendix; `propext` and `Quot.sound` only.

- **`allClash_excl`**, against `Cleap.Bridge.Alts` as it is: if every line of a term has clashing guards, then no total value is derived. It takes the line from the derivation (`lines_iff`), and never lists the values. No line's result is read.
- **`cycle_refutes`:** a closed walk along the edges of a system `x ≥ y + w`, with positive weight, leaves no valuation. The walk is a list of indices of the system's own edges, so a certificate is small and is checked without repeating a search.
- **`stable_sat`, `round_le`:** a point that one round doesn't change satisfies every edge, and each round stays below every solution. So the point is the least solution above the start.
- **The review's warning is right.** A chain of zero weights listed in the wrong order needs four rounds for five vertices. And with a cycle that has a tail, the vertices of the tail go on rising: "still rising" doesn't mean "on the cycle".
- **`split2`:** where `k ≤ a + b` fails at the lower bounds `l` and `m`, with `D = k − l − m`, every solution is above `(l + i, m + (D − i))` for some `i ≤ D`. An exact finite cover. Raising one unknown by all of `D` misses (1, 1) for `2 ≤ a + b`, `a ≤ 1`, `b ≤ 1`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| D1 | "No result" with choices | The request without a value takes the root `alternatives`, with a `guardsClash` for each line, in the order of `Alts.lines`, which the checker computes again. A line left out, or one more, is a certificate of the wrong length for the term. |
| D2 | One line that isn't refuted | No negative answer. A checked witness on any line settles that there is a result. The two questions "not this value" and "no value" are never answered by each other's certificate. |
| D3 | Which systems are differences | After the public inputs are put in: atoms `x ≥ y + w`, `x ≥ w`, `x ≤ w`, with one vertex for the constant zero, and an edge of weight zero to each unknown, since it is a natural number. **Coefficients of one aren't enough:** `a + b ≤ c` has three unknowns and isn't a difference. A false atom without unknowns is an edge from zero to zero with positive weight. |
| D4 | The certificate | A start and a list of edge indices. The checker builds the edges itself, from the guards. A round that would raise zero is a cycle through zero. |
| D5 | Finding the cycle | However it is easiest, for instance by following the edges that last raised a vertex. The checker doesn't trust it. A vertex that still rises may be behind the cycle, so go back `N` steps first. |
| D6 | The bound | Synchronous rounds, at most as many as there are vertices, for the finder only. Running out answers "undecided", never "no". That it can't run out is M8.4. |
| D7 | Outside the class | M7's rule for guards with at most one negative coefficient stays, with its own certificate. |
| D8 | Two pushed up | The cover of `split2`, tried lazily, for a witness: each branch is M7's search from a raised point, and the answer is checked on all guards. **No refutation from it in this step,** since a tree would have to be closed and finite. |
| D9 | Large `D` | Bounded, and "undecided" beyond, with the number in the message. |

## Theorems

| Id | Statement |
| --- | --- |
| H1 | D1: the certificate accepted implies that no total value is derived at the input. |
| H2 | D3 and D4: the edges are the guards' meaning, both ways, on natural numbers; hence the cycle refutes the guards. |
| H3 | `split2`, over the guards as read. |
| H4 | M8.4: if the point still changes after as many rounds as vertices, there is a closed walk of positive weight. Last, and only if it is short. |

## Tests

| Id | Test |
| --- | --- |
| T1 | A maximum whose two sides clash for different reasons: "no result". One side feasible: a member. A shared choice read twice, where only the mixed line would have a solution. A side whose result can't be read but whose guards clash. |
| T2 | A side omitted from the certificate; two sides exchanged; a clash claimed for a guard that can be met. All refused. |
| T3 | `a ≤ b`, `b + 1 ≤ a`: "no result", with the cycle in the words of the guards. The pin of `M7Tests` that says "still climbing after 200 steps" changes. `2a = 2b + 1` stays undecided: it is no difference. |
| T4 | A cycle of weight zero (a result exists); an upper bound that can't be met; the reversed chain; a cycle with a long tail. |
| T5 | Mutants of the checker: ends not joined; weight zero accepted; an edge of another system. |
| T6 | `2 ≤ a + b`, `a ≤ 1`, `b ≤ 1`: a member at (1, 1). `5 ≤ a + b` alone. With a third guard that needs another split. |

## Acceptance criteria

1. T1 to T3 through the public commands.
2. Axioms: `propext`, `Quot.sound`. Nothing trusts a proposal, and no budget becomes a negative answer.
3. Every pinned reply that changes is listed.

## Out of scope

General integer programming. A refutation by splitting. Coefficients above one in M8.2.

## What to report back

`doc/reports/REPORT-M8.md`, `doc/trace/M8.md`: how many of the tree's undecided replies are left, and of what kinds.

## Appendix: as compiled

"No result", against `Cleap.Bridge.M7Alts` and `M7Least`:

```lean
open Cleap.Source Cleap.Bridge
namespace Cleap.Bridge.Alts
/-- every line's guards clash: no value at all -/
def allClash {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (cs : List (Nat × List Nat)) : Bool :=
  decide ((lines e).map (fun p => LeastPoint.clash? ρ p.2) = cs.map some)
theorem allClash_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {cs : List (Nat × List Nat)}
    (h : allClash ρ e cs = true) (v : Val a) (ht : Total v) : ¬ Derives ρ e v := by
  intro hv
  obtain ⟨p, hp, hd⟩ := (lines_iff e v).mp hv
  have h1 := of_decide_eq_true h
  have : LeastPoint.clash? ρ p.2 ∈ cs.map some := h1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨c, _, hc⟩ := List.mem_map.mp this
  exact LeastPoint.clash?_excl hc.symm v ht hd
#print axioms allClash_excl
end Cleap.Bridge.Alts
```

Differences and the split:

```lean
/-! difference constraints: `v x ≥ v y + d`, node 0 is the constant 0 -/
namespace Diff
structure Edge where
  dst : Nat
  src : Nat
  w : Int
  deriving DecidableEq, Repr
def Edge.holds (v : Nat → Int) (e : Edge) : Prop := v e.src + e.w ≤ v e.dst
/-- A walk from `a`, each edge starting where the last ended; its end and its weight. -/
def walk? (g : List Edge) : Nat → List Nat → Option (Nat × Int)
  | a, [] => some (a, 0)
  | a, i :: is =>
    match g[i]? with
    | none => none
    | some e => if e.src = a then (walk? g e.dst is).map fun p => (p.1, e.w + p.2) else none
theorem walk_le {g : List Edge} {v : Nat → Int} (h : ∀ e ∈ g, e.holds v) :
    ∀ (is : List Nat) (a b : Nat) (w : Int), walk? g a is = some (b, w) → v a + w ≤ v b := by
  intro is
  induction is with
  | nil => intro a b w e; simp [walk?] at e; obtain ⟨rfl, rfl⟩ := e; simp
  | cons i is ih =>
    intro a b w e
    simp only [walk?] at e
    split at e
    · cases e
    · rename_i d hd
      split at e
      · rename_i hs
        cases hw : walk? g d.dst is with
        | none => simp [hw] at e
        | some p =>
          simp [hw] at e
          obtain ⟨e1, e2⟩ := e
          have h1 := ih d.dst p.1 p.2 (by rw [hw])
          have h2 := h d (List.mem_of_getElem? hd)
          unfold Edge.holds at h2
          subst hs; subst e1
          omega
      · cases e
def cycleOk (g : List Edge) (a : Nat) (is : List Nat) : Bool :=
  match walk? g a is with
  | some (b, w) => b == a && decide (0 < w)
  | none => false
/-- **The certificate**: a closed walk of positive weight leaves no valuation. -/
theorem cycle_refutes {g : List Edge} {a : Nat} {is : List Nat} (h : cycleOk g a is = true) :
    ¬ ∃ v : Nat → Int, ∀ e ∈ g, e.holds v := by
  intro ⟨v, hv⟩
  unfold cycleOk at h
  split at h
  · rename_i b w hw
    simp at h
    have := walk_le hv is a b w hw
    obtain ⟨h1, h2⟩ := h
    subst h1; omega
  · cases h
/-- One synchronous round over nodes `0..n-1`. -/
def round (g : List Edge) (d : Nat → Int) : Nat → Int :=
  fun x => g.foldl (fun m e => if e.dst = x then max m (d e.src + e.w) else m) (d x)
def stable (g : List Edge) (d : Nat → Int) : Bool := g.all fun e => decide (d e.src + e.w ≤ d e.dst)
theorem stable_sat {g : List Edge} {d : Nat → Int} (h : stable g d = true) : ∀ e ∈ g, e.holds d := by
  intro e he; have := List.all_eq_true.mp h e he; simpa [Edge.holds] using this
/-- the round stays below every solution above it: the least one -/
theorem round_le {g : List Edge} {d v : Nat → Int} (hv : ∀ e ∈ g, e.holds v) (h : ∀ x, d x ≤ v x) :
    ∀ x, round g d x ≤ v x := by
  intro x; unfold round
  suffices ∀ (l : List Edge) (m : Int), (∀ e ∈ l, e ∈ g) → m ≤ v x →
      l.foldl (fun m e => if e.dst = x then max m (d e.src + e.w) else m) m ≤ v x from
    this g (d x) (fun _ h => h) (h x)
  intro l
  induction l with
  | nil => intro m _ hm; exact hm
  | cons e l ih =>
    intro m hl hm
    simp only [List.foldl_cons]
    refine ih _ (fun e he => hl e (List.mem_cons_of_mem _ he)) ?_
    split
    · rename_i hx
      have h1 := hv e (hl e List.mem_cons_self); unfold Edge.holds at h1
      have := h e.src; subst hx; omega
    · exact hm
#print axioms cycle_refutes
#print axioms stable_sat
#print axioms round_le
def it (g : List Edge) (n : Nat) (k : Nat) : List Int := 
  let d := Nat.repeat (fun d => let r := round g d; let a := (Array.range n).map r; fun x => a[x]?.getD 0) k (fun _ => 0)
  (List.range n).map d
-- a ≤ b, b+1 ≤ a
def g1 : List Edge := [⟨2,1,0⟩,⟨1,2,1⟩]
#guard cycleOk g1 1 [0,1]
#guard !cycleOk [⟨2,1,0⟩,⟨1,2,0⟩] 1 [0,1]
-- reversed chain: 1≥0+1 ; 2≥1, 3≥2, 4≥3 listed in reverse
def chain : List Edge := [⟨4,3,0⟩,⟨3,2,0⟩,⟨2,1,0⟩,⟨1,0,1⟩]
#eval (List.range 6).map (it chain 5)
-- cycle with a long tail
def tail : List Edge := [⟨2,1,0⟩,⟨1,2,1⟩,⟨3,2,0⟩,⟨4,3,0⟩]
#eval (List.range 8).map (it tail 5)
/-- the cover of `k ≤ a + b` at lower bounds -/
theorem split2 {a b l m k : Nat} (h1 : l ≤ a) (h2 : m ≤ b) (h : k ≤ a + b) :
    ∃ i, i ≤ k - (l + m) ∧ l + i ≤ a ∧ m + (k - (l + m) - i) ≤ b := by
  refine ⟨min (a - l) (k - (l + m)), ?_, ?_, ?_⟩ <;> omega
#print axioms split2
end Diff
```

`it tail 5` prints, round by round, vertices 3 and 4 still rising though only 1 and 2 are on the cycle.
