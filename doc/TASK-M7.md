# Task brief: step M7 (a repeated unknown; any witness under coupled guards; a maximum answered end to end)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I11-V22-A7-P21-G12-M6.md` (section 5), and `doc/DESIGN.md` D41, D43

**Near the root:** none expected. The `M5*`, `M6*`, `WitnessLaw.lean` and `NegTable*.lean` modules. **M7.4 needs part G13.3 of `doc/TASK-G13.md`**; the rest doesn't.

## Goal and scope

M6 answers a request for a value with a member or an exclusion where the result is a sum of different unknowns and all alternatives have one list of guards. Three questions remain that a user meets at once: `a + a`; "is there any result?" when a guard relates the two unknowns; and a maximum.

Parts, in stop order:

- **M7.1** One unknown with a coefficient in the result.
- **M7.2** Any witness, under guards that relate the unknowns.
- **M7.3** Each alternative with its own guards.
- **M7.4** A maximum, end to end.

You may edit the modules above, and new `Cleap/Bridge/M7*.lean`. M7.1 and M7.2 may land as one change and M7.3 and M7.4 as another.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run in Lean 4.25.0; the code is in the appendix; all with `propext` and `Quot.sound` only.

- **`onePoint_iff`:** with one unknown and `c > 0`, `c·a + k = v` fixes `a` by one division and one check, or has no solution. `a + a` at 4 gives 2, at 5 none.
- **Any witness doesn't need the review's search.** The review asks for a witness that is checked, and not for the least one, and is right that `lawTwo`'s lower ends fail: with `a ≥ 3`, `b ≥ 1`, `a ≤ b` the ends (3, 1) break the guard. But for guards `Σ c·x + k ≤ 0` with **at most one negative coefficient each**, there is a least solution, and raising one unknown at a time from zero finds it: (3, 3) here. `solve_least`: what is returned satisfies every guard. `solve_spec`: every point passed is below every solution, so when a guard can't be met by raising anything, **there is no solution**. The class holds every bound, `a ≤ b`, `a + k ≤ b`, upper bounds on a sum, and `2a ≤ 3b`.
- **Where it doesn't end.** `a ≤ b` with `b + 1 ≤ a`, and `2a = 2b + 1`, climb for ever: fuel runs out and the answer is unknown. A guard with two negative coefficients, such as `a + b ≥ 5`, is outside the class: many minimal solutions, no least.
- **`alts_iff`:** a term with choices and guards has an answer exactly when some one of its alternatives has all its guards true and gives that result (tried on a small language of linear results). The guards belong to the alternative and not to the list.
- One warning for proofs: `omega` on a goal `∃ …` brings in `Classical.choice`, even when it closes the goal by contradiction. Write `exfalso` first.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| X1 | A repeated unknown | The result is normalised to one coefficient for each unknown. With one unknown: `onePoint`, then every guard at that number. No preimage is an exclusion, with the reason shown: below every result, or not divisible. |
| X2 | More general sums | Not here. `2a + 3b = 1` has no solution in natural numbers though 2 and 3 have no common factor, so a later rule must keep the unknowns at least zero as well as the divisibility. |
| X3 | "Any" | The least solution is proposed and then checked at the numbers, as a member is (`reachOk`). The check alone makes it sound. |
| X4 | "None" | From `solve_spec`, for guards in the class: a certificate names the guard that can't be met and the point reached. **The certificate carries the points passed or is recomputed by the checker; it isn't believed.** |
| X5 | Outside the class | Unknown, naming the guard with two unknowns that it pushes up. An existing rule may still answer. The word "least" is used only where the theorem gives it. |
| X6 | Fuel | A bound from the guards' constants if one is easy to prove; otherwise a fixed number, and "unknown: still climbing after n steps". No claim that running out means anything. |
| X7 | Alternatives | A list, computed from the term and not from the user: for each, the path of decisions, its guards, its result. The statement is `alts_iff` for the source terms that the reader serves. |
| X8 | One choice, read twice | An alternative takes one side of a **shared** choice everywhere. The path names the choice, and two entries that disagree on one choice aren't alternatives. |
| X9 | Lines | Each alternative's line has its own list of guards. An unknown that the result doesn't read is a line without an upper end, not a missing one. |
| X10 | An exclusion | One cover for every alternative of the list. The list comes from X7's function in the statement, so an alternative that is left out is a certificate of the wrong type. |
| X11 | A member | One alternative, its unknowns, its path. |

## Theorems

| Id | Statement |
| --- | --- |
| H1 | X1's exclusion and member, by `onePoint_iff`. |
| H2 | X3 and X4 over the guards the reader gives; completeness inside the class when fuel suffices. |
| H3 | `alts_iff` for the served source terms, shared choices included. |
| H4 | A value is excluded exactly when every alternative's line is covered (M6's `lines_excluded_iff`, with a list of guards for each line). |

## Tests

| Id | Test |
| --- | --- |
| T1 | `a + a` at 4 and 5; with a guard that fails at 2; `a + a + 1`; the reply that M6Tests pins as undecided. |
| T2 | The review's cases: `a ≥ lo`, `b ≥ lo`, `a + b ≤ h` at `h = 2·lo` and one below; `a ≥ 3`, `b ≥ 1`, `a ≤ b`. |
| T3 | The two systems that climb for ever: unknown, and in bounded time. `a + b ≥ 5`: unknown from this rule, by name. |
| T4 | X4: a certificate that names a guard which could be met, or a point above a solution, is refused. |
| T5 | The maximum: at `max = 5` a member from each side; with `a ≤ 3`, `b ≤ 3`, 5 is excluded, by two covers. |
| T6 | Mutants: the guards of the two alternatives exchanged; one alternative left out; one list of guards for both. Each gives a wrong answer to a request, or is refused, and the test says which. |
| T7 | One shared choice read twice: the mixed results are excluded; two independent choices admit them. |

## Acceptance criteria

1. T5 through the public commands: graph, member, exclusion, no hand proof. If G13.3 hasn't landed, on the source terms, and said so.
2. Axioms: `propext`, `Quot.sound`. Nothing trusts the proposal.
3. Every pinned reply that changes is listed.

## Out of scope

Sums of two unknowns with coefficients. Guards with two unknowns pushed up. A negative search.

## What to report back

`doc/reports/REPORT-M7.md`, and the entry `doc/trace/M7.md`: how many of the tree's guards are in the class of X4; what the maximum still needs before `min`, or a maximum of three.

## Appendix: as compiled

The least solution:

```lean
/-! least point of a system where each constraint `Σ c x + k ≤ 0` has at most one negative coefficient -/
namespace Least
def dot : List Int → List Nat → Int
  | c :: cs, x :: xs => c * x + dot cs xs
  | _, _ => 0
inductive LE : List Nat → List Nat → Prop
  | nil : LE [] []
  | cons {x y : Nat} {xs ys : List Nat} : x ≤ y → LE xs ys → LE (x :: xs) (y :: ys)
def nonneg (cs : List Int) : Bool := cs.all (fun c => decide (0 ≤ c))
def oneNeg : List Int → Bool
  | [] => true
  | c :: cs => if c < 0 then nonneg cs else oneNeg cs
def up (s m : Int) : Nat := (-((-s) / m)).toNat
/-- Raise the one unknown with a negative coefficient until the constraint can hold. -/
def lift (s : Int) : List Int → List Nat → Option (List Nat)
  | c :: cs, x :: xs => if c < 0 then some ((x + up s (-c)) :: xs) else (lift s cs xs).map (x :: ·)
  | _, _ => none
theorem dot_mono : ∀ {cs : List Int} {xs ys : List Nat}, nonneg cs = true → LE xs ys → dot cs xs ≤ dot cs ys
  | [], _, _, _, _ => by simp [dot]
  | _ :: _, _, _, _, .nil => by simp [dot]
  | c :: cs, _, _, h, .cons (x := x) (y := y) hxy hl => by
    simp only [nonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have := dot_mono (cs := cs) h.2 hl
    have h2 : c * (x : Int) ≤ c * y := Int.mul_le_mul_of_nonneg_left (by omega) h.1
    simp only [dot]; omega
theorem up_le {s m d : Int} (hm : 0 < m) (hd : 0 ≤ d) (h : s ≤ m * d) : (up s m : Int) ≤ d := by
  have : -d ≤ (-s) / m := (Int.le_ediv_iff_mul_le hm).mpr (by rw [Int.neg_mul, Int.mul_comm]; omega)
  unfold up; omega
theorem lift_le : ∀ {cs : List Int} {xs ys : List Nat} {k s : Int}, oneNeg cs = true → LE xs ys →
    dot cs xs + k = s → 0 < s → dot cs ys + k ≤ 0 → ∃ xs', lift s cs xs = some xs' ∧ LE xs' ys
  | [], _, _, _, _, _, _, h, hs, hy => by simp only [dot, Int.zero_add] at h hy; exfalso; omega
  | _ :: _, _, _, _, _, _, .nil, h, hs, hy => by simp only [dot, Int.zero_add] at h hy; exfalso; omega
  | c :: cs, _, _, k, s, h1, .cons (x := x) (y := y) (xs := xs) hxy hl, h, hs, hy => by
    simp only [dot] at h hy
    unfold oneNeg at h1
    unfold lift
    split at h1
    · rename_i hc
      rw [if_pos hc]
      refine ⟨_, rfl, .cons ?_ hl⟩
      have h2 := dot_mono h1 hl
      have h3 : s ≤ (-c) * ((y : Int) - x) := by
        rw [Int.mul_sub, Int.neg_mul, Int.neg_mul]; omega
      have := up_le (by omega) (by omega) h3
      omega
    · rename_i hc
      rw [if_neg hc]
      have h2 : c * (x : Int) ≤ c * y := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      obtain ⟨xs', e, hle⟩ := lift_le (k := k + c * x) (s := s) h1 hl (by omega) hs (by omega)
      exact ⟨x :: xs', by rw [e]; rfl, .cons hxy hle⟩
structure Con where
  cs : List Int
  k : Int
def Con.holds (c : Con) (x : List Nat) : Bool := decide (dot c.cs x + c.k ≤ 0)
inductive Res where
  | least (x : List Nat)
  | none (broken : Con)
  | unknown
/-- Raise until every constraint holds; a constraint that nothing can raise refutes the system. -/
def solve (gs : List Con) : Nat → List Nat → Res
  | 0, _ => .unknown
  | n + 1, x =>
    match gs.find? (fun c => !c.holds x) with
    | .none => .least x
    | some c => match lift (dot c.cs x + c.k) c.cs x with
      | some x' => solve gs n x'
      | .none => .none c
def Sol (gs : List Con) (x : List Nat) : Prop := ∀ c ∈ gs, c.holds x = true
theorem solve_least {gs : List Con} : ∀ {n x x'}, solve gs n x = .least x' → Sol gs x'
  | 0, _, _, h => nomatch h
  | n + 1, x, x', h => by
    unfold solve at h
    split at h
    · rename_i hf; cases h
      intro c hc; simpa using List.find?_eq_none.mp hf c hc
    · split at h
      · exact solve_least h
      · cases h
/-- Every point passed is below every solution. -/
theorem solve_spec {gs : List Con} (h1 : ∀ c ∈ gs, oneNeg c.cs = true) {y : List Nat} (hy : Sol gs y) :
    ∀ {n x}, LE x y → (∀ c, solve gs n x ≠ .none c) ∧ ∀ x', solve gs n x = .least x' → LE x' y
  | 0, _, _ => ⟨nofun, nofun⟩
  | n + 1, x, hx => by
    unfold solve
    split
    · exact ⟨nofun, fun _ h => by cases h; exact hx⟩
    · rename_i c hf
      have hm := List.mem_of_find?_eq_some hf
      have hv := List.find?_some hf
      have hyc := hy c hm
      simp only [Con.holds, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hv hyc
      obtain ⟨x', e, hle⟩ := lift_le (h1 c hm) hx rfl (by omega) hyc
      rw [e]
      exact solve_spec h1 hy hle
end Least
```

One unknown with a coefficient:

```lean
/-- One unknown `a` in the result, `c·a + k` with `c > 0`: the requested value fixes `a`, or there is none. -/
def onePoint (c k v : Int) : Option Nat :=
  let q := (v - k) / c
  if 0 ≤ q ∧ c * q + k = v then some q.toNat else none
theorem onePoint_iff {c k v : Int} (hc : 0 < c) {a : Nat} : onePoint c k v = some a ↔ c * a + k = v := by
  simp only [onePoint]
  constructor
  · intro h
    split at h
    · rename_i hq
      cases h
      rw [Int.toNat_of_nonneg hq.1]; exact hq.2
    · cases h
  · intro h
    have h1 : v - k = c * a := by omega
    have h2 : (v - k) / c = a := by rw [h1]; exact Int.mul_ediv_cancel_left _ (Int.ne_of_gt hc)
    rw [h2]
    rw [if_pos ⟨Int.natCast_nonneg a, h⟩]; rfl
```

Alternatives with their own guards:

```lean
/-! The guarded alternatives of a term, over a tiny language with a choice, a guard and shared variables. -/
namespace Alts
abbrev Lin := List Int × Int          -- Σ c·x + k
inductive Rel | le | eq deriving DecidableEq, Repr
structure Atom where (rel : Rel) (t : Lin) deriving DecidableEq, Repr
def Lin.val (ρ : Nat → Int) (l : Lin) : Int := (go 0 l.1) + l.2
where go : Nat → List Int → Int
  | _, [] => 0
  | i, c :: cs => c * ρ i + go (i + 1) cs
def Atom.holds (ρ : Nat → Int) (a : Atom) : Prop := match a.rel with | .le => a.t.val ρ ≤ 0 | .eq => a.t.val ρ = 0
/-- choice and guard over linear results. -/
inductive Tm | lin (l : Lin) | guard (a : Atom) (e : Tm) | alt (e₁ e₂ : Tm)
inductive Ans (ρ : Nat → Int) : Tm → Int → Prop
  | lin {l : Lin} : Ans ρ (.lin l) (l.val ρ)
  | guard {a : Atom} {e : Tm} {v : Int} : a.holds ρ → Ans ρ e v → Ans ρ (.guard a e) v
  | left {e₁ e₂ : Tm} {v : Int} : Ans ρ e₁ v → Ans ρ (.alt e₁ e₂) v
  | right {e₁ e₂ : Tm} {v : Int} : Ans ρ e₂ v → Ans ρ (.alt e₁ e₂) v
structure Line where (path : List Bool) (guards : List Atom) (result : Lin) deriving DecidableEq, Repr
def alts : Tm → List Line
  | .lin l => [⟨[], [], l⟩]
  | .guard a e => (alts e).map fun p => { p with guards := a :: p.guards }
  | .alt e₁ e₂ => (alts e₁).map (fun p => { p with path := false :: p.path }) ++ (alts e₂).map (fun p => { p with path := true :: p.path })
theorem alts_iff {ρ : Nat → Int} {e : Tm} {v : Int} :
    Ans ρ e v ↔ ∃ p ∈ alts e, (∀ a ∈ p.guards, a.holds ρ) ∧ p.result.val ρ = v := by
  induction e generalizing v with
  | lin l => simp only [alts, List.mem_singleton]; constructor
             · rintro ⟨⟩; exact ⟨_, rfl, by simp, rfl⟩
             · rintro ⟨_, rfl, _, rfl⟩; exact .lin
  | guard a e ih => constructor
                    · rintro ⟨⟩; rename_i h1 h2
                      obtain ⟨p, hp, hg, hr⟩ := ih.mp h2
                      refine ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_, hr⟩
                      intro b hb; cases hb with | head => exact h1 | tail _ hb => exact hg b hb
                    · rintro ⟨_, hp, hg, hr⟩
                      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
                      exact .guard (hg _ (.head _)) (ih.mpr ⟨p, hp', fun b hb => hg b (.tail _ hb), hr⟩)
  | alt e₁ e₂ ih₁ ih₂ => constructor
                         · rintro (_ | _ | h | h)
                           · obtain ⟨p, hp, h⟩ := ih₁.mp h
                             exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩), h⟩
                           · obtain ⟨p, hp, h⟩ := ih₂.mp h
                             exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩), h⟩
                         · rintro ⟨_, hp, h⟩
                           rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
                           · exact .left (ih₁.mpr ⟨p, hp', h⟩)
                           · exact .right (ih₂.mpr ⟨p, hp', h⟩)
def mx : Tm := .alt (.guard ⟨.le, [-1, 1], 0⟩ (.lin ([1], 0))) (.guard ⟨.le, [1, -1], 0⟩ (.lin ([0, 1], 0)))
end Alts
```
