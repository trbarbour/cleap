import Cleap.Bridge.M8Diff
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.M10Edges: a guard that is a difference once lower bounds are known (step M10.1)

doc/TASK-M10.md D1, D2, D3, D7. `c + a ≤ d` is no difference. Where `a ≥ 1` was reached it gives `c + 1 ≤ d`,
which is one. So a guard whose one negative coefficient is `-1`, or that has none, gives an edge from each
unknown with a positive coefficient, and one from zero, with the lower bounds put for all the others.

* `low?`, `highs`: the ends of a guard's edges. A guard with two negative coefficients, or with `-2`, has none (D1).
* `loweredOf`, `lowered`: the edges. **The weights are computed here, from the guards and the bounds** (D2): a
  certificate names an edge by its place in the list, so it can't bring a weight or a bound of its own.
* `lowered_hold`: a solution above the bounds satisfies every edge. Not the other way round: the edge says less than
  the guard, so a witness is still checked with the guard (D7).
* `guardEdges`, `cycleCheck`, `cycle?`: the cycle among a term's guards (step M8.2), with these edges at the bounds
  zero (D3). In one case of a tree the bounds are that case's (`edgesAt`, `Cleap/Bridge/M9Cases.lean`).
-/

namespace Cleap.Bridge.Diff

open Cleap.Bridge.LeastPoint (Con Sol dot at0 LE)

/-- A vertex of the unknowns after the first, as one of all of them. -/
def next : Nat → Nat
  | 0 => 0
  | i + 1 => i + 2

theorem num_next (x : Nat) (xs : List Nat) : ∀ i, num (x :: xs) (next i) = num xs i
  | 0 => rfl
  | _ + 1 => rfl

/-- **Where a constraint's edges end**: the vertex of its one negative coefficient, if that is `-1`; zero where there is
none; nothing where there are two, or another one. -/
def low? : List Int → Option Nat
  | [] => some 0
  | c :: cs => match low? cs with
    | none => none
    | some q => if 0 ≤ c then some (next q) else if c = -1 ∧ q = 0 then some 1 else none

/-- **Where they start**: the vertices of the positive coefficients. -/
def highs : List Int → List Nat
  | [] => []
  | c :: cs => (if 0 < c then [1] else []) ++ (highs cs).map next

/-- What a constraint's sum gains from the bounds to a solution: at least what one unknown with a positive
coefficient gains, less what the unknown pushed up does. -/
theorem low?_spec : ∀ {cs : List Int} {q : Nat} {x y : List Nat}, low? cs = some q → LE x y → cs.length = x.length →
    ∀ p, p = 0 ∨ p ∈ highs cs → dot cs x + (num y p - num x p) - (num y q - num x q) ≤ dot cs y
  | [], q, _, _, h, .nil, _, p, hp => by
    cases h
    rcases hp with rfl | hp
    · exact Int.le_refl _
    · cases hp
  | c :: cs, q, _, _, h, .cons (x := x) (y := y) (xs := xs) (ys := ys) hxy hl, hn, p, hp => by
    unfold low? at h
    split at h
    · cases h
    · rename_i q' hq
      have ih := low?_spec hq hl (Nat.succ.inj hn)
      have ih0 := ih 0 (.inl rfl)
      have z : ∀ l : List Nat, num l 0 = 0 := fun _ => rfl
      have one : ∀ (a : Nat) (l : List Nat), num (a :: l) 1 = a := fun _ _ => rfl
      show c * (x : Int) + dot cs xs + _ - _ ≤ c * y + dot cs ys
      split at h
      · rename_i hc
        cases h
        have m0 : c * (x : Int) ≤ c * y := Int.mul_le_mul_of_nonneg_left (by omega) hc
        rw [num_next, num_next]
        rcases hp with rfl | hp
        · rw [z, z] at ih0 ⊢; omega
        · rcases List.mem_append.mp hp with hp | hp
          · split at hp
            · cases hp with
              | tail _ hp => cases hp
              | head =>
                have m1 := Int.mul_le_mul_of_nonneg_left (show (x : Int) ≤ y by omega) (show 0 ≤ c - 1 by omega)
                rw [Int.sub_mul, Int.sub_mul] at m1
                rw [one, one]; rw [z, z] at ih0; omega
            · cases hp
          · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
            have ih1 := ih p' (.inr hp')
            rw [num_next, num_next]; omega
      · rename_i hc
        split at h
        · rename_i hq0
          cases h
          obtain ⟨rfl, rfl⟩ := hq0
          rw [one, one]
          rcases hp with rfl | hp
          · rw [z, z] at ih0 ⊢; omega
          · rcases List.mem_append.mp hp with hp | hp
            · cases hp
            · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
              have ih1 := ih p' (.inr hp')
              rw [z, z] at ih1
              rw [num_next, num_next]; omega
        · cases h

/-- **The edges of a constraint once lower bounds are known** (D1, D2). One that is a difference has its own edge, which
says all of it, so it gives none here. -/
def loweredOf (x : List Nat) (c : Con) : List Edge :=
  if (edge? c).isSome then [] else match low? c.cs with
    | none => []
    | some q => (0 :: highs c.cs).map fun p => ⟨.lowered c.guard, q, p, dot c.cs x + c.k + num x q - num x p⟩

/-- The same for a system. -/
def lowered (gs : List Con) (x : List Nat) : List Edge := gs.flatMap (loweredOf x)

/-- **A solution above the bounds satisfies every such edge.** -/
theorem lowered_hold {gs : List Con} {x y : List Nat} (hn : ∀ c ∈ gs, c.cs.length = y.length) (hy : Sol gs y)
    (hl : LE x y) (hx : x.length = y.length) : ∀ e ∈ lowered gs x, e.holds (num y) := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  unfold loweredOf at he
  split at he
  · cases he
  · split at he
    · cases he
    · rename_i q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      have h1 := low?_spec hq hl ((hn c hc).trans hx.symm) p (List.mem_cons.mp hp)
      have h2 : dot c.cs y + c.k ≤ 0 := of_decide_eq_true (hy c hc)
      show num y p + (dot c.cs x + c.k + num x q - num x p) ≤ num y q
      omega

theorem next_lt {n : Nat} : ∀ {i : Nat}, i < n + 1 → next i < n + 2
  | 0, _ => Nat.succ_pos _
  | _ + 1, h => Nat.succ_lt_succ h

theorem low?_lt : ∀ {cs : List Int} {q : Nat}, low? cs = some q → q < cs.length + 1
  | [], _, h => by cases h; exact Nat.one_pos
  | c :: cs, q, h => by
    unfold low? at h
    split at h
    · cases h
    · rename_i q' hq
      split at h
      · cases h; exact next_lt (low?_lt hq)
      · split at h
        · cases h; exact Nat.succ_lt_succ (Nat.succ_pos _)
        · cases h

theorem highs_lt : ∀ {cs : List Int} {p : Nat}, p ∈ highs cs → p < cs.length + 1
  | c :: cs, p, h => by
    rcases List.mem_append.mp h with h | h
    · split at h
      · cases h with
        | head => exact Nat.succ_lt_succ (Nat.succ_pos _)
        | tail _ h => cases h
      · cases h
    · obtain ⟨p', hp, rfl⟩ := List.mem_map.mp h
      exact next_lt (highs_lt hp)

theorem lowered_wf {n : Nat} {gs : List Con} {x : List Nat} (hl : ∀ c ∈ gs, c.cs.length = n) : WF n (lowered gs x) := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  unfold loweredOf at he
  split at he
  · cases he
  · split at he
    · cases he
    · rename_i q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      refine ⟨hl c hc ▸ low?_lt hq, ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.succ_pos n
      · exact hl c hc ▸ highs_lt hp

/-! ## The guards of a term -/

open Cleap.Source (Ctx Ty Tm Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.LeastPoint (system system_sol system_length Under)

/-- **The edges of a term's guards**, built from the term by the finder and by the check: the differences, then the
other guards with zero put for the unknowns that aren't at an end. -/
def guardEdges {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : List Edge :=
  let s := system (numIx ρ) 0 e
  edges s.1 s.2 ++ lowered s.2 (List.replicate s.1 0)

/-- The check of a cycle among a term's guards. -/
def cycleCheck {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) (b : Nat) (is : List Nat) : Bool :=
  cycleOk (guardEdges ρ e) b is

/-- A cycle among a term's guards. -/
def cycle? {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : Option (Nat × List Nat) :=
  cycleOf? (guardEdges ρ e) (system (numIx ρ) 0 e).1

/-- **H2**: a cycle of positive weight among the guards excludes every value. -/
theorem cycleCheck_excl {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {b : Nat} {is : List Nat}
    (h : cycleCheck ρ e b is = true) : Cleap.Bridge.AbsRules.Excl ρ e := by
  intro v hv hd
  obtain ⟨y, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
  have hn : ∀ g ∈ (system (numIx ρ) 0 e).2, g.cs.length = y.length := fun g hg => (system_length g hg).trans hl.symm
  refine cycle_refutes h (num y) fun d hd => ?_
  rcases List.mem_append.mp hd with hd | hd
  · exact edges_hold hn hy d hd
  · exact lowered_hold hn hy (hl ▸ LE.zeros y) (List.length_replicate.trans hl.symm) d hd

theorem cycle?_ok {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {p : Nat × List Nat} (h : cycle? ρ e = some p) :
    cycleCheck ρ e p.1 p.2 = true := cycleOf?_ok h

theorem cycle?_isSome {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {b : Nat} {is : List Nat}
    (h : cycleCheck ρ e b is = true) : (cycle? ρ e).isSome = true :=
  cycleOf?_isSome (fun d hd => (List.mem_append.mp hd).elim (edges_wf system_length d) (lowered_wf system_length d)) h

/-- The least numbers that the guards that are differences allow, outermost binder first: a proposal, checked
elsewhere. -/
def diffPoint {Γ : Ctx} {c : Ty} (ρ : Env Γ) (e : Tm Γ c) : List Nat :=
  let s := system (numIx ρ) 0 e
  (point (edges s.1 s.2) s.1).reverse

end Cleap.Bridge.Diff
