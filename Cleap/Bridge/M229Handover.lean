import Cleap.Bridge.M229Steps

/-!
# Cleap.Bridge.M229Handover: the steps that the first half of the command's search leaves, from the request alone (step M229, an experiment)

doc/TASK-LEAN-AFTER-1702.md M229; doc/reports/REPORT-M229.md. Step M222 follows the second half of `#logic_neg_find`'s search, and it asks how many steps the first one leaves (`M222Later.handed`). That was a run. Here it is a theorem.

* `Ready`: what is asked of the guards. Each unknown has a direction in which it grows for ever, and the divisions of the guards lead to a known list of rows, `extra`.
* `Held`: what holds after each round. A division keeps each direction (`grows_divide`), so that no round has a bound, and only divisions add facts. Each of them is in `extra`, and none comes twice.
* `Ready.handed`: **so the first half uses at most `total` steps, however it ends and whatever its limits are.**
* `Ready.command`, `Ready.accepted`: step M222's theorems without the premise on a run.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M229Handover

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M30Bound (Tab State implied start tryPoint)
open Cleap.Bridge.M41Pair (Direction)
open Cleap.Bridge.M46Allow (largest)
open Cleap.Bridge.M83Sums (firstHalf)
open Cleap.Bridge.M87Exact (view)
open Cleap.Bridge.M92Joint (Limits Inner Notes Kept)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M213Replay (fact add_eq)
open Cleap.Bridge.M213Second (kept_add walk_count)
open Cleap.Bridge.M222Later (Pairs Limited handed stepsFor cost sumsOf)
open Cleap.Bridge.M222Sum (Seat)
open Cleap.Bridge.M223Steps (way)
open Cleap.Bridge.M229Steps

variable {ν μ : Type} {n : Nat} {gs : List Con} {y : Nat → Nat → Nat} {lifted : List Nat} {extra : List Row} {st st₀ : State}

/-! ## The premise -/

/-- **What is asked of the guards.** No part of it speaks of the search, and none asks that the guards have a solution. -/
structure Ready (n : Nat) (gs : List Con) (y : Nat → Nat → Nat) (lifted : List Nat) (extra : List Row) : Prop where
  wide : ∀ g ∈ gs, g.cs.length = n
  /-- **Growth**: a direction for each unknown. -/
  grows : ∀ j, j < n → Grows (rowsOf gs) j (y j)
  /-- Some unknowns that are above 0 wherever the guards hold. The list may be empty: each of them makes the number of steps smaller. -/
  lifts : lifted.Nodup ∧ ∀ i ∈ lifted, i < n ∧ Above (rowsOf gs) i
  /-- **Divisions**: each one of a guard or of a row of the list is in the list, or a guard has it already. -/
  closed : ∀ r ∈ rowsOf gs ++ extra, ∀ d, d < largest r + 1 → 1 < d → divide d r ∈ extra ∨ ∃ g ∈ rowsOf gs, implied (divide d r) g = true

/-- The steps of one round with `m` facts: to the first corner, and for each unknown. -/
def round (n l m : Nat) : Nat := way n m + n * near n l m

/-- **The steps of all rounds**, from `m` facts on, if `e` more may come. Each round but the last one has a new fact. -/
def total (n l : Nat) : (m e : Nat) → Nat
  | m, 0 => round n l m
  | m, e + 1 => round n l m + total n l (m + 1) e

theorem round_le (n l : Nat) : ∀ (m e : Nat), round n l m ≤ total n l m e
  | _, 0 => Nat.le_refl _
  | _, _ + 1 => Nat.le_add_right ..

/-- More facts at once leave fewer rounds. -/
theorem total_later (n l m e : Nat) : ∀ g, total n l (m + g) e ≤ total n l m (e + g)
  | 0 => Nat.le_refl _
  | g + 1 => by
    have h := total_later n l (m + 1) e g
    rw [Nat.add_right_comm] at h
    exact Nat.le_trans h (Nat.le_add_left ..)

/-! ## A division keeps a direction -/

theorem view_divide {d : Int} (hd : 0 < d) : ∀ (cs : List Int) (C : Nat → M87Exact.Vec), (∀ c, 0 ≤ C c 0) → d * view C (cs.map (· / d)) 0 ≤ view C cs 0
  | [], _, _ => by show d * 0 ≤ 0; omega
  | c :: cs, C, h => by
    show d * (c / d * C 0 0 + view (fun c => C (c + 1)) (cs.map (· / d)) 0) ≤ c * C 0 0 + view (fun c => C (c + 1)) cs 0
    have h1 := view_divide hd cs (fun c => C (c + 1)) fun c => h (c + 1)
    have h2 := Int.mul_le_mul_of_nonneg_right (Int.mul_ediv_self_le (x := c) (Int.ne_of_gt hd)) (h 0)
    rw [Int.mul_add, ← Int.mul_assoc]; omega

/-- **Where a row doesn't grow, its division doesn't grow either**, since each coefficient is rounded down. -/
theorem grows_divide {d : Nat} (hd : 1 < d) {Y : Nat → Nat} {r : Row} (h : side (fun i => Y i) 0 r ≤ 0) : side (fun i => Y i) 0 (divide d r) ≤ 0 := by
  have pos : (0 : Int) < d := by omega
  have key := view_divide pos r.1 (fun c => place (fun i => (Y i : Int)) 0 (c + 1)) fun c => Int.natCast_nonneg _
  have h : r.2 * 0 + view (fun c => place (fun i => (Y i : Int)) 0 (c + 1)) r.1 0 ≤ 0 := h
  show (divide d r).2 * 0 + view (fun c => place (fun i => (Y i : Int)) 0 (c + 1)) (r.1.map (· / (d : Int))) 0 ≤ 0
  rw [Int.mul_zero, Int.zero_add] at h ⊢
  exact Int.not_lt.mp fun c => by have := Int.mul_pos pos c; omega

/-! ## What holds after each round -/

/-- **A state of the first half**: the guards, and then rows of the list, none of them twice. Each unknown can still grow. -/
structure Held (n : Nat) (gs : List Con) (y : Nat → Nat → Nat) (extra : List Row) (st : State) : Prop where
  told : Told n gs st
  facts : ∃ xs, st.facts = (M46Allow.initial gs).facts ++ xs ∧ (xs.map (·.2)).Nodup ∧ ∀ x ∈ xs, x.2 ∈ extra
  grows : ∀ j, j < n → Grows (st.facts.map (·.2)) j (y j)

theorem Held.start (R : Ready n gs y lifted extra) : Held n gs y extra (M46Allow.initial gs) where
  told := M97Rounds.initial_told R.wide
  facts := ⟨[], (List.append_nil _).symm, .nil, nofun⟩
  grows j hj := by rw [M196Round.initial_rows]; exact R.grows j hj

theorem Held.guards (H : Held n gs y extra st) : ∀ r ∈ rowsOf gs, r ∈ st.facts.map (·.2) := fun r hr => by
  obtain ⟨xs, e, -⟩ := H.facts
  rw [e, List.map_append, M196Round.initial_rows]; exact List.mem_append_left _ hr

/-- **The number of facts** is known beforehand. -/
theorem Held.count (H : Held n gs y extra st) : gs.length ≤ st.facts.length ∧ st.facts.length ≤ gs.length + extra.length := by
  obtain ⟨xs, e, nd, sub⟩ := H.facts
  have := M204Bound.nodup_le nd fun r hr => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact sub x hx
  rw [List.length_map] at this
  rw [e, List.length_append, M196Round.initial_length]; exact ⟨Nat.le_add_right .., Nat.add_le_add_left this _⟩

/-- **A division keeps it.** Its row is new and in the list, or nothing is added. -/
theorem Held.divide (R : Ready n gs y lifted extra) (H : Held n gs y extra st) {f : Src × Row} (hf : f ∈ st.facts) {d : Nat} (h1 : 1 < d) (h2 : d ≤ largest f.2) (limit : Nat) :
    let st' := st.add n gs limit (M46Allow.cut f.1 f.2 d).1 fun _ => d
    Held n gs y extra st' ∧ ∃ xs, st'.facts = st.facts ++ xs := by
  obtain ⟨xs, e, nd, sub⟩ := H.facts
  have told := (add_facts H.told limit (M46Allow.cut f.1 f.2 d).1 fun _ => d).1
  obtain ⟨ls, s, made, -⟩ := M175Cut.cut_proposed (gs := gs) h1 (H.told.facts f hf) (H.told.even.facts f hf)
  have made : fact n gs st.lines (M46Allow.cut f.1 f.2 d).1 (fun _ => d) = some (st.lines ++ ls, s, M23Round.divide d f.2) := made
  have source : f.2 ∈ rowsOf gs ++ extra := by
    rw [e] at hf
    rcases List.mem_append.mp hf with hf | hf
    · exact List.mem_append_left _ (M196Round.initial_rows gs ▸ List.mem_map_of_mem hf)
    · exact List.mem_append_right _ (sub f hf)
  dsimp only
  rw [add_eq, made] at told ⊢
  dsimp only at told ⊢
  by_cases old : st.facts.any (implied (M23Round.divide d f.2) ·.2) = true
  · rw [ite_eq_left old]; exact ⟨H, [], (List.append_nil _).symm⟩
  · rw [ite_eq_right old] at told ⊢
    split at told
    · next c => rw [ite_eq_left c]; exact ⟨⟨told, ⟨xs, e, nd, sub⟩, H.grows⟩, [], (List.append_nil _).symm⟩
    · next c =>
      rw [ite_eq_right c]
      have new : ∀ r ∈ st.facts.map (·.2), implied (M23Round.divide d f.2) r ≠ true := fun r hr i => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        exact old (List.any_eq_true.mpr ⟨x, hx, i⟩)
      have listed : M23Round.divide d f.2 ∈ extra := (R.closed _ source d (Nat.lt_succ_of_le h2) h1).resolve_right fun ⟨g, hg, i⟩ => new g (H.guards g hg) i
      refine ⟨⟨told, ⟨xs ++ [(s, M23Round.divide d f.2)], by rw [← List.append_assoc, ← e], ?_, fun x hx => ?_⟩, fun j hj => ⟨(H.grows j hj).up, fun r hr => ?_⟩⟩, _, rfl⟩
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨nd, List.nodup_cons.mpr ⟨nofun, .nil⟩, fun a ha b hb e' => ?_⟩
        rw [List.mem_singleton.mp hb] at e'
        refine new a ?_ (e' ▸ M106Order.implied_refl _)
        rw [e, List.map_append]; exact List.mem_append_right _ ha
      · rcases List.mem_append.mp hx with hx | hx
        · exact sub x hx
        · rw [List.mem_singleton.mp hx]; exact listed
      · rw [List.map_append] at hr
        rcases List.mem_append.mp hr with hr | hr
        · exact (H.grows j hj).flat r hr
        · rw [List.mem_singleton.mp hr]; exact grows_divide h1 ((H.grows j hj).flat _ (List.mem_map_of_mem hf))

/-! ## The rounds -/

section Rounds

variable {limit : Nat} {early : M63Joined.Early} {c : Inner} {w : Notes ν μ}

/-- **All bounds of a round.** None is found, so that no fact is added. They end early only with a solution or at a limit. -/
theorem bounds_go (H : Held n gs y extra st₀) (nd : lifted.Nodup) (hl : ∀ i ∈ lifted, i < n ∧ Above (st₀.facts.map (·.2)) i) : ∀ (js : List Nat) (fuel : Nat) {t : Tab} (a : Kept State ν μ),
    (∀ j ∈ js, j < n) → Seat n gs st₀ t → a.held.st = st₀ →
    let x := M92Joint.bounds (firstHalf n gs limit early) n gs c w js fuel t a
    fuel ≤ x.2.1 + js.length * near n lifted.length st₀.facts.length ∧ (x.1 = none → x.2.2.held.st = st₀)
  | [], _, _, _, _, _, e => ⟨Nat.le_add_right .., fun _ => e⟩
  | j :: js, fuel, t, a, hj, S, e => by
    have jn := hj j (.head _)
    have uses := near_uses nd hl S.stand j fuel
    have never := fun u r k => never_bounded (u := u) (r := r) (k := k) (fuel := fuel) H.told S jn (H.grows j jn)
    have S' := S.bound j fuel
    unfold M92Joint.bounds
    rw [List.length_cons, Nat.succ_mul]
    dsimp only
    split
    · exact ⟨Nat.le_add_right .., nofun⟩
    · next left s h =>
      rw [M92Joint.bound_ok (g := (w.meter c).toGauge) h] at uses
      dsimp only at uses ⊢
      exact ⟨by omega, nofun⟩
    · next u left s h =>
      rw [M92Joint.bound_ok (g := (w.meter c).toGauge) h] at uses S'
      have held := (M92Joint.visit_plain (n := n) (gs := gs) (w := w) u { a with tables := s }).2
      dsimp only at uses
      split
      · dsimp only; exact ⟨by omega, nofun⟩
      · next b v =>
        rw [v] at held
        have := bounds_go H nd hl js left (t := u) b (fun j h => hj j (.tail _ h)) S' (by rw [show b.held = a.held from held]; exact e)
        exact ⟨by have := this.1; omega, this.2⟩
    · next u r left s h => exact absurd (M92Joint.bound_ok (g := (w.meter c).toGauge) h) (never u r left)

/-- **The rounds use at most `total` steps**, however they end: with an answer, at a limit, or because nothing is new. By induction on the rounds that are allowed. -/
theorem rounds_go (R : Ready n gs y lifted extra) : ∀ (k fuel allow : Nat) (left : Option M63Joined.Left) (a : Kept State ν μ) (e : Nat), Held n gs y extra a.held.st →
    a.held.st.facts.length + e = gs.length + extra.length →
    fuel ≤ (M92Joint.rounds (firstHalf n gs limit early) n gs c w k fuel allow left a).pivots + total n lifted.length a.held.st.facts.length e
  | 0, _, _, _, _, _, _, _ => Nat.le_add_right ..
  | k + 1, fuel, allow, left, a, e, H, he => by
    have one := round_le n lifted.length a.held.st.facts.length e
    unfold round at one
    have first : fuel ≤ ((start n ((firstHalf n gs limit early).facts a.held.st)).settle fuel).2 + way n a.held.st.facts.length := settle_uses H.told fuel
    have lifts : ∀ i ∈ lifted, i < n ∧ Above (a.held.st.facts.map (·.2)) i := fun i hi => ⟨(R.lifts.2 i hi).1, (R.lifts.2 i hi).2.more H.guards⟩
    generalize hr : M92Joint.rounds (firstHalf n gs limit early) n gs c w k = rest
    unfold M92Joint.rounds
    rw [hr]
    split
    · exact Nat.le_add_right ..
    · next left' s h => rw [M92Joint.solve_ok h] at first; dsimp only at first ⊢; omega
    · next u r left' s h => rw [M92Joint.solve_ok h] at first; dsimp only at first ⊢; omega
    · next u left' s h =>
      have h := M92Joint.solve_ok h
      rw [h] at first
      dsimp only at first
      have held := (M92Joint.visit_plain (n := n) (gs := gs) (w := w) u { a with tables := s }).2
      split
      · dsimp only; omega
      · next b v =>
        rw [v] at held
        have held : b.held = a.held := held
        have bs := bounds_go (limit := limit) (early := early) (c := c) (w := w) H R.lifts.1 lifts (List.range n) left' b (fun _ h => List.mem_range.mp h) (Seat.settle H.told h) (by rw [held])
        rw [List.length_range] at bs
        split
        · next o left'' b' e' => rw [e'] at bs; have := bs.1; dsimp only at this ⊢; omega
        · next left'' b' e' =>
          rw [e'] at bs
          obtain ⟨b1, b2⟩ := bs
          dsimp only at b1
          have b2 : b'.held.st = a.held.st := b2 rfl
          rw [show (firstHalf n gs limit early).dirs = [] from rfl]
          unfold M92Joint.sums
          dsimp only
          rw [show (firstHalf n gs limit early).facts a.held.st = a.held.st.facts from rfl]
          obtain ⟨-, ⟨W, xs, ex⟩, -, -⟩ := walk_count (stop := fun a => (firstHalf n gs limit early).idle a.held.st) (f := Kept.cut (firstHalf n gs limit early) n gs c w)
            (R := fun _ x => Held n gs y extra x.held.st ∧ ∃ xs, x.held.st.facts = a.held.st.facts ++ xs) a.held.st.facts allow 0 b'
            (fun f hf _ d x h1 h2 ⟨X, xs, ex⟩ => by
              unfold Kept.cut
              rw [kept_add]
              split
              · obtain ⟨X', ys, ey⟩ := X.divide R (show f ∈ x.held.st.facts by rw [ex]; exact List.mem_append_left _ hf) h1 h2 limit
                exact ⟨X', xs ++ ys, by rw [← List.append_assoc, ← ex]; exact ey⟩
              · exact ⟨X, xs, ex⟩)
            (by rw [b2]; exact ⟨H, [], (List.append_nil _).symm⟩)
          generalize M63Joined.walk _ _ a.held.st.facts allow b' = x at W ex ⊢
          split
          · dsimp only; omega
          · next new =>
            have new : ¬ x.1.held.st.facts.length = a.held.st.facts.length := fun h => new (decide_eq_true h)
            have more : x.1.held.st.facts.length = a.held.st.facts.length + xs.length := by rw [ex, List.length_append]
            obtain ⟨g, hg⟩ : ∃ g, xs.length = g + 1 := ⟨xs.length - 1, by omega⟩
            have top := W.count.2
            obtain ⟨e₁, rfl⟩ : ∃ e₁, e = e₁ + g + 1 := ⟨e - g - 1, by omega⟩
            have ih := rounds_go R k left'' x.2.1 (left <|> x.2.2) x.1 e₁ W (by omega)
            have later := total_later n lifted.length (a.held.st.facts.length + 1) e₁ g
            rw [more, hg, show a.held.st.facts.length + (g + 1) = a.held.st.facts.length + 1 + g by omega, hr] at ih
            show fuel ≤ _ + (round _ _ _ + total _ _ _ _)
            unfold round
            omega

end Rounds

/-! ## The command -/

/-- **The steps that the second half gets, from the request alone.** All but `total` of them are left, whatever the limits are and however the first half ends. -/
theorem Ready.handed (R : Ready n gs y lifted extra) (lim : Limits) : lim.pivots ≤ handed n gs lim + total n lifted.length gs.length extra.length := by
  have := rounds_go (limit := lim.facts) (early := lim.early) (c := lim.caps.inner) (w := Notes.none) R lim.rounds lim.pivots lim.divisors none ⟨{ st := M46Allow.initial gs }, (), ()⟩ extra.length
    (Held.start R) (by rw [M196Round.initial_length])
  dsimp only at this
  rw [M196Round.initial_length] at this
  unfold M222Later.handed M92Joint.firstPart
  dsimp only
  omega

variable {b : Nat} {lim : Limits} {caps : List (Direction × Int)} {spared : List Direction}

/-- **`#logic_neg_find`'s search says no, and its evidence is accepted for the guards as written**: step M222's theorem, where the steps of both halves are counted from the request. Nothing is run. -/
theorem Ready.accepted (R : Ready n (gs.map M174Divide.tight) y lifted extra) (P : Pairs n (gs.map M174Divide.tight) lim b spared) (L : Limited n (rowsOf (gs.map M174Divide.tight)) caps spared)
    (steps : total n lifted.length gs.length extra.length + stepsFor n (rowsOf (gs.map M174Divide.tight)) (cost spared (sumsOf n)) ≤ lim.pivots) :
    ∃ D, (M182Retry.look n gs lim ()).1 = .no D ∧ M23Round.check n gs D = none :=
  P.accepted L (by have := R.handed lim; rw [List.length_map] at this; omega)

end Cleap.Bridge.M229Handover
