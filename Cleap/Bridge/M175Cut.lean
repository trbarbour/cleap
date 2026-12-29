import Cleap.Bridge.M162Clash

/-!
# Cleap.Bridge.M175Cut: what one division of a fact gives, and when it finds a place (step M175)

doc/TASK-LEAN-AFTER-1314.md M175; doc/reports/REPORT-M175.md.

* `cut_total`, `cut_proposed`: a cut by `d` is never refused by step M23's rules, and its row is `divide d r`, whatever lines came before.
* `Shelf`: what the two halves of the search have in common as stores of facts. `free` counts the facts that can still come for certain.
* `first_shelf`, `later_shelf`: both halves are such stores, the second one without eviction.
-/

namespace Cleap.Bridge.M175Cut

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (push implied)
open Cleap.Bridge.M46Allow (cut largest)
open Cleap.Bridge.M80Search (Over implied_self implied_trans)
open Cleap.Bridge.M83Sums (Engine firstHalf secondHalf remainders remainders_cons)
open Cleap.Bridge.M97Facts (Told say say_more)
open Cleap.Bridge.M162Found (seen plain later_add)

variable {n : Nat} {gs : List Con}

/-! ## The row of a cut -/

/-- The coefficients without their remainders. -/
def cleared (d : Nat) (cs : List Int) : List Int := cs.map fun c => c - c % (d : Int)

theorem lin2_zero : ∀ (n : Nat) (cs : List Int), cs.length = n → AbsCases.lin2 1 cs 1 (List.replicate n 0) = cs
  | 0, [], _ => rfl
  | n + 1, c :: cs, h => by
    show (1 * c + 1 * 0) :: AbsCases.lin2 1 cs 1 (List.replicate n 0) = _
    rw [lin2_zero n cs (Nat.succ.inj h)]; congr 1; omega

/-- The remainders from the entry `i` on, added up: nothing before `i`, and then what is taken off. -/
theorem remainders_total {d : Nat} (hd : 0 < d) {ls : List Line} : ∀ (cs : List Int) (i : Nat), i + cs.length = n →
    total n (say n gs ls) (remainders d cs i) = .ok (List.replicate i 0 ++ cs.map fun c => -(c % (d : Int)), 0)
  | [], i, h => by
    have h : i = n := h
    subst h
    show Except.ok _ = Except.ok _
    rw [List.map_nil, List.append_nil]
  | c :: cs, i, h => by
    have h' : i + 1 + cs.length = n := by rw [← h, List.length_cons]; omega
    have ih := remainders_total hd (ls := ls) cs (i + 1) h'
    rw [remainders_cons]
    by_cases h0 : c % (d : Int) = 0
    · rw [ite_eq_left h0, ih, List.map_cons, h0, List.replicate_succ', List.append_assoc]; rfl
    · rw [ite_eq_right h0]
      unfold total
      rw [ite_eq_right (Int.not_lt.mpr (Int.emod_nonneg _ (by omega))), ih, show say n gs ls (.unknown i) = .ok (AbsCases.unit n i (-1), 0) from ite_eq_left (by omega)]
      dsimp only
      refine congrArg Except.ok (Prod.ext ?_ (by show _ * (0 : Int) + 0 = 0; rw [Int.mul_zero]; rfl))
      show AbsCases.lin2 _ (AbsCases.unit n i (-1)) 1 _ = _
      clear ih h0
      rw [List.map_cons]
      dsimp only
      generalize c % (d : Int) = m
      generalize e : cs.map (fun c => -(c % (d : Int))) = ys
      have hl : ys.length = cs.length := by rw [← e, List.length_map]
      clear e
      subst h'
      clear h
      induction i with
      | zero =>
        rw [show 0 + 1 + cs.length = ys.length + 1 by omega]
        show (m * -1 + 1 * 0) :: AbsCases.lin2 m (List.replicate ys.length 0) 1 ys = -m :: ys
        congr 1
        · omega
        · clear hl
          induction ys with
          | nil => rfl
          | cons y ys ih =>
            show (m * 0 + 1 * y) :: AbsCases.lin2 m (List.replicate ys.length 0) 1 ys = _
            rw [ih, Int.mul_zero, Int.zero_add, Int.one_mul]
      | succ i ih =>
        rw [show i + 1 + 1 + cs.length = (i + 1 + cs.length) + 1 by omega]
        show (m * 0 + 1 * 0) :: AbsCases.lin2 m (AbsCases.unit (i + 1 + cs.length) i (-1)) 1 (List.replicate (i + 1) 0 ++ ys) = 0 :: _
        rw [ih, Int.mul_zero]; rfl

/-- **The sum of a cut is never refused**, and takes the remainders off. -/
theorem cut_total {d : Nat} (hd : 0 < d) {ls : List Line} {s : Src} {r : Row} (hs : say n gs ls s = .ok r) (hn : r.1.length = n) :
    total n (say n gs ls) (cut s r d).1 = .ok (cleared d r.1, r.2) := by
  show total n (say n gs ls) ((1, s) :: remainders d r.1 0) = _
  unfold total
  rw [ite_eq_right (by decide), hs, remainders_total hd r.1 0 (by omega)]
  refine congrArg Except.ok (Prod.ext ?_ (by show 1 * r.2 + 0 = r.2; omega))
  show AbsCases.lin2 1 r.1 1 ([] ++ r.1.map fun c => -(c % (d : Int))) = r.1.map fun c => c - c % (d : Int)
  rw [List.nil_append]
  generalize r.1 = cs
  induction cs with
  | nil => rfl
  | cons c cs ih => show (1 * c + 1 * -(c % (d : Int))) :: AbsCases.lin2 1 cs 1 _ = _; rw [ih, List.map_cons]; congr 1; omega

theorem cleared_mod (d : Nat) (cs : List Int) : ∀ c ∈ cleared d cs, c % (d : Int) = 0 := fun c hc => by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  exact Int.emod_eq_zero_of_dvd ⟨a / d, by have := Int.mul_ediv_add_emod a d; omega⟩

theorem firstLeft_none {d : Nat} : ∀ (cs : List Int) (i : Nat), (∀ c ∈ cs, c % (d : Int) = 0) → firstLeft d cs i = none
  | [], _, _ => rfl
  | c :: cs, i, h => by unfold firstLeft; rw [ite_eq_left (h c (.head _))]; exact firstLeft_none cs (i + 1) fun c hc => h c (.tail _ hc)

/-- Without the remainders the division gives what rounding down gives. -/
theorem cleared_divide {d : Nat} (hd : 0 < d) (r : Row) : divide d (cleared d r.1, r.2) = divide d r := by
  refine Prod.ext ?_ rfl
  show (cleared d r.1).map (· / (d : Int)) = r.1.map (· / (d : Int))
  unfold cleared
  rw [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  show (c - c % (d : Int)) / d = c / d
  rw [show c - c % (d : Int) = d * (c / d) by have := Int.mul_ediv_add_emod c d; omega, Int.mul_ediv_cancel_left _ (by omega)]

theorem push_ok {ls : List Line} {how : Rule} {r : Row} (h : derive n (say n gs ls) how = .ok r) : push n gs ls how = some (ls ++ [⟨how, r⟩], .line ls.length, r) := by
  unfold push
  rw [show derive n (M23Round.find n gs ls ls.length) how = .ok r from h]

/-- **What a cut proposes**: always the row `divide d r`, with at most two new lines. -/
theorem cut_proposed {d : Nat} (hd : 1 < d) {ls : List Line} {s : Src} {r : Row} (hs : say n gs ls s = .ok r) (hn : r.1.length = n) :
    ∃ xs s', M51Retire.propose n gs ls (cut s r d).1 (fun _ => d) = some (ls ++ xs, s', divide d r) ∧ xs.length ≤ 2 := by
  have h0 := cut_total (Nat.lt_of_succ_lt hd) hs hn
  have fin : ∀ (ls' : List Line) (s' : Src), say n gs ls' s' = .ok (cleared d r.1, r.2) →
      push n gs ls' (.div d s') = some (ls' ++ [⟨.div d s', divide d r⟩], .line ls'.length, divide d r) := fun ls' s' h => push_ok (by
    show (if d = 0 then _ else _) = _
    rw [ite_eq_right (by omega), h]
    dsimp only
    rw [firstLeft_none _ _ (cleared_mod d r.1)]
    exact congrArg Except.ok (cleared_divide (Nat.lt_of_succ_lt hd) r))
  have h1 : ¬ d ≤ 1 := Nat.not_le.mpr hd
  unfold M51Retire.propose
  generalize e : (cut s r d).1 = ps at h0
  split
  · next s1 =>
    -- No remainder: the fact itself is divided.
    have e' : (1, s) :: remainders d r.1 0 = [(1, s1)] := e
    have hs1 : s = s1 := by injection e' with e' _; injection e'
    subst hs1
    unfold total at h0
    rw [ite_eq_right (by decide), hs] at h0
    have h2 : (plus 1 r (List.replicate n 0, 0)) = r := Prod.ext (lin2_zero n r.1 hn) (by show 1 * r.2 + 0 = r.2; omega)
    have h3 : r = (cleared d r.1, r.2) := by
      have : (Except.ok (plus 1 r (List.replicate n 0, 0)) : Except Why Row) = _ := h0
      rw [h2] at this; injection this
    rw [show M23Round.find n gs ls ls.length s = .ok r from hs]
    refine ⟨[⟨.div d s, divide d r⟩], .line ls.length, ?_, Nat.le_succ 1⟩
    show (if d ≤ 1 then _ else _) = _
    rw [ite_eq_right h1]
    exact fin ls s (hs.trans (congrArg Except.ok h3))
  · rw [push_ok (show derive n (say n gs ls) (.sum ps) = _ from h0)]
    refine ⟨[⟨.sum ps, (cleared d r.1, r.2)⟩, ⟨.div d (.line ls.length), divide d r⟩], .line (ls ++ [(⟨.sum ps, (cleared d r.1, r.2)⟩ : Line)]).length, ?_, Nat.le_refl 2⟩
    show (if d ≤ 1 then _ else _) = _
    rw [ite_eq_right h1, fin _ (.line ls.length) (M97Facts.push_say (push_ok (show derive n (say n gs ls) (.sum ps) = _ from h0))).2.2, List.append_assoc]; rfl

/-! ## Stores of facts -/

/-- **A store of facts that never forgets.** `free s` new facts can still come for certain, whatever they are. -/
structure Shelf {σ : Type} (n : Nat) (gs : List Con) (E : Engine σ) (I : σ → Prop) (free tick : σ → Nat) : Prop where
  safe : M162Found.Safe n gs E I
  /-- One sum takes one place at most. -/
  less : ∀ s p ps d, I s → free s ≤ free (E.add s p ps d) + 1
  over : ∀ s p ps d, Over (E.facts s) (E.facts (E.add s p ps d))
  longer : ∀ s p ps d, I s → ∃ xs, E.lines (E.add s p ps d) = E.lines s ++ xs
  /-- **Where there is a place, a cut gets one**, or another fact implies it. -/
  admit : ∀ s src r d, I s → 1 < d → say n gs (E.lines s) src = .ok r → 0 < free s → ∃ x ∈ E.facts (E.add s (.cut d) (cut src r d).1 fun _ => d), implied (divide d r) x.2 = true
  /-- A cut that a fact implies takes no place. -/
  still : ∀ s src r d, I s → 1 < d → say n gs (E.lines s) src = .ok r → (∃ x ∈ E.facts s, implied (divide d r) x.2 = true) → free s ≤ free (E.add s (.cut d) (cut src r d).1 fun _ => d)
  busy : ∀ s, 0 < free s → E.idle s = false
  /-- The counter of new facts. -/
  step : ∀ s p ps d, (tick (E.add s p ps d) = tick s ∧ E.facts (E.add s p ps d) = E.facts s) ∨ tick (E.add s p ps d) = tick s + 1
  same : ∀ a b, E.same a b = true → tick a = tick b

theorem any_iff {r : Row} {fs : List (Src × Row)} : fs.any (implied r ·.2) = true ↔ ∃ x ∈ fs, implied r x.2 = true := List.any_eq_true

/-! ### The first half -/

theorem first_cases (limit : Nat) (st : M30Bound.State) (ps : List (Int × Src)) (d : Row → Nat) :
    ((st.add n gs limit ps d).facts = st.facts ∧ (st.add n gs limit ps d).lines = st.lines) ∨
      ∃ x xs, (st.add n gs limit ps d).facts = st.facts ++ [x] ∧ (st.add n gs limit ps d).lines = xs ∧ st.facts.length < limit := by
  unfold M30Bound.State.add
  dsimp only
  split
  · exact .inl ⟨rfl, rfl⟩
  · split
    · exact .inl ⟨rfl, rfl⟩
    · split
      · exact .inl ⟨rfl, rfl⟩
      · next h => exact .inr ⟨_, _, rfl, rfl, Nat.not_le.mp h⟩

/-- The step of the first half with step M51's name for what is proposed. -/
theorem first_add (limit : Nat) (st : M30Bound.State) (ps : List (Int × Src)) (d : Row → Nat) :
    st.add n gs limit ps d = match M51Retire.propose n gs st.lines ps d with
      | none => st
      | some (lines, s, r) => if st.facts.any (implied r ·.2) then st else if limit ≤ st.facts.length then { st with full := true } else { st with lines, facts := st.facts ++ [(s, r)] } := rfl

theorem first_shelf (limit : Nat) (early : M63Joined.Early) :
    Shelf n gs (firstHalf n gs limit early) (fun st => Told n gs st ∧ M162Found.Cover gs st.facts) (fun st => limit - st.facts.length) fun st => st.facts.length where
  safe := M162Found.first_safe limit early
  less st _ ps d _ := by
    show _ ≤ limit - (st.add n gs limit ps d).facts.length + 1
    rcases first_cases (n := n) (gs := gs) limit st ps d with ⟨e, _⟩ | ⟨x, _, e, _, _⟩ <;> rw [e]
    · exact Nat.le_succ _
    · rw [List.length_append, List.length_singleton]; omega
  over st _ ps d x hx := ⟨x, M97Facts.add_keeps limit ps d x hx, implied_self _⟩
  longer st _ ps d h := (M97Facts.add_facts h.1 limit ps d).2.1
  admit st src r d h hd hs hf := by
    have hs : say n gs st.lines src = .ok r := hs
    obtain ⟨xs, s', e, _⟩ := cut_proposed hd hs (M97Facts.say_even h.1.even hs)
    show ∃ x ∈ (st.add n gs limit _ _).facts, _
    rw [first_add, e]
    dsimp only
    by_cases i : st.facts.any (implied (divide d r) ·.2) = true
    · rw [ite_eq_left i]; exact any_iff.mp i
    · rw [ite_eq_right i, ite_eq_right (by omega)]
      exact ⟨_, List.mem_append_right _ (.head _), implied_self _⟩
  still st src r d h hd hs i := by
    have hs : say n gs st.lines src = .ok r := hs
    obtain ⟨xs, s', e, _⟩ := cut_proposed hd hs (M97Facts.say_even h.1.even hs)
    show _ ≤ limit - (st.add n gs limit _ _).facts.length
    rw [first_add, e]
    dsimp only
    rw [ite_eq_left (show st.facts.any (implied (divide d r) ·.2) = true from any_iff.mpr i)]; exact Nat.le_refl _
  busy st h := by
    show early.test₁ limit st = false
    unfold M63Joined.Early.test₁
    split
    · rfl
    · exact decide_eq_false (by omega)
  step st _ ps d := by
    show (_ = _ ∧ (st.add n gs limit ps d).facts = _) ∨ (st.add n gs limit ps d).facts.length = _
    rcases first_cases (n := n) (gs := gs) limit st ps d with ⟨e, _⟩ | ⟨x, _, e, _, _⟩
    · exact .inl ⟨congrArg List.length e, e⟩
    · exact .inr (by rw [e, List.length_append]; rfl)
  same _ _ h := of_decide_eq_true h

/-! ### The second half, without eviction -/

theorem push_one {ls ls' : List Line} {how : Rule} {s : Src} {r : Row} (e : push n gs ls how = some (ls', s, r)) : ls'.length = ls.length + 1 := by
  unfold push at e
  split at e
  · cases e; exact List.length_append
  · cases e

theorem propose_two {ls ls' : List Line} {ps : List (Int × Src)} {d : Row → Nat} {s : Src} {r : Row} (e : M51Retire.propose n gs ls ps d = some (ls', s, r)) : ls'.length ≤ ls.length + 2 := by
  unfold M51Retire.propose at e
  obtain ⟨⟨ls1, s1, r1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
  have h1 : ls1.length ≤ ls.length + 1 := by
    split at e1
    · split at e1
      · cases e1; exact Nat.le_succ _
      · cases e1
    · exact Nat.le_of_eq (push_one e1)
  dsimp only at e2
  split at e2
  · cases e2; exact Nat.le_succ_of_le h1
  · have := push_one e2; omega

/-- What step M51 does with a sum, where nothing is evicted. -/
theorem later_cases {lim : M51Retire.Limits} (he : lim.evict = false) (st : M51Retire.State) (ps : List (Int × Src)) (d : Row → Nat) :
    ((st.add lim n gs ps d).facts = st.facts ∧ (st.add lim n gs ps d).lines = st.lines ∧ (st.add lim n gs ps d).added = st.added) ∨
      ∃ ls s r left, M51Retire.propose n gs st.lines ps d = some (ls, s, r) ∧ (st.add lim n gs ps d).facts = left ++ [⟨s, r, st.clock⟩] ∧ left.length ≤ st.facts.length ∧
        (st.add lim n gs ps d).lines = ls ∧ (st.add lim n gs ps d).added = st.added + 1 := by
  unfold M51Retire.State.add
  split
  · exact .inl ⟨rfl, rfl, rfl⟩
  · next ls s r hp =>
    split
    · exact .inl ⟨rfl, rfl, rfl⟩
    · dsimp only
      split
      · exact .inl ⟨rfl, rfl, rfl⟩
      · next left out hr =>
        split
        · exact .inl ⟨rfl, rfl, rfl⟩
        · refine .inr ⟨ls, s, r, left, hp, rfl, ?_, rfl, rfl⟩
          rw [M80Search.room_off he hr]
          split
          · exact List.length_filter_le ..
          · exact Nat.le_refl _

/-- The places for facts, and for the lines that prove them: two for each. -/
def left (lim : M51Retire.Limits) (st : M51Retire.State) : Nat := min (lim.facts - st.facts.length) ((lim.archive - st.lines.length) / 2)

theorem later_admit {lim : M51Retire.Limits} {st : M51Retire.State} {ps : List (Int × Src)} {d : Row → Nat} {ls : List Line} {s : Src} {r : Row}
    (e : M51Retire.propose n gs st.lines ps d = some (ls, s, r)) (h : 0 < left lim st) : ∃ x ∈ (st.add lim n gs ps d).facts.map M51Retire.Fact.pair, implied r x.2 = true := by
  have hl := propose_two e
  have h1 : 0 < lim.facts - st.facts.length := Nat.lt_of_lt_of_le h (Nat.min_le_left ..)
  have h2 : 0 < (lim.archive - st.lines.length) / 2 := Nat.lt_of_lt_of_le h (Nat.min_le_right ..)
  unfold M51Retire.State.add
  rw [e]
  dsimp only
  by_cases i : st.facts.any (implied r ·.row) = true
  · rw [ite_eq_left i]
    obtain ⟨f, hf, i⟩ := List.any_eq_true.mp i
    exact ⟨_, List.mem_map_of_mem hf, i⟩
  · rw [ite_eq_right i]
    generalize e1 : (if lim.dominance = true then M51Retire.undominated r st.facts else st.facts) = kept
    have hk : kept.length ≤ st.facts.length := by
      rw [← e1]
      split
      · exact List.length_filter_le ..
      · exact Nat.le_refl _
    rw [show M51Retire.room lim kept = some (kept, 0) from ite_eq_left (by omega)]
    dsimp only
    rw [ite_eq_right (by omega)]
    exact ⟨_, List.mem_map_of_mem (List.mem_append_right _ (.head _)), implied_self _⟩

theorem later_shelf {lim : M51Retire.Limits} (he : lim.evict = false) (early : M63Joined.Early) (hc : early ≠ .copied) (hn : ∀ c ∈ gs, c.cs.length = n) :
    Shelf n gs (secondHalf n gs lim early) (fun st => Told n gs (seen st) ∧ M162Found.Cover gs (seen st).facts) (left lim) (·.added) := by
  -- A bound touches the facts that it names, which changes no row.
  have touched : ∀ (P : M51Retire.State → Prop) (s : M51Retire.State) (p : M83Sums.Place) (ps : List (Int × Src)) (d : Row → Nat), P (s.add lim n gs ps d) → P ((s.touch ps).add lim n gs ps d) →
      P ((secondHalf n gs lim early).add s p ps d) := fun P s p ps d h1 h2 => by cases p <;> first | exact h1 | exact h2
  have len : ∀ (s : M51Retire.State) ps, left lim (s.touch ps) = left lim s := fun s ps => by
    unfold left M51Retire.State.touch; dsimp only; rw [List.length_map]
  have less : ∀ (s : M51Retire.State) ps d, left lim s ≤ left lim (s.add lim n gs ps d) + 1 := fun s ps d => by
    unfold left
    rcases later_cases (n := n) (gs := gs) he s ps d with ⟨e1, e2, _⟩ | ⟨ls, _, _, l, e, e1, h, e2, _⟩ <;> rw [e1, e2]
    · exact Nat.le_succ _
    · have := propose_two e
      rw [List.length_append, List.length_singleton]; omega
  have over : ∀ (s : M51Retire.State) ps d, Over (s.facts.map M51Retire.Fact.pair) ((s.add lim n gs ps d).facts.map M51Retire.Fact.pair) := fun s ps d => M80Search.add_over he s ps d
  have names : ∀ (s : M51Retire.State) ps, (s.touch ps).facts.map M51Retire.Fact.pair = s.facts.map M51Retire.Fact.pair := fun s ps => M80Search.touch_names s ps
  have longer : ∀ (s : M51Retire.State) ps d, Told n gs (seen s) → ∃ xs, (s.add lim n gs ps d).lines = s.lines ++ xs := fun s ps d h => by
    rcases later_cases (n := n) (gs := gs) he s ps d with ⟨_, e2, _⟩ | ⟨ls, _, _, l, e, _, _, e2, _⟩ <;> rw [e2]
    · exact ⟨[], (List.append_nil _).symm⟩
    · exact (M162Found.propose_told h.even.lines e).2
  have step : ∀ (s : M51Retire.State) ps d, ((s.add lim n gs ps d).added = s.added ∧ (s.add lim n gs ps d).facts.map M51Retire.Fact.pair = s.facts.map M51Retire.Fact.pair) ∨
      (s.add lim n gs ps d).added = s.added + 1 := fun s ps d => by
    rcases later_cases (n := n) (gs := gs) he s ps d with ⟨e1, _, e3⟩ | ⟨_, _, _, _, _, _, _, _, e3⟩
    · exact .inl ⟨e3, by rw [e1]⟩
    · exact .inr e3
  exact {
    safe := M162Found.later_safe he early hn
    less := fun s p ps d _ => touched (fun x => left lim s ≤ left lim x + 1) s p ps d (less s ps d) (len s ps ▸ less (s.touch ps) ps d)
    over := fun s p ps d => touched (fun x => Over (s.facts.map M51Retire.Fact.pair) (x.facts.map M51Retire.Fact.pair)) s p ps d (over s ps d) (names s ps ▸ over (s.touch ps) ps d)
    longer := fun s p ps d h => touched (fun x => ∃ xs, x.lines = s.lines ++ xs) s p ps d (longer s ps d h.1)
      (longer (s.touch ps) ps d (by rw [show seen (s.touch ps) = seen s from congrArg (M30Bound.State.mk s.lines · false) (names s ps)]; exact h.1))
    admit := fun s src r d h hd hs hf => by
      obtain ⟨xs, s', e, _⟩ := cut_proposed hd hs (M97Facts.say_even h.1.even hs)
      exact later_admit (lim := lim) e hf
    still := fun s src r d h hd hs i => by
      have hs : say n gs s.lines src = .ok r := hs
      obtain ⟨xs, s', e, _⟩ := cut_proposed hd hs (M97Facts.say_even h.1.even hs)
      show _ ≤ left lim (s.add lim n gs _ _)
      unfold M51Retire.State.add
      rw [e]
      dsimp only
      rw [ite_eq_left (by
        obtain ⟨x, hx, i⟩ := i
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
        exact List.any_eq_true.mpr ⟨f, hf, i⟩)]
      exact Nat.le_refl _
    busy := fun s h => by
      have h1 : 0 < lim.facts - s.facts.length := Nat.lt_of_lt_of_le h (Nat.min_le_left ..)
      have h2 : 0 < (lim.archive - s.lines.length) / 2 := Nat.lt_of_lt_of_le h (Nat.min_le_right ..)
      show early.test lim s = false
      cases early with
      | never => rfl
      | copied => exact absurd rfl hc
      | sound =>
        show (decide _ || (_ && decide _)) = false
        rw [decide_eq_false (by omega), decide_eq_false (by omega), Bool.and_false]; rfl
    step := fun s p ps d => touched (fun x => (x.added = s.added ∧ x.facts.map M51Retire.Fact.pair = s.facts.map M51Retire.Fact.pair) ∨ x.added = s.added + 1) s p ps d (step s ps d)
      (names s ps ▸ step (s.touch ps) ps d)
    same := fun _ _ h => of_decide_eq_true h }

end Cleap.Bridge.M175Cut
