import Cleap.Bridge.M162Corner
import Cleap.Bridge.M113Look
import Cleap.Bridge.M80Search

/-!
# Cleap.Bridge.M162Found: the finder never passes a whole corner by (step M162)

doc/TASK-LEAN-AFTER-1258.md M162; doc/reports/REPORT-M162.md. Step M92's finder, which is the search of `#logic_neg_find`, tries each whole corner on the guards. Step M155 left
open whether such a corner can fail there, because a fact had pushed a guard out. **It can't, as long as no fact is evicted**, and the command's limits have no eviction.

* `Safe`: what both halves keep: each fact is a row with evidence, and each guard is implied by a fact. `first_safe`, `later_safe`: they do. The second needs `evict = false`.
* `rounds_tried`: the points that a half tries are exactly the one that it returns. `find_tried`: the same for the whole finder. So **every whole corner is an answer**.

What stays open is which facts have a place (step M162's other module, `M162Clash`), and whether a corner is whole. **Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M162Found

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Stop Tab start implied tryPoint lowest)
open Cleap.Bridge.M41Pair (Direction directions objective)
open Cleap.Bridge.M83Sums (Engine firstHalf secondHalf)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M97Facts (say say_more Told add_facts Longer)
open Cleap.Bridge.M97Rounds (Ends)
open Cleap.Bridge.M162Corner

variable {n : Nat} {gs : List Con}

/-! ## The guards stay implied -/

/-- Each guard follows from one fact alone. -/
def Cover (gs : List Con) (facts : List (Src × Row)) : Prop := ∀ c ∈ gs, ∃ x ∈ facts, implied (c.cs, c.k) x.2 = true

/-- A state of either half, as step M97 sees one. -/
def plain {σ : Type} (E : Engine σ) (s : σ) : M30Bound.State := ⟨E.lines s, E.facts s, false⟩

/-- **What a half keeps, so that a whole corner is an answer.** -/
structure Safe {σ : Type} (n : Nat) (gs : List Con) (E : Engine σ) (I : σ → Prop) : Prop where
  told : ∀ s, I s → Told n gs (plain E s)
  cover : ∀ s, I s → Cover gs (E.facts s)
  add : ∀ s p ps d, I s → I (E.add s p ps d)
  dirs : ∀ dir ∈ E.dirs, ∀ cj ∈ dir, cj.2 < n

theorem Cover.over (hn : ∀ c ∈ gs, c.cs.length = n) {fs fs' : List (Src × Row)} (h : Cover gs fs) (ho : M80Search.Over fs fs') (h1 : ∀ x ∈ fs, x.2.1.length = n) (h2 : ∀ x ∈ fs', x.2.1.length = n) :
    Cover gs fs' := fun c hc => by
  obtain ⟨x, hx, i⟩ := h c hc
  obtain ⟨x', hx', i'⟩ := ho x hx
  exact ⟨x', hx', M80Search.implied_trans (n := n) (a := (.row 0, (c.cs, c.k))) (hn c hc) (h1 x hx) (h2 x' hx') i i'⟩

theorem initial_cover (gs : List Con) : Cover gs (M46Allow.initial gs).facts := fun c hc => by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
  exact ⟨_, List.mem_map_of_mem (List.mk_mem_zipIdx_iff_getElem?.mpr hi), M80Search.implied_self _⟩

/-- **The first half**: its facts only grow. -/
theorem first_safe (limit : Nat) (early : M63Joined.Early) : Safe n gs (firstHalf n gs limit early) fun st => Told n gs st ∧ Cover gs st.facts where
  told _ h := ⟨⟨h.1.even.lines, h.1.even.facts⟩, h.1.facts⟩
  cover _ h := h.2
  add _ _ ps d h := ⟨(add_facts h.1 limit ps d).1, fun c hc => let ⟨x, hx, i⟩ := h.2 c hc; ⟨x, M97Facts.add_keeps limit ps d x hx, i⟩⟩
  dirs := nofun

/-! ### The second half -/

def seen (st : M51Retire.State) : M30Bound.State := ⟨st.lines, st.facts.map M51Retire.Fact.pair, false⟩

/-- A new fact of step M51 has its evidence, as one of step M30 has. -/
theorem propose_told {ls ls' : List Line} {ps : List (Int × Src)} {d : Row → Nat} {s : Src} {r : Row} (hl : ∀ l ∈ ls, l.says.1.length = n)
    (e : M51Retire.propose n gs ls ps d = some (ls', s, r)) : Told n gs ⟨ls', [(s, r)], false⟩ ∧ ∃ xs, ls' = ls ++ xs := by
  have h : Told n gs ⟨ls, [], false⟩ := ⟨⟨hl, nofun⟩, nofun⟩
  have := add_facts h 1 ps d
  have e' : (⟨ls, [], false⟩ : M30Bound.State).add n gs 1 ps d = ⟨ls', [(s, r)], false⟩ := by
    show (match M51Retire.propose n gs ls ps d with
      | none => (⟨ls, [], false⟩ : M30Bound.State)
      | some (lines, s, r) => if ([] : List (Src × Row)).any (implied r ·.2) then ⟨ls, [], false⟩ else if 1 ≤ 0 then ⟨ls, [], true⟩ else ⟨lines, [(s, r)], false⟩) = _
    rw [e]; rfl
  rw [e'] at this
  exact ⟨this.1, this.2.1⟩

theorem later_add {lim : M51Retire.Limits} (he : lim.evict = false) (hn : ∀ c ∈ gs, c.cs.length = n) {st : M51Retire.State} (ps : List (Int × Src)) (d : Row → Nat)
    (h : Told n gs (seen st) ∧ Cover gs (seen st).facts) : Told n gs (seen (st.add lim n gs ps d)) ∧ Cover gs (seen (st.add lim n gs ps d)).facts := by
  have told : Told n gs (seen (st.add lim n gs ps d)) := by
    rcases M51Retire.add_cases (lim := lim) (n := n) (gs := gs) st ps d with ⟨e1, e2, _⟩ | ⟨ls, s, r, left, e, hl, _, _, e1, e2, _⟩
    · unfold seen; rw [e1, e2]; exact h.1
    · obtain ⟨t, xs, hx⟩ := propose_told h.1.even.lines e
      unfold seen
      rw [e1, e2, List.map_append]
      have old : ∀ x ∈ left.map M51Retire.Fact.pair, x ∈ (seen st).facts := fun x hx => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx; exact List.mem_map_of_mem (hl f hf)
      refine ⟨⟨t.even.lines, fun x hx => ?_⟩, fun x hx => ?_⟩ <;> rcases List.mem_append.mp hx with hx | hx
      · exact h.1.even.facts x (old x hx)
      · exact t.even.facts x hx
      · show say n gs ls x.1 = _
        rw [‹ls = _›]; exact say_more (h.1.facts x (old x hx)) xs
      · exact t.facts x hx
  exact ⟨told, h.2.over hn (M80Search.add_over he st ps d) h.1.even.facts told.even.facts⟩

/-- **The second half**: a guard leaves only for a fact that implies it, and that fact in turn only for another such one. **An eviction would break this** (`M162Tests.passed_by`). -/
theorem later_safe {lim : M51Retire.Limits} (he : lim.evict = false) (early : M63Joined.Early) (hn : ∀ c ∈ gs, c.cs.length = n) :
    Safe n gs (secondHalf n gs lim early) fun st => Told n gs (seen st) ∧ Cover gs (seen st).facts where
  told _ h := h.1
  cover _ h := h.2
  add st p ps d h := by
    have h' : Told n gs (seen (st.touch ps)) ∧ Cover gs (seen (st.touch ps)).facts := by
      have e : seen (st.touch ps) = seen st := congrArg (M30Bound.State.mk st.lines · false) (M80Search.touch_names st ps)
      rw [e]; exact h
    cases p with
    | cut => exact later_add he hn ps d h
    | _ => exact later_add he hn ps d h'
  dirs dir hd := (M113Look.direction_ok (.inr rfl) dir hd).2

/-! ## A whole corner is an answer -/

theorem dot_side {r : Row} {c : List Int × Int} (i : implied c r = true) (hc : c.1.length = n) (hr : r.1.length = n) {y : List Nat} (h : dot r.1 y + r.2 ≤ 0) : dot c.1 y + c.2 ≤ 0 := by
  have h1 := Bool.and_eq_true_iff.mp i
  have := M51Retire.dot_le (y := y) (hc.trans hr.symm) h1.2
  have := of_decide_eq_true h1.1
  omega

/-- **It satisfies the guards**, also those that a fact has replaced. -/
theorem corner_point {st : M30Bound.State} {t : Tab} (hn : ∀ c ∈ gs, c.cs.length = n) (told : Told n gs st) (cover : Cover gs st.facts) (f : Fit n gs st t) (l : Low t) {y : List Nat}
    (e : t.corner n = some y) : ∃ h1 h2, tryPoint n gs y = some (.point y h1 h2) := by
  obtain ⟨h1, h2⟩ := f.point l told e
  have h3 : gs.all (·.holds y) = true := List.all_eq_true.mpr fun c hc => by
    obtain ⟨x, hx, i⟩ := cover c hc
    exact decide_eq_true (dot_side i (hn c hc) (told.even.facts x hx) (h2 x hx))
  exact ⟨h1, List.all_eq_true.mp h3, dite_eq_left ⟨h1, h3⟩⟩

/-! ## All points that a search tries -/

/-- Notes of the points that were tried, the last one first. -/
def points : Notes Unit (List (List Nat)) := ⟨fun _ s => s, fun _ s => s, fun e m => match e with | .point y => y :: m | _ => m⟩

def point? : Reply n gs → List (List Nat)
  | .point y _ _ => [y]
  | _ => []

def Out.points : Option (Out n gs) → List (List Nat)
  | some (.reply r) => point? r
  | _ => []

/-- The point that a half returns, if it returns one. -/
def Way.points : Way n gs → List (List Nat)
  | .met (.reply r) => point? r
  | _ => []

section Rounds

variable {σ : Type} {E : Engine σ} {I : σ → Prop} {c : Inner}

theorem add_points (a : Kept σ Unit (List (List Nat))) (p : M83Sums.Place) (ps : List (Int × Src)) (d : Row → Nat) : (a.add E n gs c points p ps d).events = a.events := by
  unfold Kept.add; dsimp only; split <;> rfl

theorem add_safe (S : Safe n gs E I) (a : Kept σ Unit (List (List Nat))) (p : M83Sums.Place) (ps : List (Int × Src)) (d : Row → Nat) (h : I a.held.st) : I (a.add E n gs c points p ps d).held.st := by
  rw [add_held]
  unfold M83Sums.gated
  dsimp only
  split
  · exact S.add _ _ _ _ h
  · exact h

/-- What a stage does to the points: it adds the one that it returns, and nothing else. -/
def Fair (I : σ → Prop) (m : List (List Nat)) (x : Option (Out n gs) × Nat × Kept σ Unit (List (List Nat))) : Prop :=
  x.2.2.events = Out.points x.1 ++ m ∧ I x.2.2.held.st

/-- **A visit finds no whole corner, or an answer.** -/
theorem visit_ends (hn : ∀ c ∈ gs, c.cs.length = n) {st : M30Bound.State} (told : Told n gs st) (cover : Cover gs st.facts) {t : Tab} (f : Fit n gs st t) (l : Low t)
    (a : Kept σ Unit (List (List Nat))) :
    visit n gs points t a = (none, a) ∨ ∃ y h1 h2, visit n gs points t a = (some (.point y h1 h2), { a with events := y :: a.events }) := by
  unfold visit
  cases e : t.corner n with
  | none => exact .inl rfl
  | some y =>
    obtain ⟨h1, h2, e⟩ := corner_point hn told cover f l e
    exact .inr ⟨y, h1, h2, by dsimp only; rw [e]; rfl⟩

variable (S : Safe n gs E I) (hn : ∀ c ∈ gs, c.cs.length = n)
include S hn

theorem bounds_fair {m : List (List Nat)} {st : M30Bound.State} (told : Told n gs st) (cover : Cover gs st.facts) : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a : Kept σ Unit (List (List Nat))),
    Fit n gs st t → Low t → a.events = m → I a.held.st → Fair I m (bounds E n gs c points js fuel t a)
  | [], _, _, _, _, _, ha, h => ⟨ha, h⟩
  | j :: js, fuel, t, a, f, l, ha, h => by
    unfold bounds
    dsimp only
    cases e : (points.meter c).bound j fuel t a.tables with
    | error => exact ⟨ha, h⟩
    | ok x =>
      obtain ⟨⟨b, fuel'⟩, s⟩ := x
      have k := f.bound l j fuel
      rw [bound_ok e] at k
      dsimp only at k ⊢
      cases b with
      | spent => exact ⟨ha, h⟩
      | unbounded u => 
        dsimp only at k ⊢
        rcases visit_ends hn told cover k.1 k.2 { a with tables := s } with e | ⟨y, h1, h2, e⟩ <;> rw [e]
        · exact bounds_fair told cover js fuel' _ _ k.1 k.2 ha h
        · exact ⟨congrArg (y :: ·) ha, h⟩
      | bounded u r =>
        dsimp only at k ⊢
        have ha' := (add_points (E := E) (n := n) (gs := gs) (c := c) (note points (.terms (u.parts r)) { a with tables := s }) (.bound j) (lowest (u.parts r)) fun row => (row.1.getD j 0).toNat).trans ha
        have h' := add_safe (c := c) S (note points (.terms (u.parts r)) { a with tables := s }) (.bound j) (lowest (u.parts r)) (fun row => (row.1.getD j 0).toNat) h
        rcases visit_ends hn told cover k.1.1 k.1.2 _ with e | ⟨y, h1, h2, e⟩ <;> rw [e]
        · exact bounds_fair told cover js fuel' _ _ k.1.1 k.1.2 ha' h'
        · exact ⟨congrArg (y :: ·) ha', h'⟩

theorem sums_fair {m : List (List Nat)} {st : M30Bound.State} (told : Told n gs st) (cover : Cover gs st.facts) : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (a : Kept σ Unit (List (List Nat))),
    (∀ d ∈ ds, ∀ cj ∈ d, cj.2 < n) → Fit n gs st t → Low t → a.events = m → I a.held.st → Fair I m (sums E n gs c points ds fuel t a)
  | [], _, _, _, _, _, _, ha, h => ⟨ha, h⟩
  | dir :: ds, fuel, t, a, hd, f, l, ha, h => by
    have hd' := fun d hm => hd d (.tail _ hm)
    unfold sums
    dsimp only
    split
    · cases e : (points.meter c).bound n fuel { t with eqns := t.eqns ++ [objective n t dir] } (note points (.objective t dir) a).tables with
      | error => exact ⟨ha, h⟩
      | ok x =>
        obtain ⟨⟨b, fuel'⟩, s⟩ := x
        have k := f.sum l dir (hd dir (.head _)) fuel
        rw [bound_ok e] at k
        dsimp only at k ⊢
        cases b with
        | spent => exact ⟨ha, h⟩
        | unbounded u => 
          dsimp only at k ⊢
          rcases visit_ends hn told cover k.1 k.2 { note points (.objective t dir) a with tables := s } with e | ⟨y, h1, h2, e⟩ <;> unfold Tab.known at e <;> dsimp only at e <;> rw [e]
          · exact sums_fair told cover ds fuel' _ _ hd' k.1 k.2 ha h
          · exact ⟨congrArg (y :: ·) ha, h⟩
        | bounded u r =>
          dsimp only at k ⊢
          have ha' := (add_points (E := E) (n := n) (gs := gs) (c := c) (note points (.terms (u.parts r)) { note points (.objective t dir) a with tables := s }) (.sum dir) (lowest (u.parts r))
            M41Pair.common).trans ha
          have h' := add_safe (c := c) S (note points (.terms (u.parts r)) { note points (.objective t dir) a with tables := s }) (.sum dir) (lowest (u.parts r)) M41Pair.common h
          rcases visit_ends hn told cover k.1.1 k.1.2 _ with e | ⟨y, h1, h2, e⟩ <;> unfold Tab.known at e <;> rw [e]
          · exact sums_fair told cover ds fuel' _ _ hd' k.1.1 k.1.2 ha' h'
          · exact ⟨congrArg (y :: ·) ha', h'⟩
    · exact ⟨ha, h⟩

/-- **A half tries exactly the point that it returns.** So every whole corner that it reaches, in whatever round, is an answer, and the search ends there. -/
theorem rounds_tried : ∀ (k fuel allow : Nat) (left : Option M63Joined.Left) (a : Kept σ Unit (List (List Nat))), I a.held.st →
    (rounds E n gs c points k fuel allow left a).last.events = Way.points (rounds E n gs c points k fuel allow left a).way ++ a.events
  | 0, _, _, _, _, _ => rfl
  | k + 1, fuel, allow, left, a, h => by
    have told := S.told _ h
    have cover := S.cover _ h
    unfold rounds
    cases e : (points.meter c).solve fuel (start n (E.facts a.held.st)) a.tables with
    | error => rfl
    | ok x =>
      obtain ⟨⟨b, fuel'⟩, s⟩ := x
      cases b with
      | spent => rfl
      | clash => rfl
      | reached t =>
        obtain ⟨f, l⟩ := Fit.settle told (solve_ok e)
        dsimp only
        unfold visit
        cases e : t.corner n with
        | some y =>
          obtain ⟨h1, h2, e⟩ := corner_point hn told cover f l e
          dsimp only
          rw [e]; rfl
        | none =>
          dsimp only
          have h1 := bounds_fair (c := c) S hn told cover (List.range n) fuel' t { a with tables := s } f l rfl h
          generalize bounds E n gs c points (List.range n) fuel' t { a with tables := s } = x at h1 ⊢
          obtain ⟨o, fuel1, b1⟩ := x
          cases o with
          | some o => cases o <;> exact h1.1
          | none =>
            dsimp only
            have h2 := sums_fair (c := c) S hn told cover E.dirs fuel1 t b1 S.dirs f l h1.1 h1.2
            generalize sums E n gs c points E.dirs fuel1 t b1 = x at h2 ⊢
            obtain ⟨o, fuel2, b2⟩ := x
            cases o with
            | some o => cases o <;> exact h2.1
            | none =>
              dsimp only
              have h3 := M63Joined.walk_keeps (stop := fun a : Kept σ Unit (List (List Nat)) => E.idle a.held.st) (f := Kept.cut E n gs c points)
                (P := fun b => b.events = a.events ∧ I b.held.st) (fun b k hb => ⟨(add_points b _ _ _).trans hb.1, add_safe S b _ _ _ hb.2⟩) (E.facts a.held.st) allow b2 h2
              split
              · show _ = Way.points (Way.met (Option.elim _ _ _)) ++ _
                rw [h3.1]
                cases E.quiet _ <;> rfl
              · rw [rounds_tried _ _ _ _ _ h3.2, h3.1]

end Rounds

/-! ## The finder -/

/-- The points that the finder tried, the last one first. -/
def tried (n : Nat) (gs : List Con) (lim : Limits) : List (List Nat) :=
  let r := find n gs lim points () []
  match r.second with
  | some b => b.ending.last.events
  | none => r.first.ending.last.events

theorem first_tried (hn : ∀ c ∈ gs, c.cs.length = n) (lim : Limits) :
    (firstPart n gs lim points () []).ending.last.events = Way.points (firstPart n gs lim points () []).ending.way :=
  (rounds_tried (first_safe lim.facts lim.early) hn _ _ _ _ _ ⟨M97Rounds.initial_told hn, initial_cover gs⟩).trans (List.append_nil _)

theorem later_tried (hn : ∀ c ∈ gs, c.cs.length = n) (lim : Limits) (he : lim.evict = false) (a : Part n gs M30Bound.State Unit (List (List Nat))) :
    (laterPart n gs lim points a).ending.last.events = Way.points (laterPart n gs lim points a).ending.way ++ a.ending.last.events := by
  have e : (seen (M51Retire.initial gs)) = M46Allow.initial gs := by
    unfold seen M51Retire.initial M46Allow.initial; dsimp only; rw [List.map_map]; rfl
  exact rounds_tried (later_safe he lim.early hn) hn _ _ _ _ _ (by dsimp only; rw [e]; exact ⟨M97Rounds.initial_told hn, initial_cover gs⟩)

/-! ## Notes change nothing -/

/-- What a checked operation says, without its notes. -/
def bare {η ν α : Type} : Except (η × ν) (α × ν) → Except η α
  | .ok (x, _) => .ok x
  | .error (h, _) => .error h

section Bare

variable {ν ν' μ μ' : Type}

theorem pivot_bare {g : M57Bits.Gauge ν} {g' : M57Bits.Gauge ν'} (e : g.digits = g'.digits) (t : Tab) (p : M30Bound.Eqn) (q : Nat) (s : ν) (s' : ν') :
    (∃ h u u', g.pivot t p q s = .error (h, u) ∧ g'.pivot t p q s' = .error (h, u')) ∨ ∃ u u', g.pivot t p q s = .ok (t.pivot p q, u) ∧ g'.pivot t p q s' = .ok (t.pivot p q, u') := by
  unfold M57Bits.Gauge.pivot M57Bits.Gauge.allow
  rw [e]
  by_cases h : p.entries.getD q 0 = 0
  · rw [ite_eq_left h, ite_eq_left h]; exact .inl ⟨_, _, _, rfl, rfl⟩
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases h : (M57Bits.Op.pivot t p q).need ≤ g'.digits
    · rw [ite_eq_left h, ite_eq_left h]; exact .inr ⟨_, _, rfl, rfl⟩
    · rw [ite_eq_right h, ite_eq_right h]; exact .inl ⟨_, _, _, rfl, rfl⟩

theorem settle_bare {g : M57Bits.Gauge ν} {g' : M57Bits.Gauge ν'} (e : g.digits = g'.digits) : ∀ (fuel : Nat) (t : Tab) (s : ν) (s' : ν'),
    bare (g.settle fuel t s) = bare (g'.settle fuel t s') := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s s'
    unfold M57Bits.Gauge.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => rfl
    | some r => dsimp only; cases t.enters r (· < 0) <;> rfl
  | succ fuel ih =>
    intro t s s'
    unfold M57Bits.Gauge.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => rfl
    | some r =>
      dsimp only
      cases t.enters r (· < 0) with
      | none => rfl
      | some q =>
        dsimp only
        rcases pivot_bare e t r q s s' with ⟨h, u, u', e1, e2⟩ | ⟨u, u', e1, e2⟩ <;> rw [e1, e2]
        · rfl
        · exact ih ..

theorem bound_bare {g : M57Bits.Gauge ν} {g' : M57Bits.Gauge ν'} (e : g.digits = g'.digits) (j : Nat) : ∀ (fuel : Nat) (t : Tab) (s : ν) (s' : ν'),
    bare (g.bound j fuel t s) = bare (g'.bound j fuel t s') := by
  have allow : ∀ (op : M57Bits.Op) (s : ν) (s' : ν'), (g.allow op s = .error (.long op.need, s) ∧ g'.allow op s' = .error (.long op.need, s')) ∨ (g.allow op s = .ok (g.note op s) ∧ g'.allow op s' = .ok (g'.note op s')) := by
    intro op s s'
    unfold M57Bits.Gauge.allow
    rw [e]
    by_cases h : op.need ≤ g'.digits
    · rw [ite_eq_left h, ite_eq_left h]; exact .inr ⟨rfl, rfl⟩
    · rw [ite_eq_right h, ite_eq_right h]; exact .inl ⟨rfl, rfl⟩
  intro fuel
  induction fuel with
  | zero =>
    intro t s s'
    unfold M57Bits.Gauge.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => rfl
      | some q =>
        dsimp only
        rcases allow (.ratio t q) s s' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
        · rfl
        · dsimp only
          generalize t.eqns.foldl _ _ = leaves
          cases leaves <;> rfl
  | succ fuel ih =>
    intro t s s'
    unfold M57Bits.Gauge.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => rfl
      | some q =>
        dsimp only
        rcases allow (.ratio t q) s s' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
        · rfl
        · dsimp only
          generalize t.eqns.foldl _ _ = leaves
          cases leaves with
          | none => rfl
          | some p =>
            dsimp only
            rcases pivot_bare e t p q (g.note (.ratio t q) s) (g'.note (.ratio t q) s') with ⟨h, u, u', e1, e2⟩ | ⟨u, u', e1, e2⟩ <;> rw [e1, e2]
            · rfl
            · exact ih ..

theorem solve_bare {g : M76Loop.Meter ν} {g' : M76Loop.Meter ν'} (e : g.digits = g'.digits) (fuel : Nat) (t : Tab) (s : ν) (s' : ν') : bare (g.solve fuel t s) = bare (g'.solve fuel t s') := by
  unfold M76Loop.Meter.solve M76Loop.Meter.enter
  rw [e]
  by_cases h : M57Bits.Tab.size t ≤ g'.digits
  · rw [ite_eq_left h, ite_eq_left h]
    dsimp only
    have := settle_bare (g := g.toGauge) (g' := g'.toGauge) e fuel t (g.begin t s) (g'.begin t s')
    revert this
    generalize g.settle fuel t _ = x, g'.settle fuel t _ = x'
    rcases x with ⟨h, u⟩ | ⟨y, u⟩ <;> rcases x' with ⟨h', u'⟩ | ⟨y', u'⟩ <;> intro e <;> cases e <;> rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem bare_cases {η ν ν' α : Type} {x : Except (η × ν) (α × ν)} {x' : Except (η × ν') (α × ν')} (e : bare x = bare x') :
    (∃ h u u', x = .error (h, u) ∧ x' = .error (h, u')) ∨ ∃ y u u', x = .ok (y, u) ∧ x' = .ok (y, u') := by
  rcases x with ⟨h, u⟩ | ⟨y, u⟩ <;> rcases x' with ⟨h', u'⟩ | ⟨y', u'⟩ <;> cases e
  · exact .inl ⟨_, _, _, rfl, rfl⟩
  · exact .inr ⟨_, _, _, rfl, rfl⟩

variable {σ : Type} {E : Engine σ} {c : Inner} {w : Notes ν μ} {w' : Notes ν' μ'}

/-- The same stage, but for the notes. -/
def Twin (x : Option (Out n gs) × Nat × Kept σ ν μ) (x' : Option (Out n gs) × Nat × Kept σ ν' μ') : Prop := x.1 = x'.1 ∧ x.2.1 = x'.2.1 ∧ x.2.2.held = x'.2.2.held

theorem visit_bare (t : Tab) (a : Kept σ ν μ) (a' : Kept σ ν' μ') (h : a.held = a'.held) :
    ∃ o y y', visit n gs w t a = (o, y) ∧ visit n gs w' t a' = (o, y') ∧ y.held = y'.held := by
  unfold visit; cases t.corner n <;> exact ⟨_, _, _, rfl, rfl, h⟩

theorem add_bare {a : Kept σ ν μ} {a' : Kept σ ν' μ'} (h : a.held = a'.held) (p : M83Sums.Place) (ps : List (Int × Src)) (d : Row → Nat) :
    (a.add E n gs c w p ps d).held = (a'.add E n gs c w' p ps d).held := by rw [add_held, add_held, h]

theorem bounds_bare : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a : Kept σ ν μ) (a' : Kept σ ν' μ'), a.held = a'.held → Twin (bounds E n gs c w js fuel t a) (bounds E n gs c w' js fuel t a')
  | [], _, _, _, _, h => ⟨rfl, rfl, h⟩
  | j :: js, fuel, t, a, a', h => by
    unfold bounds
    dsimp only
    rcases bare_cases (bound_bare (g := (w.meter c).toGauge) (g' := (w'.meter c).toGauge) rfl j fuel t a.tables a'.tables) with ⟨_, _, _, e1, e2⟩ | ⟨⟨b, fuel'⟩, s, s', e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨rfl, rfl, h⟩
    · cases b with
      | spent => exact ⟨rfl, rfl, h⟩
      | unbounded u =>
        dsimp only
        obtain ⟨o, y, y', e1, e2, h⟩ := visit_bare (n := n) (gs := gs) (w := w) (w' := w') u { a with tables := s } { a' with tables := s' } h
        rw [e1, e2]
        cases o with
        | some => exact ⟨rfl, rfl, h⟩
        | none => exact bounds_bare js fuel' u y y' h
      | bounded u r =>
        dsimp only
        obtain ⟨o, y, y', e1, e2, h⟩ := visit_bare (n := n) (gs := gs) (w := w) (w' := w') u _ _ (add_bare (E := E) (n := n) (gs := gs) (c := c) (w := w) (w' := w')
          (a := note w (.terms (u.parts r)) { a with tables := s }) (a' := note w' (.terms (u.parts r)) { a' with tables := s' }) h (.bound j) (lowest (u.parts r)) fun row => (row.1.getD j 0).toNat)
        rw [e1, e2]
        cases o with
        | some => exact ⟨rfl, rfl, h⟩
        | none => exact bounds_bare js fuel' u y y' h

theorem sums_bare : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (a : Kept σ ν μ) (a' : Kept σ ν' μ'), a.held = a'.held → Twin (sums E n gs c w ds fuel t a) (sums E n gs c w' ds fuel t a')
  | [], _, _, _, _, h => ⟨rfl, rfl, h⟩
  | dir :: ds, fuel, t, a, a', h => by
    unfold sums
    dsimp only
    split
    · rcases bare_cases (bound_bare (g := (w.meter c).toGauge) (g' := (w'.meter c).toGauge) rfl n fuel { t with eqns := t.eqns ++ [objective n t dir] } (note w (.objective t dir) a).tables
          (note w' (.objective t dir) a').tables) with ⟨_, _, _, e1, e2⟩ | ⟨⟨b, fuel'⟩, s, s', e1, e2⟩ <;> rw [e1, e2]
      · exact ⟨rfl, rfl, h⟩
      · cases b with
        | spent => exact ⟨rfl, rfl, h⟩
        | unbounded u =>
          dsimp only
          obtain ⟨o, y, y', e1, e2, h⟩ := visit_bare (n := n) (gs := gs) (w := w) (w' := w') { u with eqns := u.eqns.filter (·.owner != .unknown n) }
            { note w (.objective t dir) a with tables := s } { note w' (.objective t dir) a' with tables := s' } h
          rw [e1, e2]
          cases o with
          | some => exact ⟨rfl, rfl, h⟩
          | none => exact sums_bare ds fuel' _ y y' h
        | bounded u r =>
          dsimp only
          obtain ⟨o, y, y', e1, e2, h⟩ := visit_bare (n := n) (gs := gs) (w := w) (w' := w') { u with eqns := u.eqns.filter (·.owner != .unknown n) } _ _
            (add_bare (E := E) (n := n) (gs := gs) (c := c) (w := w) (w' := w') (a := note w (.terms (u.parts r)) { note w (.objective t dir) a with tables := s })
              (a' := note w' (.terms (u.parts r)) { note w' (.objective t dir) a' with tables := s' }) h (.sum dir) (lowest (u.parts r)) M41Pair.common)
          rw [e1, e2]
          cases o with
          | some => exact ⟨rfl, rfl, h⟩
          | none => exact sums_bare ds fuel' _ y y' h
    · exact ⟨rfl, rfl, h⟩

/-- The same end, but for the notes. -/
structure Alike (e : End n gs σ ν μ) (e' : End n gs σ ν' μ') : Prop where
  way : e.way = e'.way
  rounds : e.rounds = e'.rounds
  pivots : e.pivots = e'.pivots
  divisors : e.divisors = e'.divisors
  left : e.left = e'.left
  enter : e.enter.held = e'.enter.held
  last : e.last.held = e'.last.held

theorem walk_bare (facts : List (Src × Row)) (allow : Nat) {a : Kept σ ν μ} {a' : Kept σ ν' μ'} (h : a.held = a'.held) :
    let x := M63Joined.walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) facts allow a
    let x' := M63Joined.walk (fun a : Kept σ ν' μ' => E.idle a.held.st) (Kept.cut E n gs c w') facts allow a'
    x.1.held = x'.1.held ∧ x.2 = x'.2 := by
  have h1 := walk_plain (E := E) (n := n) (gs := gs) (c := c) (w := w) facts allow a
  have h2 := walk_plain (E := E) (n := n) (gs := gs) (c := c) (w := w') facts allow a'
  rw [h] at h1
  have := h1.symm.trans h2
  exact ⟨congrArg (·.1) this, congrArg (·.2) this⟩

theorem rounds_bare : ∀ (k fuel allow : Nat) (left : Option M63Joined.Left) (a : Kept σ ν μ) (a' : Kept σ ν' μ'), a.held = a'.held →
    Alike (rounds E n gs c w k fuel allow left a) (rounds E n gs c w' k fuel allow left a')
  | 0, _, _, _, _, _, h => ⟨rfl, rfl, rfl, rfl, rfl, h, h⟩
  | k + 1, fuel, allow, left, ⟨z, s0, m⟩, ⟨z', s0', m'⟩, h => by
    cases (h : z = z')
    unfold rounds
    dsimp only
    rcases bare_cases (solve_bare (g := w.meter c) (g' := w'.meter c) rfl fuel (start n (E.facts z.st)) s0 s0') with ⟨_, _, _, e1, e2⟩ | ⟨⟨b, fuel'⟩, s, s', e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases b with
      | spent => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | clash => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | reached t =>
        dsimp only
        obtain ⟨o, y, y', e1, e2, h2⟩ := visit_bare (n := n) (gs := gs) (w := w) (w' := w') t ⟨z, s, m⟩ ⟨z, s', m'⟩ rfl
        rw [e1, e2]
        cases o with
        | some => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h2⟩
        | none =>
          dsimp only
          have h1 := bounds_bare (E := E) (n := n) (gs := gs) (c := c) (w := w) (w' := w') (List.range n) fuel' t y y' h2
          generalize bounds E n gs c w (List.range n) fuel' t y = x, bounds E n gs c w' (List.range n) fuel' t y' = x' at h1 ⊢
          obtain ⟨o, f, y⟩ := x
          obtain ⟨o', f', y'⟩ := x'
          obtain ⟨h1, h2, h3⟩ := h1
          cases (h1 : o = o'); cases (h2 : f = f')
          cases o with
          | some => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h3⟩
          | none =>
            dsimp only
            have h1 := sums_bare (E := E) (n := n) (gs := gs) (c := c) (w := w) (w' := w') E.dirs f t y y' h3
            generalize sums E n gs c w E.dirs f t y = x, sums E n gs c w' E.dirs f t y' = x' at h1 ⊢
            obtain ⟨o, f, y⟩ := x
            obtain ⟨o', f', y'⟩ := x'
            obtain ⟨h1, h2, h3⟩ := h1
            cases (h1 : o = o'); cases (h2 : f = f')
            cases o with
            | some => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h3⟩
            | none =>
              dsimp only
              obtain ⟨h1, h2⟩ := walk_bare (E := E) (n := n) (gs := gs) (c := c) (w := w) (w' := w') (E.facts z.st) allow h3
              generalize M63Joined.walk (fun a : Kept σ ν μ => E.idle a.held.st) _ _ _ y = x, M63Joined.walk (fun a : Kept σ ν' μ' => E.idle a.held.st) _ _ _ y' = x' at h1 h2 ⊢
              obtain ⟨y, z⟩ := x
              obtain ⟨y', z'⟩ := x'
              cases (h2 : z = z')
              rw [← h1]
              split
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1⟩
              · exact rounds_bare k _ _ _ y y' h1

end Bare

/-! ## The answer of the command's search -/

/-- The point that the finder returns, if it returns one. -/
def Found.points : Found n gs → List (List Nat)
  | .sums (.told (.whole (.replied r))) => point? r
  | _ => []

/-- The same of a half. -/
def Told.points : M92Joint.Told n gs → List (List Nat)
  | .closed (.said (.replied r)) => point? r
  | _ => []

/-- A contradiction's last sum and its check never give a point. -/
theorem told_points {σ ν μ : Type} (E : Engine σ) (c : Caps) (e : End n gs σ ν μ) : Told.points (e.told E c) = Way.points e.way := by
  unfold End.told
  generalize e.way = o
  cases o with
  | table => rfl
  | met m => cases m with
    | reply r => rfl
    | archive => rfl
    | clash parts =>
      show Told.points (.closed (M83Sums.finish _ _ _ (.clash parts))) = []
      unfold M83Sums.finish
      dsimp only
      split
      · split
        · show Told.points (.closed (M83Sums.acceptWithin n gs _ _)) = []
          unfold M83Sums.acceptWithin
          split <;> rfl
        · rfl
      · rfl

theorem no_answer {a : M92Joint.Told n gs} (h : a.answers = false) : Told.points a = [] := by
  cases a with
  | table => rfl
  | closed c => cases c with
    | wide => rfl
    | said f => cases f with
      | archive => rfl
      | replied r => cases r with
        | point => cases h
        | _ => rfl

theorem conclude_points {first second : Option M83Sums.Wide} {left : Option M63Joined.Left} (c : M83Sums.Closed n gs) : Found.points (.sums (M83Sums.conclude first second left c)) = Told.points (.closed c) := by
  cases c with
  | wide => rfl
  | said f => cases f with
    | archive => cases first <;> cases second <;> cases left <;> rfl
    | replied r => cases r <;> cases first <;> cases second <;> cases left <;> rfl

section Parts

variable {ν μ : Type}

theorem one_points (a : Part n gs M30Bound.State ν μ) : Found.points (one a) = Told.points a.told := by
  unfold one
  cases a.told with
  | closed c => exact conclude_points c
  | table => rfl

theorem two_points (a : Part n gs M30Bound.State ν μ) (b : Part n gs M51Retire.State ν μ) : Found.points (two a b) = Told.points b.told := by
  unfold two
  cases b.told with
  | table => cases a.told.halt <;> rfl
  | closed c =>
    cases a.told.halt with
    | none => exact conclude_points c
    | some h =>
      show Found.points (if c.answers = true then _ else _) = _
      by_cases hc : c.answers = true
      · rw [ite_eq_left hc]; exact conclude_points c
      · rw [ite_eq_right hc]; exact (no_answer (a := .closed c) (Bool.eq_false_iff.mpr hc)).symm

theorem told_bare {ν' μ' σ : Type} (E : Engine σ) (c : Caps) {e : End n gs σ ν μ} {e' : End n gs σ ν' μ'} (h : Alike e e') : e.told E c = e'.told E c := by
  unfold End.told; rw [h.way, h.enter]

end Parts

/-- **Of all corners that the command's search reaches, the whole ones are its answer**: it tries one point if it returns one, and otherwise none. So no whole corner is ever
passed by, whatever the limits are, if no fact is evicted. `run` is step M92's finder without notes, and `tried` reads the same search with notes. -/
theorem find_tried (hn : ∀ c ∈ gs, c.cs.length = n) (lim : Limits) (he : lim.evict = false) : tried n gs lim = Found.points (M92Joint.run n gs lim).found := by
  have a1 : Alike (firstPart n gs lim points () []).ending (firstPart n gs lim Notes.none () ()).ending := rounds_bare _ _ _ _ _ _ rfl
  have t1 : (firstPart n gs lim points () []).told = (firstPart n gs lim Notes.none () ()).told := told_bare _ _ a1
  have a2 : Alike (laterPart n gs lim points (firstPart n gs lim points () [])).ending (laterPart n gs lim Notes.none (firstPart n gs lim Notes.none () ())).ending := by
    unfold laterPart; dsimp only; rw [a1.pivots, a1.divisors]; exact rounds_bare _ _ _ _ _ _ rfl
  have t2 : (laterPart n gs lim points (firstPart n gs lim points () [])).told = (laterPart n gs lim Notes.none (firstPart n gs lim Notes.none () ())).told := told_bare _ _ a2
  have w1 : Told.points (firstPart n gs lim points () []).told = Way.points (firstPart n gs lim points () []).ending.way := told_points _ _ _
  have w2 : Told.points (laterPart n gs lim points (firstPart n gs lim points () [])).told = Way.points (laterPart n gs lim points (firstPart n gs lim points () [])).ending.way := told_points _ _ _
  unfold tried M92Joint.run M92Joint.find
  dsimp only
  rw [← t1]
  by_cases h : (firstPart n gs lim points () []).told.answers = true
  · rw [ite_eq_left h, ite_eq_left h]
    show (firstPart n gs lim points () []).ending.last.events = Found.points (one _)
    rw [one_points, ← t1, first_tried hn, w1]
  · rw [ite_eq_right h, ite_eq_right h]
    show (laterPart n gs lim points _).ending.last.events = Found.points (two _ _)
    rw [two_points, ← t2, later_tried hn lim he, first_tried hn, ← w1, no_answer (Bool.eq_false_iff.mpr h), List.append_nil, w2]

end Cleap.Bridge.M162Found
