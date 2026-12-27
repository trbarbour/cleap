import Cleap.Bridge.REP113Programs

/-!
# Cleap.Bridge.REP122Tiles: all ways to cover what the start shows with ends after `x₂` (step REP122)

Brief REP122 of the work packages after #1147 (#1203); doc/DESIGN.md D24, D33, Q22. Where one piece ends at the start
and the other one goes on (`Cut`), the ends of the other one show together what the start shows. Each of these ends is
the end of a run of `x₂`, or knows both fields. So they cut a finite tree in finitely many ways, and a program can
list them.

* `look`: what a client sees of the two fields from a state.
* **`tiles`**: the ways to cut a tree into parts, with what is counted of the parts. `tiles_mem`: none is missing.
* `fits`: the numbers of ends that all know one value of `x₂`. `behind`: those of ends behind a part of `x₂`.
* **`Full`**, **`enough_full`**: if no such list has fewer ends for a value than `x₂` has runs, the ends are enough.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' : Pc}

/-! ## What a client sees -/

/-- What a client sees of the two fields from a state. -/
def look (W : World S) (s : S) : Tr (Bool × Bool) :=
  (W.ask false s).bind fun z => (W.ask true z.2).map fun w => (z.1, w.1)

def lastTwo : List Bool → Bool × Bool
  | [_, v, w] => (v, w)
  | _ => (false, false)

theorem rest_look (x : Bool × S) : (rest W x).map lastTwo = look W x.2 := by
  unfold rest look map
  rw [bind_bind, bind_bind]
  refine bind_congr fun z _ => ?_
  rw [bind_bind]
  exact bind_congr fun _ _ => rfl

theorem look_same {x : Bool × S} {D : Tr (Bool × S)} (c : rest W x = D.bind (rest W)) :
    look W x.2 = D.bind fun y => look W y.2 := by
  have := congrArg (Tr.map lastTwo) c
  rw [rest_look] at this
  exact this.trans ((bind_bind _ _ _).trans (bind_congr fun y _ => rest_look y))

theorem look_known {v w : Bool} (h : Kn W false v s) (h' : Kn W true w s) : look W s = .leaf (v, w) := by
  unfold look
  rw [show W.ask false s = _ from h]
  show (W.ask true s).map _ = _
  rw [show W.ask true s = _ from h']
  rfl

/-! ## Cutting a tree into parts -/

section Tiles

variable {β κ σ : Type}

/-- What is counted of the leaves of a tree, put together at its nodes. -/
def gather (join : Option Nat → σ → σ → σ) (cost : β → σ) : Tr β → σ
  | .leaf y => cost y
  | .node p l r => join p (gather join cost l) (gather join cost r)

/-- **All ways to cut a tree into parts.** `one t` lists what `t` can count as one part. -/
def tiles (one : Tr κ → List σ) (join : Option Nat → σ → σ → σ) : Tr κ → List σ
  | .leaf y => one (.leaf y)
  | .node p l r => one (.node p l r) ++
      (tiles one join l).flatMap fun a => (tiles one join r).map (join p a)

theorem tiles_one {one : Tr κ → List σ} {join : Option Nat → σ → σ → σ} {t : Tr κ} {a : σ} (h : a ∈ one t) :
    a ∈ tiles one join t := by
  cases t
  · exact h
  · exact List.mem_append_left _ h

/-- **No way is missing.** -/
theorem tiles_mem {one : Tr κ → List σ} {join : Option Nat → σ → σ → σ} {cost : β → σ} {view : β → Tr κ} :
    ∀ {D : Tr β}, (∀ y, D.Mem y → cost y ∈ one (view y)) → gather join cost D ∈ tiles one join (D.bind view)
  | .leaf y, h => tiles_one (h y rfl)
  | .node _ _ _, h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, tiles_mem fun y hy => h y (.inl hy),
      List.mem_map.mpr ⟨_, tiles_mem fun y hy => h y (.inr hy), rfl⟩⟩)

theorem gather_size : ∀ D : Tr β, gather (fun _ a b => a + b) (fun _ => 1) D = D.size
  | .leaf _ => rfl
  | .node _ l r => both₂ (· + ·) (gather_size l) (gather_size r)

end Tiles

/-! ## The ends of one value, and those behind a part of `x₂` -/

/-- What the runs of `x₂` with the value `v` leave. -/
def shown (W : World S) (v : Bool) : Tr (Bool × S) → List (Tr (Bool × Bool))
  | .leaf y => if y.1 = v then [look W y.2] else []
  | .node _ l r => shown W v l ++ shown W v r

theorem shown_mem {v : Bool} {y : Bool × S} (e : y.1 = v) : ∀ {t : Tr (Bool × S)}, t.Mem y → look W y.2 ∈ shown W v t
  | .leaf _, h => by cases h; unfold shown; rw [ite_eq_left e]; exact List.mem_singleton_self _
  | .node _ _ _, h => h.elim (fun h => List.mem_append_left _ (shown_mem e h))
      fun h => List.mem_append_right _ (shown_mem e h)

/-- `t` can be what one end shows that knows the value `v`, if `L` is what the runs with this value leave. -/
def fit (L : List (Tr (Bool × Bool))) (v : Bool) (t : Tr (Bool × Bool)) : List Nat :=
  if t ∈ L ∨ t = .leaf (false, v) ∨ t = .leaf (true, v) then [1] else []

/-- The numbers of ends that all know `v` and show together the tree. -/
def fits (L : List (Tr (Bool × Bool))) (v : Bool) : Tr (Bool × Bool) → List Nat := tiles (fit L v) fun _ a b => a + b

theorem past_look {v : Bool} {t : S} (p : Past W s t) (k : Kn W true v t) :
    look W t ∈ shown W v (W.ask true s) ∨ look W t = .leaf (false, v) ∨ look W t = .leaf (true, v) := by
  rcases p.2 with ⟨u, k'⟩ | ⟨y, hy, rfl⟩
  · rw [look_known k' k]
    cases u
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · exact .inl (shown_mem ((kn_of_mem hy).unique k) hy)

theorem fits_mem {v : Bool} {D : Tr (Bool × S)} (p : ∀ y, D.Mem y → Past W s y.2) (k : ∀ y, D.Mem y → Kn W true v y.2) :
    D.size ∈ fits (shown W v (W.ask true s)) v (D.bind fun y => look W y.2) := by
  rw [← gather_size]
  refine tiles_mem fun y hy => ?_
  unfold fit
  rw [ite_eq_left (past_look (p y hy) (k y hy))]
  exact List.mem_singleton_self 1

/-- `n` ends with the value `v`, counted by value. -/
def tally (v : Bool) (n : Nat) : Nat × Nat := cond v (0, n) (n, 0)
/-- The number for one value. -/
def pick (c : Nat × Nat) (w : Bool) : Nat := cond w c.2 c.1

/-- The numbers of ends for each value, behind the tree `t` of runs of `x₂`. -/
def behind (L : Bool → List (Tr (Bool × Bool))) : Tr (Bool × S) → Tr (Bool × Bool) → List (Nat × Nat)
  | .leaf y, u => (fits (L y.1) y.1 u).map (tally y.1)
  | .node _ a b, .node _ l r => (behind L a l).flatMap fun c => (behind L b r).map fun c' => (c.1 + c'.1, c.2 + c'.2)
  | .node _ _ _, .leaf _ => []

theorem tally_cnt {v : Bool} {D : Tr (Bool × S)} (k : ∀ y, D.Mem y → Kn W true v y.2) :
    tally v D.size = (D.sum (cnt W false), D.sum (cnt W true)) := by
  have a : D.sum (cnt W v) = D.size := sum_congr fun y hy => cnt_kn (k y hy)
  have b : D.sum (cnt W (!v)) = 0 := zero_sum fun y hy => cnt_other (k y hy) (by cases v <;> decide)
  cases v
  · exact Prod.ext a.symm b.symm
  · exact Prod.ext b.symm a.symm

theorem behind_mem {f : Bool × S → Tr (Bool × S)} : ∀ {t : Tr (Bool × S)}, (∀ z, (t.bind f).Mem z → Past W s z.2) →
    (∀ y, t.Mem y → ∀ z, (f y).Mem z → Kn W true y.1 z.2) →
    ((t.bind f).sum (cnt W false), (t.bind f).sum (cnt W true)) ∈
      behind (fun v => shown W v (W.ask true s)) t ((t.bind f).bind fun y => look W y.2)
  | .leaf y, p, k => by
    show ((f y).sum _, (f y).sum _) ∈ _
    rw [← tally_cnt (v := y.1) (k y rfl)]
    exact List.mem_map.mpr ⟨_, fits_mem p (k y rfl), rfl⟩
  | .node _ _ _, p, k => List.mem_flatMap.mpr ⟨_, behind_mem (fun z hz => p z (.inl hz)) fun y hy => k y (.inl hy),
      List.mem_map.mpr ⟨_, behind_mem (fun z hz => p z (.inr hz)) fun y hy => k y (.inr hy), rfl⟩⟩

/-- All parts of a tree, itself first. -/
def pieces {β : Type} : Tr β → List (Tr β)
  | .leaf y => [.leaf y]
  | .node p l r => .node p l r :: (pieces l ++ pieces r)

theorem pieces_mem {β : Type} {t : Tr β} : ∀ {u : Tr β}, In t u → t ∈ pieces u
  | .leaf _, h => List.mem_singleton.mpr h
  | .node _ _ _, h => by
    rcases h with rfl | h | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (pieces_mem h))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (pieces_mem h))

/-- **All numbers of ends, for each value, that a `Cut` can have.** -/
def endCounts (W : World S) (s : S) : List (Nat × Nat) :=
  let L := fun v => shown W v (W.ask true s)
  let u := look W s
  ((fits (L false) false u).map (tally false) ++ (fits (L true) true u).map (tally true)) ++
    (pieces (W.ask true s)).flatMap fun t => behind L t u

theorem cut_ends {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D) :
    (D.sum (cnt W false), D.sum (cnt W true)) ∈ endCounts W s := by
  have e : look W s = D.bind fun y => look W y.2 := c.start ▸ look_same c.rests
  unfold endCounts
  rw [e]
  rcases c.behind with ⟨v, k⟩ | ⟨t, f, i, rfl, k⟩
  · refine List.mem_append_left _ ?_
    rw [← tally_cnt k]
    have m := List.mem_map_of_mem (f := tally v) (fits_mem c.past k)
    cases v
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ m
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, pieces_mem i, behind_mem c.past k⟩)

/-- The number of runs of `x₂` with the value `w`. -/
def showing (W : World S) (s : S) (w : Bool) : Nat := (W.ask true s).sum fun t => cond (t.1 == w) 1 0

/-- **Two or more ends that show what the start shows are, for each value, at least as many as the runs of `x₂`.** A
program can check it, since only finitely many numbers come about. -/
def Full (W : World S) (s : S) : Prop :=
  ∀ c ∈ endCounts W s, 2 ≤ c.1 + c.2 → showing W s false ≤ c.1 ∧ showing W s true ≤ c.2
instance : Decidable (Full W s) := inferInstanceAs (Decidable (∀ _ ∈ _, _ → _))

theorem cnt_showing (b w : Bool) : cnt W w (b, s) = showing W s w := rfl

/-- **Then the ends are enough**, for any two pieces. -/
theorem enough_full (h : Full W s) : Enough W s R R' := by
  intro b D c w
  have n := cnt_two (W := W) (D := D) (fun y hy => (c.past y hy).1) false
  have a := h _ (cut_ends c) (by have := c.two; exact n ▸ this)
  rw [cnt_showing]
  cases w
  · exact a.1
  · exact a.2

end Cleap.Trace.Obs.FieldsEnv.Nine
