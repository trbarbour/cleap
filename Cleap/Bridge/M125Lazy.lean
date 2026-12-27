import Cleap.Bridge.M109Parents
import Cleap.Bridge.M78Compare

/-!
# Cleap.Bridge.M125Lazy: the guards behind "no solution", asked for only when an edit needs them (step M125, an experiment)

doc/TASK-LEAN-AFTER-976.md M125; doc/reports/REPORT-M125.md. Step M109 names the rows behind a contradiction of step M53. That costs time, and many contradictions are never asked about. Here
the outcome is kept as it is, and the names are worked out when an edit touches a row that may be one of them, or when someone wants an explanation. **No rule of the library and no table
reads this module.**

* `Edit`: one row more, one less, or another one in its place.
* `Unasked`: the outcome of an earlier run, whose rows are all still served. `Asked`: only the named rows, with their places now.
* `State.turn`: after an edit. `eager`: the same with the names worked out at once.
* `turn_forced`: **both ways know the same after every edit, and have the same names.** `State.sound`: "no solution" is true. `State.quiet` can only be said where step M53 finds nothing.
-/

namespace Cleap.Bridge.M125Lazy

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (value)
open Cleap.Bridge.M52Norm (norm norm_iff)
open Cleap.Bridge.M53Mixed (Outcome run)
open Cleap.Bridge.M78Compare (covers covers_iff covers_ok)
open Cleap.Bridge.M109Parents

variable {n limit : Nat} {order : List Nat} {rows base : List Row}

/-! ## Edits -/

inductive Edit where
  /-- One row more, at the end. -/
  | add (r : Row)
  /-- The row at this place goes, and the later ones move up. -/
  | drop (i : Nat)
  /-- Another row at this place. -/
  | put (i : Nat) (r : Row)
  deriving DecidableEq, Repr

def Edit.on : Edit → List Row → List Row
  | .add r, rows => rows ++ [r]
  | .drop i, rows => rows.eraseIdx i
  | .put i r, rows => rows.set i r

/-- The row `s` says at least what `r` says, by step M105's comparison. -/
def serves (s r : Row) : Bool := decide (s = r) || covers (norm s) r

theorem serves_self (r : Row) : serves r r = true := by unfold serves; rw [decide_eq_true rfl]; rfl

theorem serves_ok {s r : Row} (h : serves s r = true) (z : List Nat) (hz : value s z ≤ 0) : value r z ≤ 0 := by
  rcases Bool.or_eq_true .. ▸ h with h | h
  · exact of_decide_eq_true h ▸ hz
  · exact covers_ok (covers_iff.mp h) z ((norm_iff s z).mpr hz)

/-- At this place there is a row that serves. -/
def At (rows : List Row) (k : Nat) (r : Row) : Prop := ∃ s, rows[k]? = some s ∧ serves s r = true

/-! ### What an edit does to a place -/

/-- The place after a row before it went. -/
def moved (i k : Nat) : Nat := if i < k then k - 1 else k

theorem at_add {k : Nat} {r : Row} (h : At rows k r) (s : Row) : At (rows ++ [s]) k r :=
  let ⟨t, ht, hr⟩ := h
  ⟨t, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ht).1]; exact ht, hr⟩

theorem at_put {i k : Nat} {r s : Row} (h : At rows k r) (hs : k = i → serves s r = true) : At (rows.set i s) k r := by
  obtain ⟨t, ht, hr⟩ := h
  by_cases e : i = k
  · subst e
    exact ⟨s, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp ht).1], hs rfl⟩
  · exact ⟨t, by rw [List.getElem?_set_ne e]; exact ht, hr⟩

/-- `List.getElem?_eraseIdx` without the axiom of choice. -/
theorem erase_at : ∀ (rows : List Row) (i k : Nat), k ≠ i → (rows.eraseIdx i)[moved i k]? = rows[k]?
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, h => absurd rfl h
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: rows, i + 1, k + 1, h => by
    have ih := erase_at rows i k fun e => h (congrArg (· + 1) e)
    unfold moved at ih ⊢
    by_cases hk : i < k
    · rw [ite_eq_left (Nat.succ_lt_succ hk)]
      rw [ite_eq_left hk] at ih
      cases k with
      | zero => exact absurd hk (Nat.not_lt_zero _)
      | succ k => exact ih
    · rw [ite_eq_right fun h => hk (Nat.lt_of_succ_lt_succ h)]
      rw [ite_eq_right hk] at ih
      exact ih

theorem at_drop {i k : Nat} {r : Row} (h : At rows k r) (hk : k ≠ i) : At (rows.eraseIdx i) (moved i k) r :=
  let ⟨t, ht, hr⟩ := h
  ⟨t, (erase_at rows i k hk).trans ht, hr⟩

/-! ## The names -/

/-- **The named rows as they were, with their places now.** They have no solution, and each is served at its place. Nothing else of the search is kept. -/
structure Asked (n : Nat) (rows : List Row) where
  needed : List (Nat × Row)
  empty : ∀ z : List Nat, z.length = n → ¬ Holds (needed.map (·.2)) z
  served : ∀ p ∈ needed, At rows p.1 p.2

/-- The places of the named rows: the explanation. -/
def Asked.places (a : Asked n rows) : List Nat := a.needed.map (·.1)

theorem Asked.excl (a : Asked n rows) (z : List Nat) (hl : z.length = n) : ¬ Holds rows z := fun h => a.empty z hl fun r hr => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨s, hs, hr⟩ := a.served p hp
  exact serves_ok hr z (h s (List.mem_of_getElem? hs))

theorem Asked.ext {a b : Asked n rows} (h : a.needed = b.needed) : a = b := by
  cases a; cases b; cases h; rfl

/-- **An edit of named rows**: the evidence stays, or it is gone because a named row goes or no longer says enough. -/
def Asked.turn (a : Asked n rows) : (e : Edit) → Option (Asked n (e.on rows))
  | .add r => some ⟨a.needed, a.empty, fun p hp => at_add (a.served p hp) r⟩
  | .put i r => if h : ∀ p ∈ a.needed, p.1 = i → serves r p.2 = true then some ⟨a.needed, a.empty, fun p hp => at_put (a.served p hp) (h p hp)⟩ else none
  | .drop i => if h : ∀ p ∈ a.needed, p.1 ≠ i then some ⟨a.needed.map fun p => (moved i p.1, p.2), by rw [List.map_map]; exact a.empty, fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact at_drop (a.served p hp) (h p hp)⟩ else none

/-! ## The outcome as it is -/

/-- **Step M53 is left with a row that can't hold.** This looks at the last rows only, and names nothing. -/
def shows (o : Outcome n rows) : Bool := (firstRow o.out).isSome || match o.fin with
  | .residual _ _ l _ _ => (l.needs.findIdx? refused).isSome
  | _ => false

theorem shows_eq (o : Outcome n rows) : shows o = (support o).isSome := by
  unfold support
  split
  · rename_i h; show shows o = true; unfold shows; rw [h]; rfl
  · rename_i h
    unfold shows
    rw [h]
    split
    · rename_i hf
      rw [hf]
      split
      · rename_i e
        cases e
        split
        · rename_i h; show (List.findIdx? _ _).isSome = true; rw [h]; rfl
        · rename_i h; show (false || (List.findIdx? _ _).isSome) = _; rw [h]; rfl
      · rename_i e; exact (e _ _ _ _ _ rfl).elim
    · rename_i hf
      split
      · rename_i hf'; exact (hf _ _ _ _ _ hf').elim
      · rfl

/-- **An outcome of an earlier run**, for rows that are all still served at their places. There can be more rows after them. -/
structure Unasked (n : Nat) (rows : List Row) where
  {base : List Row}
  outcome : Outcome n base
  shown : shows outcome = true
  served : ∀ k r, base[k]? = some r → At rows k r

/-- Numbers of rows together with the rows. -/
def withRows (base : List Row) (ks : List Nat) : List (Nat × Row) := ks.filterMap fun k => (base[k]?).map (k, ·)

theorem withRows_chosen (base : List Row) : ∀ ks : List Nat, (withRows base ks).map (·.2) = chosen ks base
  | [] => rfl
  | k :: ks => by
    have ih := withRows_chosen base ks
    unfold withRows chosen at ih ⊢
    rw [List.filterMap_cons, List.filterMap_cons]
    cases base[k]? with
    | none => exact ih
    | some r => exact congrArg (r :: ·) ih

theorem mem_withRows {ks : List Nat} {p : Nat × Row} (h : p ∈ withRows base ks) : base[p.1]? = some p.2 := by
  obtain ⟨k, _, h⟩ := List.mem_filterMap.mp h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hr

/-- **The question**: the names are worked out, and the outcome can go. -/
def Unasked.ask (u : Unasked n rows) : Asked n rows :=
  let s := (support u.outcome).get (shows_eq u.outcome ▸ u.shown)
  ⟨withRows u.base s.named, by rw [withRows_chosen]; exact s.empty, fun p hp => u.served p.1 p.2 (mem_withRows hp)⟩

theorem Unasked.ask_mem (u : Unasked n rows) : ∀ p ∈ u.ask.needed, u.base[p.1]? = some p.2 := fun _ hp => mem_withRows hp

/-- **An edit that needs no names**: a row more, a row that says as much as the old one, or one that came after the run. -/
def Unasked.turn (u : Unasked n rows) : (e : Edit) → Option (Unasked n (e.on rows))
  | .add r => some ⟨u.outcome, u.shown, fun k s h => at_add (u.served k s h) r⟩
  | .put i r => if h : ∀ s ∈ u.base[i]?, serves r s = true then some ⟨u.outcome, u.shown, fun k s hk => at_put (u.served k s hk) fun e => h s (e ▸ hk)⟩ else none
  | .drop i => if h : u.base.length ≤ i then some ⟨u.outcome, u.shown, fun k s hk => by
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      have := at_drop (u.served k s hk) (i := i) (by omega)
      rwa [show moved i k = k from ite_eq_right (by omega)] at this⟩ else none

/-! ## A stream -/

/-- What is known of the rows. -/
inductive State (limit n : Nat) (order : List Nat) (rows : List Row) where
  /-- Step M53 finds no contradiction. -/
  | quiet (h : shows (run limit n order rows) = false)
  | unasked (u : Unasked n rows)
  | asked (a : Asked n rows)

/-- A run on all rows. -/
def State.start (limit n : Nat) (order : List Nat) (rows : List Row) : State limit n order rows :=
  let o := run limit n order rows
  if h : shows o = true then .unasked ⟨o, h, fun _ r hr => ⟨r, hr, serves_self r⟩⟩ else .quiet (Bool.eq_false_iff.mpr h)

/-- With the names, if there is a contradiction. -/
def State.forced : State limit n order rows → State limit n order rows
  | .unasked u => .asked u.ask
  | st => st

def ofAsked (e : Edit) : Option (Asked n (e.on rows)) → (fresh : Unit → State limit n order (e.on rows)) → State limit n order (e.on rows)
  | some a, _ => .asked a
  | none, fresh => fresh ()

/-- **After an edit.** The names are asked for only if the edit takes something from a row of the run. -/
def State.turn (e : Edit) : State limit n order rows → State limit n order (e.on rows)
  | .quiet _ => .start limit n order (e.on rows)
  | .asked a => ofAsked e (a.turn e) fun _ => .start limit n order (e.on rows)
  | .unasked u => match u.turn e with
    | some u => .unasked u
    | none => ofAsked e (u.ask.turn e) fun _ => .start limit n order (e.on rows)

/-- **The eager way**: the names are worked out after each run. -/
def eager (e : Edit) (st : State limit n order rows) : State limit n order (e.on rows) := (st.forced.turn e).forced

/-- **An explanation**: the places of the named rows, and the state that keeps them. -/
def State.explain (st : State limit n order rows) : State limit n order rows × Option (List Nat) := match st.forced with
  | .asked a => (.asked a, some a.places)
  | st => (st, none)

def State.gone : State limit n order rows → Bool
  | .quiet _ => false
  | _ => true

/-- **"No solution" is true.** -/
theorem State.sound {st : State limit n order rows} (h : st.gone = true) (z : List Nat) (hl : z.length = n) : ¬ Holds rows z := by
  cases st with
  | quiet _ => cases h
  | asked a => exact a.excl z hl
  | unasked u => exact u.ask.excl z hl

/-- **Nothing is missed that a new run finds**, whatever happened before. -/
theorem State.finds (st : State limit n order rows) (h : shows (run limit n order rows) = true) : st.gone = true := by
  cases st with
  | quiet h' => rw [h] at h'; cases h'
  | _ => rfl

theorem forced_gone (st : State limit n order rows) : st.forced.gone = st.gone := by cases st <;> rfl

theorem forced_forced (st : State limit n order rows) : st.forced.forced = st.forced := by cases st <;> rfl

/-- Where no names are needed, they would have stayed the same. -/
theorem ask_turn {u : Unasked n rows} {e : Edit} {u' : Unasked n (e.on rows)} (h : u.turn e = some u') : u.ask.turn e = some u'.ask := by
  cases e with
  | add r => cases h; rfl
  | put i r =>
    unfold Unasked.turn at h
    dsimp only at h
    split at h
    · rename_i hs
      cases h
      have ok : ∀ p ∈ u.ask.needed, p.1 = i → serves r p.2 = true := fun p hp e => hs p.2 (e ▸ u.ask_mem p hp)
      exact dite_eq_left ok
    · cases h
  | drop i =>
    unfold Unasked.turn at h
    dsimp only at h
    split at h
    · rename_i hs
      cases h
      have lt : ∀ p ∈ u.ask.needed, p.1 < i := fun p hp => Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (u.ask_mem p hp)).1 hs
      have ok : ∀ p ∈ u.ask.needed, p.1 ≠ i := fun p hp => Nat.ne_of_lt (lt p hp)
      refine (dite_eq_left ok).trans (congrArg some (Asked.ext ?_))
      show u.ask.needed.map _ = u.ask.needed
      refine (List.map_congr_left (g := id) fun p hp => ?_).trans (List.map_id _)
      exact Prod.ext (ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt (lt p hp)))) rfl
    · cases h

/-- **The lazy way knows what the eager one knows, with the same names**, after any edit. So asking later changes no reply and no explanation. -/
theorem turn_forced (e : Edit) (st : State limit n order rows) : (st.turn e).forced = eager e st := by
  cases st with
  | quiet _ => rfl
  | asked _ => rfl
  | unasked u =>
    unfold eager State.turn State.forced
    dsimp only
    cases h : u.turn e with
    | none => rfl
    | some u' => dsimp only; rw [ask_turn h]; rfl

/-- The states of a whole stream. -/
def through (step : {rows : List Row} → (e : Edit) → State limit n order rows → State limit n order (e.on rows)) :
    (es : List Edit) → {rows : List Row} → State limit n order rows → State limit n order (es.foldl (fun rows e => e.on rows) rows)
  | [], _, st => st
  | e :: es, _, st => through step es (step e st)

theorem eager_forced (e : Edit) (st : State limit n order rows) : eager e st.forced = eager e st := by unfold eager; rw [forced_forced]

/-- **The same for any stream of edits**, wherever one asks. -/
theorem through_forced : ∀ (es : List Edit) {rows : List Row} (st : State limit n order rows), (through State.turn es st).forced = through eager es st.forced
  | [], _, _ => rfl
  | e :: es, _, st => by
    show (through State.turn es (st.turn e)).forced = through eager es (eager e st.forced)
    rw [through_forced es (st.turn e), turn_forced, eager_forced]

/-- **Rows that only come or get stronger never ask.** -/
theorem never_asked {u : Unasked n rows} (r : Row) : (State.unasked (limit := limit) (order := order) u).turn (.add r) = .unasked ⟨u.outcome, u.shown, fun k s h => at_add (u.served k s h) r⟩ := rfl

/-! ## On the original term -/

section Request

open Cleap.Source (Ctx Ty Tm Env)
open Cleap.Bridge.SumFibre (numIx)

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **The term has no total value.** -/
theorem State.excl_term {st : State limit (system (numIx ρ) 0 e).1 order (rowsOf (system (numIx ρ) 0 e).2)} (h : st.gone = true) : Cleap.Bridge.AbsRules.Excl ρ e :=
  M89Stop.excl_of_rows (st.sound h)

end Request

end Cleap.Bridge.M125Lazy
