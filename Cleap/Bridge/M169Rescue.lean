import Cleap.Bridge.M160Replay

/-!
# Cleap.Bridge.M169Rescue: evidence that is worked out only where it would be lost (step M169, an experiment)

doc/TASK-LEAN-AFTER-1258.md M169; doc/reports/REPORT-M169.md. Step M160 keeps names until someone asks and a derivation afterwards. When a row gets weaker, the names go at once, and a derivation goes if the check doesn't
accept it for the new row. **Here another derivation is worked out at that point, from the few rows that were named**, and tried on the new row. No rule of the library and no table reads this module.

* `anew`: the search on some rows that serve, and the derivation if it shows a contradiction. `anew_names`: on the rows of `Names` it always does.
* **`rescue`**: a row gets weaker and nothing is left. A derivation about the old named rows, then one about the same rows as they stood just before the edit, each with the new row in its place.
* `When`: never (step M160's `kept`), before a new run on all rows, or only if that shows nothing.
* `always`, `asks_nothing`, `State.finds`, `State.sound`, `State.excl_term`: as in step M160. **`knows_more`: from the same state nothing is lost that step M160 keeps or finds.**
* `Once`: no memory at all, a run each time, and the derivation that step M160's `evidence` reads off it. `once_always`: there is one for every contradiction.
-/

namespace Cleap.Bridge.M169Rescue

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box (Row)
open Cleap.Bridge.M53Mixed (run)
open Cleap.Bridge.M114Keep (Good)
open Cleap.Bridge.M125Lazy (Edit At shows)
open Cleap.Bridge.M160Replay

variable {n limit : Nat} {order : List Nat} {rows : List Row}

/-- **The search on some rows that serve**, and the derivation if it shows a contradiction. -/
def anew (limit : Nat) (order : List Nat) (ps : List (Nat × Row)) (h : ∀ p ∈ ps, p.2.1.length = n ∧ At rows p.1 p.2) : Option (Proof n rows) :=
  let o := run limit n order (ps.map (·.2))
  if hs : shows o = true then
    some (.of (evidence o (fun r hr => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; exact (h p hp).1) hs) (fun k => (ps[k]?).getD (0, ([], 0))) fun k r hr => by
      rw [List.getElem?_map] at hr
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hr
      rw [hp]
      exact ⟨rfl, h p (List.mem_of_getElem? hp)⟩)
  else none

/-- **On the rows of names there is always a derivation.** -/
theorem anew_names (a : Names limit n order rows) : (anew limit order a.needed fun p hp => ⟨a.wide p hp, a.served p hp⟩).isSome = true := by
  unfold anew
  dsimp only
  rw [dite_eq_left a.finds]
  rfl

/-- The old rows behind what is known. -/
def support : State limit n order rows → List (Nat × Row)
  | .quiet _ => []
  | .names a => a.needed
  | .proof p => p.needed

theorem support_ok (st : State limit n order rows) : ∀ p ∈ support st, p.2.1.length = n ∧ At rows p.1 p.2 := fun p hp => by
  cases st with
  | quiet _ => cases hp
  | names a => exact ⟨a.wide p hp, a.served p hp⟩
  | proof d => exact ⟨d.wide p hp, d.served p hp⟩

/-- **What can still be made of the old evidence when a row gets weaker.** If a named row goes, that is nothing. -/
def rescue (st : State limit n order rows) (hw : Wide n rows) : (e : Edit) → Wide n (e.on rows) → Option (Proof n (e.on rows))
  | .put i r, hw' => match st with
    | .quiet _ => none
    | st =>
      have ok := support_ok st
      match (anew limit order (support st) ok).bind (·.renew i r hw') with
      | some p => some p
      | none => (anew limit order ((support st).map (current rows)) (current_ok hw fun p hp => by
          obtain ⟨-, s, hs, -⟩ := ok p hp
          exact (List.getElem?_eq_some_iff.mp hs).1)).bind (·.renew i r hw')
  | _, _ => none

/-- When the old evidence is tried again. -/
inductive When where
  | never
  /-- Before the new run on all rows, which it can save. -/
  | before
  /-- Only if the new run shows nothing. -/
  | after
  deriving DecidableEq, Repr

/-- What is said with a derivation at hand. -/
def reply (wanted : Bool) (p : Proof n rows) (hw : Wide n rows) : Reply limit n order rows := (.proof p, if wanted then some (p.shown hw) else none)

/-- **After an edit where nothing stays.** -/
def lost (w : When) (wanted : Bool) (e : Edit) (hw : Wide n rows) (hw' : Wide n (e.on rows)) (st : State limit n order rows) : Reply limit n order (e.on rows) := match w with
  | .never => start .kept wanted limit n order (e.on rows) hw'
  | .before => match rescue st hw e hw' with
    | some p => reply wanted p hw'
    | none => start .kept wanted limit n order (e.on rows) hw'
  | .after =>
    let x := start .kept wanted limit n order (e.on rows) hw'
    if x.1.gone then x else match rescue st hw e hw' with
      | some p => reply wanted p hw'
      | none => x

/-- **After an edit.** -/
def turn (w : When) (wanted : Bool) (e : Edit) (hw : Wide n rows) (hw' : Wide n (e.on rows)) (st : State limit n order rows) : Reply limit n order (e.on rows) := match st.turn e hw' with
  | some st => if wanted then st.ask .kept hw' else (st, none)
  | none => lost w wanted e hw hw' st

/-! ## What the reply says -/

theorem turn_never (wanted : Bool) (e : Edit) (hw : Wide n rows) (hw' : Wide n (e.on rows)) (st : State limit n order rows) : turn .never wanted e hw hw' st = M160Replay.turn .kept wanted e hw' st := rfl

theorem lost_shows (w : When) (e : Edit) (hw : Wide n rows) (hw' : Wide n (e.on rows)) (st : State limit n order rows) : (lost w true e hw hw' st).2.isSome = (lost w true e hw hw' st).1.gone := by
  have h := start_shows (limit := limit) (order := order) .kept hw'
  cases w with
  | never => exact h
  | before =>
    unfold lost
    dsimp only
    split
    · rfl
    · exact h
  | after =>
    unfold lost
    dsimp only
    split
    · exact h
    · split
      · rfl
      · exact h

/-- **Whoever asks and is told that there is no solution gets a derivation**, whenever the old evidence is tried. -/
theorem always (w : When) (e : Edit) (hw : Wide n rows) (hw' : Wide n (e.on rows)) (st : State limit n order rows) : (turn w true e hw hw' st).2.isSome = (turn w true e hw hw' st).1.gone := by
  unfold turn
  split
  · rename_i st' _; exact (st'.ask_shows .kept hw').1.trans (st'.ask_shows .kept hw').2.symm
  · exact lost_shows w e hw hw' st

theorem lost_asks (w : When) (e : Edit) (hw : Wide n rows) (hw' : Wide n (e.on rows)) (st : State limit n order rows) : (lost w true e hw hw' st).1.gone = (lost w false e hw hw' st).1.gone := by
  have h : (start .kept true limit n order (e.on rows) hw').1.gone = (start .kept false limit n order (e.on rows) hw').1.gone := (start_gone .kept true hw').trans (start_gone .kept false hw').symm
  cases w with
  | never => exact h
  | before =>
    unfold lost
    dsimp only
    split
    · rfl
    · exact h
  | after =>
    unfold lost
    dsimp only
    rw [h]
    split
    · exact h
    · split
      · rfl
      · exact h

/-- **To ask changes nothing of what is known at that moment.** -/
theorem asks_nothing (w : When) (e : Edit) (hw : Wide n rows) (hw' : Wide n (e.on rows)) (st : State limit n order rows) : (turn w true e hw hw' st).1.gone = (turn w false e hw hw' st).1.gone := by
  unfold turn
  split
  · rename_i st' _; exact (st'.ask_shows .kept hw').2
  · exact lost_asks w e hw hw' st

/-- **From the same state, whatever step M160 still knows or finds is known here too.** Over a stream the states can part, so this doesn't compare two streams. -/
theorem knows_more (w : When) (wanted : Bool) (e : Edit) (hw : Wide n rows) (hw' : Wide n (e.on rows)) (st : State limit n order rows) (h : (M160Replay.turn .kept wanted e hw' st).1.gone = true) :
    (turn w wanted e hw hw' st).1.gone = true := by
  unfold M160Replay.turn at h
  unfold turn
  split
  · rename_i st' hs; rw [hs] at h; exact h
  · rename_i hs
    rw [hs] at h
    dsimp only at h
    cases w with
    | never => exact h
    | before =>
      unfold lost
      dsimp only
      split
      · rfl
      · exact h
    | after =>
      unfold lost
      dsimp only
      rw [ite_eq_left h]
      exact h

/-! ## No memory -/

/-- What one run says, and nothing else. -/
def Once (limit n : Nat) (order : List Nat) (rows : List Row) : Type := { b : Bool // b = shows (run limit n order rows) }

/-- **One run, and its derivation if someone asks.** -/
def once (wanted : Bool) (limit n : Nat) (order : List Nat) (rows : List Row) (hw : Wide n rows) : Once limit n order rows × Option (Good n rows) :=
  let o := run limit n order rows
  if h : shows o = true then (⟨true, h.symm⟩, if wanted then some (evidence o hw h) else none) else (⟨false, (Bool.eq_false_iff.mpr h).symm⟩, none)

/-- **Each contradiction that one run shows has a derivation.** -/
theorem once_always (hw : Wide n rows) : (once true limit n order rows hw).2.isSome = shows (run limit n order rows) := by
  unfold once
  dsimp only
  split
  · rename_i h; exact h.symm
  · rename_i h; exact (Bool.eq_false_iff.mpr h).symm

end Cleap.Bridge.M169Rescue
