import Cleap.Bridge.M198Seek

/-!
# Cleap.Bridge.M209Memo: a question that is asked again gets its first answer (step M209, an experiment)

doc/TASK-LEAN-AFTER-1570.md M209; doc/reports/REPORT-M209.md. `#logic_neg_find (changing := x)` goes over the alternatives a second time when a later one has brought a number. It then may ask one of them about a range that it was asked about before, and where that question stopped, the second one stops too (step M198, section 3).

* `Memo q lim`: the answers of one question with these limits, by their range. **The question and the limits are in the type.** `Question` has the alternative's rows, with the guard for a requested value, today's number and the direction. So an answer for another alternative, value,
  direction or limit can't be looked up: that doesn't compile. Within one memo the range is the key.
* `Memo.ask_same`: **a memo gives what the search would give**. It can't hold anything else, by `valid`. So one of Lean's own limits, or a stop with a smaller allowance, never gets in.
* `one_same`: an alternative's search with a memo is step M198's, with the same questions in its report.
* `seek`: over all alternatives, as `M198Seek.seek`. A memo lives as long as one direction of one request.

No command uses this.
-/

namespace Cleap.Bridge.M209Memo

open Lean Meta
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M167Seek (Question)
open Cleap.Bridge.M180Nearest
open Cleap.Bridge.M194Stops (Answer)
open Cleap.Bridge.M194Words (Stops)
open Cleap.Bridge.M198Seek (Asking Cause Walk Part Sought)

/-! ## The answers so far -/

/-- An answer with the range it is about. -/
abbrev Entry : Type := Option Nat × Except Stops Answer

/-- What `q` was asked with the limits `lim`, the last one first. -/
structure Memo (q : Question) (lim : Limits) where
  entries : List Entry
  valid : ∀ e ∈ entries, e.2 = M198Seek.ask q lim e.1

variable {q : Question} {lim : Limits}

def Memo.none : Memo q lim := ⟨[], nofun⟩

/-- The answer that is known already. -/
def Memo.find? (m : Memo q lim) (range : Option Nat) : Option (Except Stops Answer) := (m.entries.find? (·.1 = range)).map (·.2)

theorem Memo.find_valid (m : Memo q lim) {range : Option Nat} {r : Except Stops Answer} (h : m.find? range = some r) : r = M198Seek.ask q lim range := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hr : e.1 = range := of_decide_eq_true (p := e.1 = range) (List.find?_some (p := fun x : Entry => decide (x.1 = range)) he)
  exact hr ▸ m.valid e (List.mem_of_find?_eq_some he)

/-- One more true answer. -/
def Memo.add (m : Memo q lim) (range : Option Nat) (r : Except Stops Answer) (h : r = M198Seek.ask q lim range) : Memo q lim :=
  ⟨(range, r) :: m.entries, fun _ he => match List.mem_cons.mp he with
    | .inl e => e ▸ h
    | .inr he => m.valid _ he⟩

/-- **One question**: looked up, or searched and kept. -/
def Memo.ask (m : Memo q lim) (range : Option Nat) : Except Stops Answer × Memo q lim := match m.find? range with
  | some r => (r, m)
  | Option.none => let r := M198Seek.ask q lim range; (r, m.add range r rfl)

/-- **The answer is the search's**, whatever is in the memo. -/
theorem Memo.ask_same (m : Memo q lim) (range : Option Nat) : (m.ask range).1 = M198Seek.ask q lim range := by
  unfold Memo.ask
  split
  · rename_i h
    exact m.find_valid h
  · rfl

/-! ## One alternative -/

/-- `M198Seek.narrow`. -/
def narrow (first : Cause) : (fuel lo : Nat) → (hi : Option Nat) → (width : Nat) → Option Derivation → Option M167Seek.Plan → List Asking → Memo q lim → Walk × Memo q lim
  | 0, lo, _, _, D, plan, asked, m => (⟨asked, D.map (.upTo (q.at_ lo) · Option.none), plan, some .many⟩, m)
  | fuel + 1, lo, hi, width, D, plan, asked, m =>
    let next := lo + width - 1
    let out := D.map (M167Repair.Found.upTo (q.at_ lo) · Option.none)
    let go (d : Nat) := match m.ask (some d) with
      | (.ok (.no D), m) => narrow first fuel (d + 1) hi (2 * width) (some D) plan (⟨some d, .no⟩ :: asked) m
      | (.ok (.yes y), m) => let p := q.plan y; narrow first fuel lo (some p.distance) width D (some p) (⟨some d, .yes p.distance⟩ :: asked) m
      | (.error s, m) => (⟨⟨some d, .stopped s⟩ :: asked, out, plan, some (.asked (some d) s)⟩, m)
    match hi with
    | Option.none => if q.side = .atMost ∧ q.today ≤ lo + 1 then (⟨asked, out, plan, some first⟩, m) else go (if q.side = .atMost then min next (q.today - 1) else next)
    | some h => if h ≤ lo then (⟨asked, out, plan, Option.none⟩, m) else go (min next ((lo + h - 1) / 2))

/-- `M198Seek.one`. -/
def one (hi : Option Nat) (m : Memo q lim) : Walk × Memo q lim :=
  let range := hi.map (· - 1)
  match m.ask range with
  | (.ok (.no D), m) => (⟨[⟨range, .no⟩], some (match hi with | Option.none => .never D | some h => .upTo (q.at_ h) D Option.none), Option.none, Option.none⟩, m)
  | (.ok (.yes y), m) => let p := q.plan y; narrow .many 200 0 (some p.distance) 1 Option.none (some p) [⟨range, .yes p.distance⟩] m
  | (.error s, m) => narrow (.asked range s) 200 0 hi 1 Option.none Option.none [⟨range, .stopped s⟩] m

theorem narrow_same (first : Cause) : ∀ (fuel lo : Nat) (hi : Option Nat) (width : Nat) (D : Option Derivation) (plan : Option M167Seek.Plan) (asked : List Asking) (m : Memo q lim),
    (narrow first fuel lo hi width D plan asked m).1 = M198Seek.narrow q lim first fuel lo hi width D plan asked
  | 0, _, _, _, _, _, _, _ => rfl
  | fuel + 1, lo, hi, width, D, plan, asked, m => by
    have go (d : Nat) : (match m.ask (some d) with
        | (.ok (.no D), m) => narrow first fuel (d + 1) hi (2 * width) (some D) plan (⟨some d, .no⟩ :: asked) m
        | (.ok (.yes y), m) => narrow first fuel lo (some (q.plan y).distance) width D (some (q.plan y)) (⟨some d, .yes (q.plan y).distance⟩ :: asked) m
        | (.error s, m) => ((⟨⟨some d, .stopped s⟩ :: asked, D.map (M167Repair.Found.upTo (q.at_ lo) · Option.none), plan, some (.asked (some d) s)⟩ : Walk), m)).1 =
        (match M198Seek.ask q lim (some d) with
        | .ok (.no D) => M198Seek.narrow q lim first fuel (d + 1) hi (2 * width) (some D) plan (⟨some d, .no⟩ :: asked)
        | .ok (.yes y) => M198Seek.narrow q lim first fuel lo (some (q.plan y).distance) width D (some (q.plan y)) (⟨some d, .yes (q.plan y).distance⟩ :: asked)
        | .error s => ⟨⟨some d, .stopped s⟩ :: asked, D.map (M167Repair.Found.upTo (q.at_ lo) · Option.none), plan, some (.asked (some d) s)⟩) := by
      rw [← m.ask_same]
      obtain ⟨r, m'⟩ := m.ask (some d)
      cases r with
      | error s => rfl
      | ok a => cases a <;> exact narrow_same first fuel ..
    unfold narrow M198Seek.narrow
    cases hi with
    | none =>
      dsimp only
      split
      · rfl
      · exact go _
    | some h =>
      dsimp only
      split
      · rfl
      · exact go _

/-- **With a memo the search of one alternative is the same**: its questions, exclusion, plan and end, whatever was asked before. -/
theorem one_same (hi : Option Nat) (m : Memo q lim) : (one hi m).1 = M198Seek.one q lim hi := by
  unfold one M198Seek.one
  dsimp only
  rw [← m.ask_same]
  obtain ⟨r, m'⟩ := m.ask (hi.map (· - 1))
  cases r with
  | error s => exact narrow_same ..
  | ok a => cases a with
    | no D => rfl
    | yes y => exact narrow_same ..

/-! ## All of them -/

/-- An alternative that is read, with its own memo. A memo of another one doesn't fit in here. -/
structure Held (lim : Limits) where
  q : Question
  hi : Option Nat
  part : Part
  memo : Memo q lim

/-- `M198Seek.askPart`, with a memo. After one of Lean's limits nothing is asked, and nothing is kept. -/
def Held.ask {lim : Limits} (h : Held lim) (hi : Option Nat) : MetaM (Held lim × Option M167Seek.Plan) := do
  if ← M144Stops.over then return ({ h with hi }, Option.none)
  let (o, memo) ← IO.lazyPure fun _ => one hi h.memo
  return (⟨h.q, hi, ⟨o.asked ++ h.part.asked, o.out, o.why⟩, memo⟩, o.plan)

/-- `M198Seek.seek`, and how many searches were made. -/
def seek (qs : List (Option Question)) (lim : Limits) : MetaM (Sought × Nat) := do
  let mut held : Array (Option (Held lim)) := #[]
  let mut plan : Option Plan := Option.none
  let mut best : Option Nat := Option.none
  for (q, w) in qs.zipIdx do
    let some q := q
      | held := held.push Option.none
        continue
    let (h, p) ← Held.ask ⟨q, best, {}, .none⟩ best
    if let some p := p then
      best := some p.distance
      plan := some ⟨w, q.at_ p.distance, p.us⟩
    -- As in `M198Seek.seek`, what is kept is the number that is known after this alternative.
    held := held.push (some { h with hi := best })
  for w in List.range held.size do
    let some (some h) := held[w]? | continue
    if h.part.why.isSome ∧ best ≠ h.hi then
      let (h, p) ← h.ask best
      if let some p := p then
        best := some p.distance
        plan := some ⟨w, h.q.at_ p.distance, p.us⟩
      held := held.set! w (some { h with hi := best })
  return (⟨held.toList.map fun h => (h.map (·.part)).getD { why := some .unread }, plan⟩, (held.toList.map fun h => (h.map (·.memo.entries.length)).getD 0).sum)

end Cleap.Bridge.M209Memo
