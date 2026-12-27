import Cleap.Bridge.M114Keep
import Cleap.Bridge.M125Lazy

/-!
# Cleap.Bridge.M142Edits: "no solution" through edits, with a derivation only when someone asks for it (step M142, an experiment)

doc/TASK-LEAN-AFTER-1033.md M142; doc/reports/REPORT-M142.md. Step M125 keeps the names of the rows behind a contradiction of step M53, by their places. Step M114 keeps a short derivation.
**Here one stream can keep either, both or nothing**, and after each edit a derivation may be asked for or not. No rule of the library and no table reads this module.

* `Short`: a derivation about a few rows, and at which places they are now. `Short.shown`: **the derivation for all rows of the moment**. Its type says that step M23's check accepts it, by step
  M99's proof, so nothing is checked again for it.
* `Short.turn`: after an edit. Only an edit of a named row costs anything. `turn_level`: where a row keeps its coefficients, the derivation is lost only if its end holds now.
* `ofOutcome`, `ofNames`: a derivation from an outcome of step M53, and from the names by a run on these rows alone.
* `Known`: names, a derivation, or both. `both_stays`: both stay as long as one of them does.
* `Keep`, `State`: the ways, and what is known of the rows of a moment. `State.sound`: "no solution" is true. `State.finds`: nothing is missed that a new run finds.
-/

namespace Cleap.Bridge.M142Edits

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding Holds
open Cleap.Bridge.M25Box (Holds rowsOf)
open Cleap.Bridge.M29Range (consOf consOf_holds)
open Cleap.Bridge.M53Mixed (Chain Outcome run)
open Cleap.Bridge.M89Stop (excl_of_rows)
open Cleap.Bridge.M99Keep (Kept fits fits_iff at_ replay carry_check keeps named_row)
open Cleap.Bridge.M109Parents (firstRow chosen)
open Cleap.Bridge.M88Plan
open Cleap.Bridge.M114Keep (Good Level verdict)
open Cleap.Bridge.M125Lazy (Edit Asked moved erase_at shows serves_self)

variable {n limit : Nat} {order : List Nat} {rows : List Row}

/-! ## A derivation about a few rows, and where they are -/

theorem cons_at (rows : List Row) (k : Nat) : (consOf rows)[k]? = (rows[k]?).map fun r => ⟨0, r.1, r.2⟩ := List.getElem?_map ..

/-- **A derivation about the rows that it names, and their places among the rows of the moment.** What stands there says at least as much. -/
structure Short (n : Nat) (rows : List Row) where
  kept : Kept n
  places : List Nat
  there : fits places kept.rows (consOf rows) = true

/-- **For all rows of the moment.** No check is needed for it. -/
def Short.shown (s : Short n rows) : Good n rows := ⟨replay n (consOf rows) (at_ s.places) s.kept.how, carry_check s.kept s.there⟩

theorem Short.excl (s : Short n rows) (z : List Nat) (_ : z.length = n) : ¬ Holds rows z := fun h => keeps s.kept s.there (consOf_holds.mpr h)

/-- Rows can have other places. -/
theorem fits_moved {rows' : List Row} {f : Nat → Nat} {ps : List Nat} {cs : List Con} (h : fits ps cs (consOf rows) = true) (hf : ∀ p ∈ ps, rows'[f p]? = rows[p]?) :
    fits (ps.map f) cs (consOf rows') = true := by
  obtain ⟨h1, h2⟩ := fits_iff.mp h
  refine fits_iff.mpr ⟨(List.length_map ..).trans h1, fun i j c hj hc => ?_⟩
  rw [List.getElem?_map] at hj
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hj
  obtain ⟨c', hc', ht⟩ := h2 i p c hp hc
  exact ⟨c', by rw [cons_at, hf p (List.mem_of_getElem? hp), ← cons_at]; exact hc', ht⟩

/-- The rows at these places, as they are now. -/
def now (ps : List Nat) (gs : List Con) : List Con := ps.map fun p => (gs[p]?).getD ⟨0, [], 0⟩

theorem now_fits {gs : List Con} {ps : List Nat} (h : ∀ p ∈ ps, p < gs.length) : fits ps (now ps gs) gs = true :=
  fits_iff.mpr ⟨(List.length_map ..).symm, fun i j c hj hc => by
    unfold now at hc
    rw [List.getElem?_map, hj] at hc
    have hg := List.getElem?_eq_getElem (h j (List.mem_of_getElem? hj))
    rw [Option.map_some, hg] at hc
    cases hc
    exact ⟨_, hg, .refl _⟩⟩

theorem fits_lt {ps : List Nat} {cs gs : List Con} (h : fits ps cs gs = true) : ∀ p ∈ ps, p < gs.length := fun p hp => by
  obtain ⟨h1, h2⟩ := fits_iff.mp h
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨c', hc', -⟩ := h2 i p _ (by rw [List.getElem?_eq_getElem hi, e]) (List.getElem?_eq_getElem (h1 ▸ hi))
  exact (List.getElem?_eq_some_iff.mp hc').1

/-- Where a chosen row stands. -/
theorem chosen_at {ps : List Nat} (h : ∀ p ∈ ps, p < rows.length) : ∀ q, q < ps.length → (chosen ps rows)[q]? = rows[at_ ps q]? := by
  induction ps with
  | nil => exact fun q hq => absurd hq (Nat.not_lt_zero _)
  | cons p ps ih =>
    obtain ⟨hp, hh⟩ := List.forall_mem_cons.mp h
    have e : chosen (p :: ps) rows = rows[p] :: chosen ps rows := by unfold chosen; rw [List.filterMap_cons, List.getElem?_eq_getElem hp]
    intro q hq
    rw [e]
    cases q with
    | zero => exact (List.getElem?_eq_getElem hp).symm
    | succ q => exact ih hh q (Nat.lt_of_succ_lt_succ hq)

theorem chosen_length : ∀ {ps : List Nat}, (chosen ps rows).length ≤ ps.length := List.length_filterMap_le ..

/-- **Only the named rows of an accepted derivation are kept.** -/
def Short.of (D : Derivation) (h : check n (consOf rows) D = none) : Short n rows :=
  ⟨Kept.narrow ⟨consOf rows, D, h⟩, distinct (named D), now_fits fun _ hp => named_row h (mem_distinct.mp hp)⟩

/-! ## An edit -/

theorem set_other {i p : Nat} {r : Row} (h : p ≠ i) : (rows.set i r)[p]? = rows[p]? := List.getElem?_set_ne (Ne.symm h)

/-- The derivation with other rows at its places, if the check accepts it. -/
def Short.again (s : Short n rows) (rows' : List Row) (hp : ∀ p ∈ s.places, p < (consOf rows').length) : Option (Short n rows') :=
  let cs := now s.places (consOf rows')
  let E := replay n cs id s.kept.how
  if h : check n cs E = none then some ⟨⟨cs, E, h⟩, s.places, now_fits hp⟩ else none

theorem set_lt (s : Short n rows) (i : Nat) (r : Row) : ∀ p ∈ s.places, p < (consOf (rows.set i r)).length := fun p hp => by
  have := fits_lt s.there p hp
  unfold consOf at this ⊢
  rwa [List.length_map, List.length_set, ← List.length_map]

/-- **After an edit.** Rows that aren't named may do anything. A named one that gets stronger changes nothing. One that is another now is put into the derivation, which is worked out again and
checked. If a named row goes, the derivation is lost. -/
def Short.turn (s : Short n rows) : (e : Edit) → Option (Short n (e.on rows))
  | .add r => some ⟨s.kept, s.places, by
      have := fits_moved (rows' := rows ++ [r]) (f := id) s.there fun p hp => List.getElem?_append_left (by
        have := fits_lt s.there p hp; unfold consOf at this; rwa [List.length_map] at this)
      rwa [List.map_id] at this⟩
  | .drop i => if h : i ∈ s.places then none else
      some ⟨s.kept, s.places.map (moved i), fits_moved s.there fun p hp => erase_at rows i p fun e => h (e ▸ hp)⟩
  | .put i r => if h : i ∈ s.places then
      if h : fits s.places s.kept.rows (consOf (rows.set i r)) = true then some ⟨s.kept, s.places, h⟩ else s.again (rows.set i r) (set_lt s i r)
    else some ⟨s.kept, s.places, by
      have := fits_moved (rows' := rows.set i r) (f := id) s.there fun p hp => set_other fun e => h (e ▸ hp)
      rwa [List.map_id] at this⟩

/-- **A row that isn't named can go or change**, and the derivation stays as it is. -/
theorem turn_other {s : Short n rows} {i : Nat} (h : i ∉ s.places) : (s.turn (.drop i)).isSome = true ∧ ∀ r, (s.turn (.put i r)).isSome = true :=
  ⟨(congrArg Option.isSome (dite_eq_right h) :), fun _ => (congrArg Option.isSome (dite_eq_right h) :)⟩

/-- **Where each named row still has its coefficients, only the end can be refused**, and only because it holds with every unknown 0. -/
theorem turn_level {s : Short n rows} {i : Nat} {r : Row} (h : s.turn (.put i r) = none)
    (hl : ∀ k ∈ named s.kept.how, Level s.kept.rows (now s.places (consOf (rows.set i r))) k k) :
    ∃ k ≤ 0, check n (now s.places (consOf (rows.set i r))) (replay n (now s.places (consOf (rows.set i r))) id s.kept.how) = some (.last (.holds k)) := by
  unfold Short.turn at h
  dsimp only at h
  split at h
  · by_cases hf : fits s.places s.kept.rows (consOf (rows.set i r)) = true
    · exact nomatch (dite_eq_left hf).symm.trans h
    · replace h := (dite_eq_right hf).symm.trans h
      unfold Short.again at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hc
        exact (verdict (f := id) s.kept.ok hl).resolve_left hc
  · cases h

/-! ## A derivation from step M53 -/

theorem rowsOf_cons (rows : List Row) : rows = rowsOf (consOf rows) := by
  unfold rowsOf consOf
  rw [List.map_map]
  exact (List.map_id rows).symm

theorem translate_rows {m : Nat} {out : List Row} {gs : List Con} (e : rows = rowsOf gs) (hn : ∀ g ∈ gs, g.cs.length = n) (c : Chain n rows m out) {D : Derivation}
    (h : check m (consOf out) D = none) : check n gs (translate true c D) = none := by
  subst e; exact translate_check hn c true h

/-- **The first of the last rows that can't hold**, written down for the original rows. Where the contradiction stands beside a condition on remainders, there is none. -/
def ofOutcome (o : Outcome n rows) : Option (Short n rows) := match firstRow o.out with
  | none => none
  | some k => if h : (∀ r ∈ rows, r.1.length = n) ∧ check o.m (consOf o.out) ⟨[], .row k⟩ = none then
      some (.of (translate true o.chain ⟨[], .row k⟩) (translate_rows (rowsOf_cons rows) (fun g hg => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg; exact h.1 r hr) o.chain h.2))
    else none

/-- A derivation about the rows at the places `ps` is one about all rows. -/
def Short.among {ps : List Nat} (s : Short n (chosen ps rows)) (h : ∀ p ∈ ps, p < rows.length) : Short n rows :=
  ⟨s.kept, s.places.map (at_ ps), fits_moved s.there fun q hq => by
    have hq := fits_lt s.there q hq
    unfold consOf at hq
    rw [List.length_map] at hq
    exact (chosen_at h q (Nat.lt_of_lt_of_le hq chosen_length)).symm⟩

/-- The names of an outcome that shows a contradiction, as step M125 has them. -/
def askNames (o : Outcome n rows) (h : shows o = true) : Asked n rows := (⟨o, h, fun _ r hr => ⟨r, hr, serves_self r⟩⟩ : M125Lazy.Unasked n rows).ask

theorem asked_lt (a : Asked n rows) : ∀ p ∈ a.places, p < rows.length := fun p hp => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨s, hs, -⟩ := a.served q hq
  exact (List.getElem?_eq_some_iff.mp hs).1

/-- **From the names**: step M53 on what stands at these places alone. It may find nothing, or a contradiction beside a condition on remainders. -/
def ofNames (limit : Nat) (order : List Nat) (a : Asked n rows) : Option (Short n rows) :=
  (ofOutcome (run limit n order (chosen a.places rows))).map (·.among (asked_lt a))

/-- From an outcome that is at hand. -/
def prove (limit : Nat) (order : List Nat) (o : Outcome n rows) (h : shows o = true) : Option (Short n rows) := match ofOutcome o with
  | some s => some s
  | none => ofNames limit order (askNames o h)

/-- From names alone, and if that fails, from a run on all rows. -/
def proveLate (limit : Nat) (order : List Nat) (a : Asked n rows) : Option (Short n rows) := match ofNames limit order a with
  | some s => some s
  | none => ofOutcome (run limit n order rows)

/-! ## What is kept -/

/-- **What is known of a contradiction**: the names, a derivation, or both. -/
inductive Known (n : Nat) (rows : List Row) where
  | names (a : Asked n rows)
  | how (s : Short n rows)
  | both (a : Asked n rows) (s : Short n rows)

def Known.of? : Option (Asked n rows) → Option (Short n rows) → Option (Known n rows)
  | some a, some s => some (.both a s)
  | some a, none => some (.names a)
  | none, some s => some (.how s)
  | none, none => none

def Known.turn (e : Edit) : Known n rows → Option (Known n (e.on rows))
  | .names a => Known.of? (a.turn e) none
  | .how s => Known.of? none (s.turn e)
  | .both a s => Known.of? (a.turn e) (s.turn e)

theorem Known.excl : ∀ (_ : Known n rows) (z : List Nat), z.length = n → ¬ Holds rows z
  | .names a => a.excl
  | .how s => s.excl
  | .both a _ => a.excl

/-- **Both stay as long as one of them does.** -/
theorem both_stays {a : Asked n rows} {s : Short n rows} {e : Edit} : ((Known.both a s).turn e).isSome = ((a.turn e).isSome || (s.turn e).isSome) := by
  show (Known.of? (a.turn e) (s.turn e)).isSome = _
  cases a.turn e <;> cases s.turn e <;> rfl

/-- **What is kept of a contradiction.** -/
inductive Keep where
  /-- Nothing. Step M53 runs after every edit. -/
  | fresh
  /-- The names. A derivation is worked out again each time. -/
  | names
  /-- A derivation, from the start. Only where there is none, the names. -/
  | how
  /-- The names, and a derivation as soon as someone has asked for one. -/
  | both
  deriving DecidableEq, Repr

/-- What is known of the rows of the moment. -/
inductive State (limit n : Nat) (order : List Nat) (rows : List Row) where
  /-- Step M53 finds no contradiction. -/
  | quiet (h : shows (run limit n order rows) = false)
  /-- There is one, and nothing is kept. -/
  | bare (excl : ∀ z : List Nat, z.length = n → ¬ Holds rows z)
  | known (k : Known n rows)

def State.gone : State limit n order rows → Bool
  | .quiet _ => false
  | _ => true

/-- A state, and a derivation for its rows if one was asked for and there is one. -/
abbrev Reply (limit n : Nat) (order : List Nat) (rows : List Row) : Type := State limit n order rows × Option (Good n rows)

/-- **A run on all rows.** `wanted` says if someone asks for a derivation now. Then the outcome is at hand. -/
def start (keep : Keep) (wanted : Bool) (limit n : Nat) (order : List Nat) (rows : List Row) : Reply limit n order rows :=
  let o := run limit n order rows
  if h : shows o = true then
    let made := if wanted || keep == .how then prove limit order o h else none
    let shown := if wanted then made.map (·.shown) else none
    match keep, made with
    | .fresh, _ => (.bare (askNames o h).excl, shown)
    | .how, some s => (.known (.how s), shown)
    | .both, some s => (.known (.both (askNames o h) s), shown)
    | _, _ => (.known (.names (askNames o h)), shown)
  else (.quiet (Bool.eq_false_iff.mpr h), none)

/-- **A derivation for what is known.** It is kept if that is the way. -/
def Known.ask (keep : Keep) (limit : Nat) (order : List Nat) : Known n rows → Known n rows × Option (Good n rows)
  | .how s => (.how s, some s.shown)
  | .both a s => (.both a s, some s.shown)
  | .names a => match proveLate limit order a with
    | none => (.names a, none)
    | some s => (match keep with
      | .how => .how s
      | .both => .both a s
      | _ => .names a, some s.shown)

/-- **After an edit.** -/
def turn (keep : Keep) (wanted : Bool) (e : Edit) : State limit n order rows → Reply limit n order (e.on rows)
  | .known k => match k.turn e with
    | some k => if wanted then let (k, d) := k.ask keep limit order; (.known k, d) else (.known k, none)
    | none => start keep wanted limit n order (e.on rows)
  | _ => start keep wanted limit n order (e.on rows)

/-- **"No solution" is true**, whatever is kept. -/
theorem State.sound {st : State limit n order rows} (h : st.gone = true) (z : List Nat) (hl : z.length = n) : ¬ Holds rows z := by
  cases st with
  | quiet _ => cases h
  | bare hx => exact hx z hl
  | known k => exact k.excl z hl

/-- **Nothing is missed that a new run finds**, whatever happened before. -/
theorem State.finds (st : State limit n order rows) (h : shows (run limit n order rows) = true) : st.gone = true := by
  cases st with
  | quiet h' => rw [h] at h'; cases h'
  | _ => rfl

/-- **With nothing kept the reply is step M53's**, after every edit. -/
theorem fresh_same {wanted : Bool} : (start .fresh wanted limit n order rows).1.gone = shows (run limit n order rows) := by
  unfold start
  dsimp only
  split
  · rename_i h; exact h.symm
  · rename_i h; exact (Bool.eq_false_iff.mpr h).symm

/-! ## On the original term -/

section Request

open Cleap.Source (Ctx Ty Tm Env)
open Cleap.Bridge.SumFibre (numIx)

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **The term has no total value.** -/
theorem State.excl_term {st : State limit (system (numIx ρ) 0 e).1 order (rowsOf (system (numIx ρ) 0 e).2)} (h : st.gone = true) : Cleap.Bridge.AbsRules.Excl ρ e :=
  M89Stop.excl_of_rows (st.sound h)

end Request

end Cleap.Bridge.M142Edits
