import Cleap.Bridge.M142Edits

/-!
# Cleap.Bridge.M151Names: the names of the rows, read off a derivation that is still there (step M151, an experiment)

doc/TASK-LEAN-AFTER-1147.md M151; doc/reports/REPORT-M151.md. Step M142 keeps the names of the rows behind "no solution", and a derivation as soon as someone has asked for one. An edit can take the
names away and leave the derivation. The next one can take that as well, though names would have stayed. **Here the names are read off the derivation again**, so whoever has a derivation has names.
No rule of the library and no table reads this module.

* `Short.names`: **the rows of the derivation as names, with their places.** They have no solution by themselves. `serves_tighter`: the rows of the moment say as much as they do.
* `names_stay`: these names stay where the derivation stays without being worked out again.
* `Way`: whether the names are worked out at once or when they are wanted, and whether a first derivation gives them too. `Known`: what is known of a contradiction. There are always names, or an
  outcome that has them.
* `turn_forced`: **as long as nobody asks for a derivation, late and at once know the same**. `asks_nothing`: asking doesn't change what is known to have no solution, also if there is no derivation.
* `State.sound`, `State.finds`, `State.excl_term`: as in step M142.
-/

namespace Cleap.Bridge.M151Names

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (check divide ceil Derivation check_sound)
open Cleap.Bridge.M25Box (Row Holds rowsOf)
open Cleap.Bridge.M29Range (consOf consOf_holds value)
open Cleap.Bridge.M52Norm (norm common common_emod)
open Cleap.Bridge.M53Mixed (Outcome run)
open Cleap.Bridge.M78Compare (covers covers_iff Covers)
open Cleap.Bridge.M99Keep (Tighter fits fits_iff Kept)
open Cleap.Bridge.M114Keep (Good)
open Cleap.Bridge.M125Lazy (Edit Asked Unasked At at_put serves serves_self shows ask_turn)
open Cleap.Bridge.M142Edits (Short ofOutcome prove proveLate askNames now now_fits)

variable {n limit : Nat} {order : List Nat} {rows : List Row}

/-! ## Names from a derivation -/

theorem cAt_div (g : Int) : ∀ (cs : List Int) (i : Nat), cAt (cs.map (· / g)) i = cAt cs i / g
  | [], i => by cases i <;> exact (Int.zero_ediv g).symm
  | _ :: _, 0 => rfl
  | _ :: cs, i + 1 => cAt_div g cs i

/-- **A row with the same coefficients and a constant that isn't smaller serves**, also after its division by the common divisor. -/
theorem serves_tighter {r s : Row} (h : Tighter r s) : serves s r = true := by
  obtain ⟨h1, h2⟩ := h
  refine Bool.or_eq_true .. ▸ .inr (covers_iff.mpr ?_)
  unfold norm
  split
  · exact .inr ⟨1, 1, Nat.one_pos, M78Compare.fits_iff.mpr ⟨fun i => by rw [h1]; exact Int.le_refl _, Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg 1)⟩⟩
  · rename_i hg
    have hp := Nat.pos_of_ne_zero hg
    refine .inr ⟨common s.1, 1, Nat.one_pos, M78Compare.fits_iff.mpr ⟨fun i => ?_, ?_⟩⟩
    · show ((1 : Nat) : Int) * cAt r.1 i ≤ (common s.1 : Int) * cAt (s.1.map (· / (common s.1 : Int))) i
      rw [cAt_div, ← h1, show ((1 : Nat) : Int) * cAt s.1 i = cAt s.1 i from Int.one_mul _]
      by_cases h0 : cAt s.1 i = 0
      · rw [h0, Int.zero_ediv, Int.mul_zero]; exact Int.le_refl _
      · rw [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (common_emod (M52Norm.cAt_mem h0)))]; exact Int.le_refl _
    · have hc := (M23Round.div_iff hp (-ceil s.2 (common s.1)) s.2).mpr (by omega)
      rw [Int.mul_neg] at hc
      show ((1 : Nat) : Int) * r.2 ≤ (common s.1 : Int) * ceil s.2 (common s.1)
      rw [show ((1 : Nat) : Int) * r.2 = r.2 from Int.one_mul _]
      omega

/-- The rows of a derivation with their places. -/
def pairs (ps : List Nat) (cs : List Con) : List (Nat × Row) := ps.zip (cs.map fun c => (c.cs, c.k))

theorem pairs_rows : ∀ {ps : List Nat} {cs : List Con}, ps.length = cs.length → (pairs ps cs).map (·.2) = cs.map fun c => (c.cs, c.k)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg _ (pairs_rows (Nat.succ.inj h))

theorem pairs_at : ∀ {ps : List Nat} {cs : List Con} {p : Nat × Row}, p ∈ pairs ps cs → ∃ (i : Nat) (c : Con), ps[i]? = some p.1 ∧ cs[i]? = some c ∧ p.2 = (c.cs, c.k)
  | [], _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: ps, c :: cs, p, h => by
    rcases List.mem_cons.mp (show p ∈ _ :: pairs ps cs from h) with rfl | h
    · exact ⟨0, c, rfl, rfl, rfl⟩
    · obtain ⟨i, c, h1, h2, h3⟩ := pairs_at h
      exact ⟨i + 1, c, h1, h2, h3⟩

/-- **The names, read off a derivation**: the rows about which it was checked last. Those of the moment may say more. -/
def names (s : Short n rows) : Asked n rows where
  needed := pairs s.places s.kept.rows
  empty := fun z _ h => by
    rw [pairs_rows (fits_iff.mp s.there).1] at h
    exact check_sound s.kept.ok (y := z) fun c hc => decide_eq_true (h (c.cs, c.k) (List.mem_map.mpr ⟨c, hc, rfl⟩))
  served := fun p hp => by
    obtain ⟨i, c, h1, h2, h3⟩ := pairs_at hp
    obtain ⟨c', hc', ht⟩ := (fits_iff.mp s.there).2 i p.1 c h1 h2
    rw [M142Edits.cons_at] at hc'
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hc'
    exact ⟨r, hr, by rw [h3]; exact serves_tighter ht⟩

theorem names_places (s : Short n rows) : (names s).places = s.places := by
  have key : ∀ {ps : List Nat} {cs : List Con}, ps.length = cs.length → (pairs ps cs).map (·.1) = ps := by
    intro ps
    induction ps with
    | nil => exact fun _ => rfl
    | cons p ps ih => intro cs h; cases cs with
      | nil => cases h
      | cons c cs => exact congrArg (p :: ·) (ih (Nat.succ.inj h))
  exact key (fits_iff.mp s.there).1

/-- **Another row at a named place**: if it is as tight as the kept one, the names stay with the derivation. -/
theorem names_stay {s : Short n rows} {i : Nat} {r : Row} (h : fits s.places s.kept.rows (consOf (rows.set i r)) = true) : ((names s).turn (.put i r)).isSome = true := by
  refine (congrArg Option.isSome (dite_eq_left ?_) :)
  rintro p hp rfl
  obtain ⟨j, c, h1, h2, h3⟩ := pairs_at hp
  obtain ⟨c', hc', ht⟩ := (fits_iff.mp h).2 j p.1 c h1 h2
  obtain ⟨c₀, hc₀, -⟩ := (fits_iff.mp s.there).2 j p.1 c h1 h2
  rw [M142Edits.cons_at] at hc' hc₀
  obtain ⟨r₀, hr₀, -⟩ := Option.map_eq_some_iff.mp hc₀
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hr₀).1] at hc'
  cases hc'
  rw [h3]
  exact serves_tighter ht

/-! ## A derivation from an outcome that was kept -/

/-- **A derivation about the rows of an earlier run**, for those that are there now. The rows are compared, and if that isn't enough it is worked out again. -/
def onto {base : List Row} (s : Short n base) (rows : List Row) : Option (Short n rows) :=
  if h : fits s.places s.kept.rows (consOf rows) = true then some ⟨s.kept, s.places, h⟩
  else if hp : ∀ p ∈ s.places, p < (consOf rows).length then s.again rows hp else none

/-! ## What is kept -/

/-- How the names come. -/
structure Way where
  /-- They are worked out when an edit or a derivation wants them. Until then the outcome is kept. -/
  late : Bool
  /-- With a derivation from the first moment on, they are its rows. Otherwise they are the ones of step M109. -/
  shared : Bool
  deriving DecidableEq, Repr

/-- **What is known of a contradiction.** There is no derivation without names. -/
inductive Known (n : Nat) (rows : List Row) where
  | outcome (u : Unasked n rows)
  | names (a : Asked n rows)
  | both (a : Asked n rows) (s : Short n rows)

/-- The names, worked out if they aren't. -/
def Known.forced : Known n rows → Known n rows
  | .outcome u => .names u.ask
  | k => k

/-- **After an edit.** If only the derivation is left, the names are its rows. -/
def join : Option (Asked n rows) → Option (Short n rows) → Option (Known n rows)
  | some a, some s => some (.both a s)
  | none, some s => some (.both (names s) s)
  | some a, none => some (.names a)
  | none, none => none

def Known.turn (e : Edit) : Known n rows → Option (Known n (e.on rows))
  | .outcome u => match u.turn e with
    | some u => some (.outcome u)
    | none => (u.ask.turn e).map .names
  | .names a => (a.turn e).map .names
  | .both a s => join (a.turn e) (s.turn e)

/-- **Both stay as long as one of them does.** -/
theorem both_stays {a : Asked n rows} {s : Short n rows} {e : Edit} : ((Known.both a s).turn e).isSome = ((a.turn e).isSome || (s.turn e).isSome) := by
  show (join (a.turn e) (s.turn e)).isSome = _
  cases a.turn e <;> cases s.turn e <;> rfl

theorem Known.excl : ∀ (_ : Known n rows) (z : List Nat), z.length = n → ¬ Holds rows z
  | .outcome u => u.ask.excl
  | .names a => a.excl
  | .both a _ => a.excl

def Known.fromNames (limit : Nat) (order : List Nat) (a : Asked n rows) : Known n rows × Option (Good n rows) := match proveLate limit order a with
  | some s => (.both a s, some s.shown)
  | none => (.names a, none)

/-- **A derivation, if there is one.** Without one the contradiction is known as before. -/
def Known.ask (way : Way) (limit : Nat) (order : List Nat) : Known n rows → Known n rows × Option (Good n rows)
  | .outcome u => match (ofOutcome u.outcome).bind (onto · rows) with
    | some s => (.both (if way.shared then M151Names.names s else u.ask) s, some s.shown)
    | none => Known.fromNames limit order u.ask
  | .names a => Known.fromNames limit order a
  | .both a s => (.both a s, some s.shown)

inductive State (limit n : Nat) (order : List Nat) (rows : List Row) where
  | quiet (h : shows (run limit n order rows) = false)
  | known (k : Known n rows)

def State.gone : State limit n order rows → Bool
  | .quiet _ => false
  | .known _ => true

abbrev Reply (limit n : Nat) (order : List Nat) (rows : List Row) : Type := State limit n order rows × Option (Good n rows)

/-- **A run on all rows.** -/
def start (way : Way) (wanted : Bool) (limit n : Nat) (order : List Nat) (rows : List Row) : Reply limit n order rows :=
  let o := run limit n order rows
  if h : shows o = true then
    if wanted then match prove limit order o h with
      | some s => (.known (.both (if way.shared then names s else askNames o h) s), some s.shown)
      | none => (.known (.names (askNames o h)), none)
    else (.known (if way.late then .outcome ⟨o, h, fun _ r hr => ⟨r, hr, serves_self r⟩⟩ else .names (askNames o h)), none)
  else (.quiet (Bool.eq_false_iff.mpr h), none)

def turn (way : Way) (wanted : Bool) (e : Edit) : State limit n order rows → Reply limit n order (e.on rows)
  | .known k => match k.turn e with
    | some k => if wanted then let (k, d) := k.ask way limit order; (.known k, d) else (.known k, none)
    | none => start way wanted limit n order (e.on rows)
  | .quiet _ => start way wanted limit n order (e.on rows)

/-! ## What the reply says -/

/-- **"No solution" is true.** -/
theorem State.sound {st : State limit n order rows} (h : st.gone = true) (z : List Nat) (hl : z.length = n) : ¬ Holds rows z := by
  cases st with
  | quiet _ => cases h
  | known k => exact k.excl z hl

/-- **Nothing is missed that a new run finds.** -/
theorem State.finds (st : State limit n order rows) (h : shows (run limit n order rows) = true) : st.gone = true := by
  cases st with
  | quiet h' => rw [h] at h'; cases h'
  | known _ => rfl

theorem start_gone (way : Way) (wanted : Bool) : (start way wanted limit n order rows).1.gone = shows (run limit n order rows) := by
  unfold start
  dsimp only
  split
  · rename_i h
    rw [h]
    split
    · split <;> rfl
    · rfl
  · rename_i h; exact (Bool.eq_false_iff.mpr h).symm

/-- **To ask for a derivation changes nothing of what is known to have no solution**, whether there is one or not. -/
theorem asks_nothing (way : Way) (e : Edit) (st : State limit n order rows) : (turn way true e st).1.gone = (turn way false e st).1.gone := by
  cases st with
  | quiet _ => exact (start_gone way true).trans (start_gone way false).symm
  | known k =>
    unfold turn
    dsimp only
    split
    · rfl
    · exact (start_gone way true).trans (start_gone way false).symm

/-- With the names worked out. -/
def State.forced : State limit n order rows → State limit n order rows
  | .known k => .known k.forced
  | st => st

theorem forced_gone (st : State limit n order rows) : st.forced.gone = st.gone := by cases st <;> rfl

theorem known_forced (e : Edit) (k : Known n rows) : (k.turn e).map Known.forced = k.forced.turn e := by
  cases k with
  | outcome u =>
    unfold Known.turn Known.forced
    dsimp only
    cases h : u.turn e with
    | none => dsimp only; cases u.ask.turn e <;> rfl
    | some u' => dsimp only; rw [ask_turn h]; rfl
  | names a => unfold Known.turn Known.forced; dsimp only; cases a.turn e <;> rfl
  | both a s => unfold Known.turn Known.forced; dsimp only; cases a.turn e <;> cases s.turn e <;> rfl

theorem start_forced (shared : Bool) : (start ⟨true, shared⟩ false limit n order rows).1.forced = (start ⟨false, shared⟩ false limit n order rows).1 := by
  unfold start
  dsimp only
  split <;> rfl

/-- **As long as nobody asks for a derivation, late and at once know the same, with the same names**, after any edit. -/
theorem turn_forced (shared : Bool) (e : Edit) (st : State limit n order rows) :
    (turn ⟨true, shared⟩ false e st).1.forced = (turn ⟨false, shared⟩ false e st.forced).1 := by
  cases st with
  | quiet _ => exact start_forced shared
  | known k =>
    unfold State.forced turn
    dsimp only
    rw [← known_forced]
    cases k.turn e with
    | none => exact start_forced shared
    | some _ => rfl

section Request

open Cleap.Source (Ctx Ty Tm Env)
open Cleap.Bridge.SumFibre (numIx)

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **The term has no total value.** -/
theorem State.excl_term {st : State limit (system (numIx ρ) 0 e).1 order (rowsOf (system (numIx ρ) 0 e).2)} (h : st.gone = true) : Cleap.Bridge.AbsRules.Excl ρ e :=
  M89Stop.excl_of_rows (st.sound h)

end Request

end Cleap.Bridge.M151Names
