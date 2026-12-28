import Cleap.Bridge.M34Split
import Cleap.Bridge.M108Support

/-!
# Cleap.Bridge.M148Short: by how much an input falls short, with a proof (step M148, an experiment)

doc/TASK-LEAN-AFTER-1147.md M148; doc/reports/REPORT-M148.md. A contradiction ends in a row like `7 ≤ 0`. The 7 isn't an amount of anything: with all multipliers doubled it is 14. **Here the inputs stay unknown in the
rows**, so a sum of guards ends in a statement about the inputs, such as `3 · need ≤ ben + cyn + budget`. It holds at every input with a result.

* `openRows`: the rows of the guards with a coefficient for each input, and any `Bound`s on inputs that are assumed. `open_sol`: every input with a result satisfies them.
* `law?`: the row that a derivation ends in, where all private unknowns cancel. `law_holds`: **what it says of the inputs holds wherever there is a result** and the assumed bounds hold.
* `claim?`: a row about one input as a bound with the coefficient one. The division is exact integer bound tightening. A row about several inputs gives no bound, since it may add hours to money.
* `shortfall?`: today's number against the bound. `shortfall_ok`: **every change that gives a result, and keeps to the assumed bounds, moves this input by at least so much.** That this is enough isn't claimed. `Reached` says
  it, and takes a result as its evidence.
* `carry`, `explain?`, `weighted?`: such a derivation from evidence of step M23 about today's numbers. Other inputs are assumed to be no better than today, only where that is needed. All is checked again, so nothing is
  claimed about `carry` itself.

Inputs and private unknowns are counted from 0, the innermost first, so input 0 is the last public one. `#logic_neg_find` uses the rows and `Bound` for an input that the user names (step M167A). No rule or table reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M148Short

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.AbsCases (unit)
open Cleap.Bridge.AbsRules (leadAtoms_holds Excl)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M98Source (Side)

/-! ## Bounds on inputs -/

/-- An input is at least a number, or at most. -/
structure Bound where
  input : Nat
  side : Side
  number : Int
  deriving DecidableEq, Repr

/-- The bound at the inputs `xs`. -/
def Bound.Holds (xs : List Nat) (b : Bound) : Prop := match b.side with
  | .atLeast => b.number ≤ (xs.getD b.input 0 : Nat)
  | .atMost => ((xs.getD b.input 0 : Nat) : Int) ≤ b.number

instance (xs : List Nat) (b : Bound) : Decidable (b.Holds xs) := by unfold Bound.Holds; split <;> infer_instance

/-- The bound as a row over `n` unknowns, where the inputs begin at position `m`. -/
def Bound.row (n m : Nat) (b : Bound) : Con := match b.side with
  | .atLeast => ⟨0, unit n (m + b.input) (-1), b.number⟩
  | .atMost => ⟨0, unit n (m + b.input) 1, -b.number⟩

theorem dot_unit_all : ∀ {n j : Nat} (l : Int) (y : List Nat), y.length = n → dot (unit n j l) y = l * (y.getD j 0 : Nat)
  | 0, _, l, [], _ => (Int.mul_zero l).symm
  | n + 1, 0, l, y, _ => M34Split.dot_unit l y (Nat.zero_lt_succ n)
  | n + 1, j + 1, l, x :: xs, h => by
    show 0 * (x : Int) + dot (unit n j l) xs = l * (xs.getD j 0 : Nat)
    rw [dot_unit_all l xs (Nat.succ.inj h), Int.zero_mul, Int.zero_add]

theorem getD_after (x z : List Nat) (i : Nat) : (x ++ z).getD (x.length + i) 0 = z.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

theorem Bound.row_holds {x z : List Nat} {b : Bound} (h : b.Holds z) : (b.row (x ++ z).length x.length).holds (x ++ z) = true := by
  unfold Bound.Holds at h
  unfold Bound.row Con.holds
  apply decide_eq_true
  split at h <;> dsimp only <;> rw [dot_unit_all _ _ rfl, getD_after] <;> omega

/-! ## The rows with the inputs left open -/

/-- The number of unknowns, the inputs included, and the guards' rows. -/
def openSystem {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Nat × List Con := system (numIx .nil) Γ.length e

/-- How many of them are private. -/
def privates {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Nat := (openSystem e).1 - Γ.length

/-- The guards' rows, and those of the assumed bounds. -/
def openRows {Γ : Ctx} {a : Ty} (e : Tm Γ a) (as : List Bound) : List Con := (openSystem e).2 ++ as.map (Bound.row (openSystem e).1 (privates e))

/-- The numbers of the inputs. -/
abbrev inputs {Γ : Ctx} (ρ : Env Γ) : List Nat := nums Γ.length ρ

theorem inputs_length : ∀ {Γ : Ctx} (ρ : Env Γ), (inputs ρ).length = Γ.length
  | _, .nil => rfl
  | _, .cons _ ρ => congrArg (· + 1) (inputs_length ρ)

theorem past_inputs : ∀ {Γ : Ctx} (ρ : Env Γ) (i : Nat), numIx ρ (Γ.length + i) = 0
  | [], .nil, _ => rfl
  | _ :: Γ, .cons _ ρ, i => by
    rw [List.length_cons, Nat.add_right_comm]
    exact past_inputs ρ i

/-- The inputs, seen as unknowns. -/
theorem all_under {Γ : Ctx} (ρ : Env Γ) : Under Γ.length ρ .nil := ⟨inputs_length ρ, past_inputs ρ⟩

theorem system_open : ∀ {n : Nat} {Δ : Ctx} {σ : Env Δ} {c : Ty} {e : Tm Δ c} {v : Val c}, Under n σ .nil → Total v → Derives σ e v →
    ∃ x : List Nat, (x ++ nums n σ).length = (system (numIx .nil) n e).1 ∧ Sol (system (numIx .nil) n e).2 (x ++ nums n σ) := by
  intro n Δ σ c e
  fun_induction system (numIx .nil) n e with
  | case1 n Δ c body ih =>
    intro v h hv hd
    obtain ⟨u, -, hd⟩ := Derives.let_iff.mp hd
    obtain ⟨x, hl, hs⟩ := ih (h.cons u) hv hd
    refine ⟨x ++ [u.num?.getD 0], ?_⟩
    rw [List.append_assoc]
    exact ⟨hl, hs⟩
  | case2 n Δ c e _ =>
    intro v h hv hd
    exact ⟨[], h.length, atomsCons_holds h (leadAtoms_holds hv hd)⟩

section Laws

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {as : List Bound} {D : Derivation}

/-- **Every input with a result satisfies the open rows**, together with some private numbers. -/
theorem open_sol (hv : Total v) (hd : Derives ρ e v) (ha : ∀ b ∈ as, b.Holds (inputs ρ)) :
    ∃ x : List Nat, x.length = privates e ∧ (x ++ inputs ρ).length = (openSystem e).1 ∧ Sol (openRows e as) (x ++ inputs ρ) := by
  obtain ⟨x, hl, hs⟩ := system_open (all_under ρ) hv hd
  have hx : x.length = privates e := by
    have : (x ++ inputs ρ).length = (openSystem e).1 := hl
    rw [List.length_append, inputs_length] at this
    unfold privates; omega
  refine ⟨x, hx, hl, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact hs c hc
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have := Bound.row_holds (x := x) (ha b hb)
    rwa [show (x ++ inputs ρ).length = (openSystem e).1 from hl, hx] at this

/-! ## What a derivation ends in -/

/-- Why no quantity is given. -/
inductive Withheld where
  /-- The evidence is refused. -/
  | refused (r : Refused)
  /-- A private unknown is left in the last row. -/
  | unknown (j : Nat) (coefficient : Int)
  /-- No input is left: the assumed bounds can't hold together with the guards. -/
  | noInput (constant : Int)
  /-- Several inputs are left, with these coefficients. Their units may differ. -/
  | several (coefficients : List (Nat × Int))
  /-- An assumed bound doesn't hold today. -/
  | assumed (b : Bound)
  /-- Today's number keeps to the bound, so nothing is missing. -/
  | kept (b : Bound)
  deriving DecidableEq, Repr

/-- The last row, once every line is checked. -/
def ending (n : Nat) (gs : List Con) (D : Derivation) : Except Refused M23Round.Row := match firstWrong n gs D.lines 0 D.lines with
  | some r => .error r
  | none => match find n gs D.lines D.lines.length D.last with
    | .error w => .error (.last w)
    | .ok r => .ok r

theorem ending_sound {n : Nat} {gs : List Con} {r : M23Round.Row} {y : List Nat} (h : ending n gs D = .ok r) (hy : Sol gs y) : Holds n y r := by
  unfold ending at h
  split at h
  · cases h
  · rename_i hl
    split at h
    · cases h
    · rename_i r' hr
      cases h
      exact find_sound hy (fun i l hi => lines_sound hy hl _ i l hi) _ _ hr

/-- The coefficients that aren't 0, with their positions. -/
def nonzero : List Int → Nat → List (Nat × Int)
  | [], _ => []
  | c :: cs, i => if c = 0 then nonzero cs (i + 1) else (i, c) :: nonzero cs (i + 1)

/-- **What the evidence says of the inputs**: `Σ c · x + k ≤ 0`, where every private unknown has gone. -/
def law? (e : Tm Γ a) (as : List Bound) (D : Derivation) : Except Withheld M23Round.Row := match ending (openSystem e).1 (openRows e as) D with
  | .error r => .error (.refused r)
  | .ok r => match nonzero (r.1.take (privates e)) 0 with
    | (j, c) :: _ => .error (.unknown j c)
    | [] => .ok (r.1.drop (privates e), r.2)

theorem dot_append : ∀ (x z : List Nat) (cs : List Int), dot cs (x ++ z) = dot (cs.take x.length) x + dot (cs.drop x.length) z
  | [], z, cs => by
    show dot cs z = dot [] [] + dot cs z
    exact (Int.zero_add _).symm
  | _ :: _, _, [] => rfl
  | x :: xs, z, c :: cs => by
    show c * (x : Int) + dot cs (xs ++ z) = (c * (x : Int) + dot (cs.take xs.length) xs) + dot (cs.drop xs.length) z
    rw [dot_append xs z cs]; omega

/-- The sum over the listed coefficients. -/
def over (xs : List Nat) (i : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (j, c) :: ps => c * (xs.getD (j - i) 0 : Nat) + over xs i ps

theorem over_succ {x : Nat} {xs : List Nat} {i : Nat} : ∀ {ps : List (Nat × Int)}, (∀ p ∈ ps, i < p.1) → over (x :: xs) i ps = over xs (i + 1) ps
  | [], _ => rfl
  | (j, c) :: ps, h => by
    have hj : i < j := h _ (.head _)
    unfold over
    rw [over_succ fun p hp => h p (.tail _ hp), show j - i = (j - (i + 1)) + 1 by omega]
    rfl

theorem nonzero_ge : ∀ {cs : List Int} {i : Nat}, ∀ p ∈ nonzero cs i, i ≤ p.1
  | [], _, _, h => nomatch h
  | c :: cs, i, p, h => by
    unfold nonzero at h
    split at h
    · exact Nat.le_of_succ_le (nonzero_ge p h)
    · cases h with
      | head => exact Nat.le_refl _
      | tail _ h => exact Nat.le_of_succ_le (nonzero_ge p h)

/-- The coefficients that are 0 make no difference. -/
theorem dot_nonzero : ∀ (cs : List Int) (xs : List Nat) (i : Nat), dot cs xs = over xs i (nonzero cs i)
  | [], _, _ => rfl
  | c :: cs, [], i => by
    have : ∀ ps : List (Nat × Int), over [] i ps = 0 := by
      intro ps
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        unfold over
        rw [ih]
        show p.2 * ((0 : Nat) : Int) + 0 = 0
        omega
    exact (this _).symm
  | c :: cs, x :: xs, i => by
    have ih := dot_nonzero cs xs (i + 1)
    show c * (x : Int) + dot cs xs = _
    unfold nonzero
    split
    · rename_i hc
      rw [over_succ fun p hp => nonzero_ge p hp, ← ih, hc]; omega
    · unfold over
      rw [over_succ fun p hp => nonzero_ge p hp, ← ih, Nat.sub_self]
      rfl

/-- **The law holds at every input with a result that keeps to the assumed bounds.** Without assumed bounds it holds wherever there is a result. -/
theorem law_holds {r : M23Round.Row} (h : law? e as D = .ok r) (hv : Total v) (hd : Derives ρ e v) (ha : ∀ b ∈ as, b.Holds (inputs ρ)) :
    dot r.1 (inputs ρ) + r.2 ≤ 0 := by
  unfold law? at h
  split at h
  · cases h
  · rename_i r' hr
    split at h
    · cases h
    · rename_i hz
      cases h
      obtain ⟨x, hx, -, hs⟩ := open_sol hv hd ha
      have := (ending_sound hr hs).2
      rw [dot_append, hx, dot_nonzero (r'.1.take _) x 0, hz] at this
      show dot (r'.1.drop _) (inputs ρ) + r'.2 ≤ 0
      have h0 : over x 0 [] = 0 := rfl
      omega

/-! ## One input: a bound with the coefficient one -/

/-- **A row about one input as a bound on it.** For the coefficient `c` the constant is divided by it, and tightened to the next whole number. -/
def claim? (r : M23Round.Row) : Except Withheld Bound := match nonzero r.1 0 with
  | [] => .error (.noInput r.2)
  | [(i, c)] => .ok (if c < 0 then ⟨i, .atLeast, ceil r.2 c.natAbs⟩ else ⟨i, .atMost, -ceil r.2 c.natAbs⟩)
  | ps => .error (.several ps)

theorem nonzero_ne : ∀ {cs : List Int} {i : Nat}, ∀ p ∈ nonzero cs i, p.2 ≠ 0
  | [], _, _, h => nomatch h
  | c :: cs, i, p, h => by
    unfold nonzero at h
    split at h
    · exact nonzero_ne p h
    · rename_i hc
      cases h with
      | head => exact hc
      | tail _ h => exact nonzero_ne p h

/-- **The bound says the same as the row.** -/
theorem claim_iff {r : M23Round.Row} {b : Bound} {xs : List Nat} (h : claim? r = .ok b) : b.Holds xs ↔ dot r.1 xs + r.2 ≤ 0 := by
  unfold claim? at h
  split at h
  · cases h
  · rename_i i c hn
    have hc : c ≠ 0 := nonzero_ne (cs := r.1) (i := 0) (i, c) (by rw [hn]; exact .head _)
    have hd : dot r.1 xs = c * (xs.getD i 0 : Nat) := by
      rw [dot_nonzero r.1 xs 0, hn]
      exact Int.add_zero _
    rw [hd]
    cases h
    split
    · rename_i hneg
      have := div_iff (d := c.natAbs) (Int.natAbs_pos.mpr hc) (-((xs.getD i 0 : Nat) : Int)) r.2
      rw [show ((c.natAbs : Nat) : Int) = -c from Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg), Int.neg_mul_neg] at this
      rw [this]
      show ceil r.2 c.natAbs ≤ ((xs.getD i 0 : Nat) : Int) ↔ _
      constructor <;> intro _ <;> omega
    · rename_i hpos
      have := div_iff (d := c.natAbs) (by omega) ((xs.getD i 0 : Nat) : Int) r.2
      rw [show ((c.natAbs : Nat) : Int) = c from Int.natAbs_of_nonneg (Int.not_lt.mp hpos)] at this
      rw [this]
      show ((xs.getD i 0 : Nat) : Int) ≤ -ceil r.2 c.natAbs ↔ _
      constructor <;> intro _ <;> omega
  · cases h

/-! ## Today's number against the bound -/

/-- How far `xs` is from the bound, in the unit of this input. -/
def Bound.missing (b : Bound) (xs : List Nat) : Nat := match b.side with
  | .atLeast => (b.number - (xs.getD b.input 0 : Nat)).toNat
  | .atMost => ((xs.getD b.input 0 : Nat) - b.number).toNat

/-- How far the input goes from `xs` to `zs`, in the bound's direction. -/
def Bound.moved (b : Bound) (xs zs : List Nat) : Int := match b.side with
  | .atLeast => (zs.getD b.input 0 : Nat) - (xs.getD b.input 0 : Nat)
  | .atMost => (xs.getD b.input 0 : Nat) - (zs.getD b.input 0 : Nat)

theorem Bound.missing_pos {b : Bound} {xs : List Nat} (h : ¬ b.Holds xs) : 0 < b.missing xs := by
  obtain ⟨i, side, k⟩ := b
  cases side <;> dsimp only [Bound.Holds, Bound.missing] at h ⊢ <;> omega

theorem Bound.missing_le {b : Bound} {xs zs : List Nat} (h : ¬ b.Holds xs) (hz : b.Holds zs) : (b.missing xs : Int) ≤ b.moved xs zs := by
  obtain ⟨i, side, k⟩ := b
  cases side <;> dsimp only [Bound.Holds, Bound.missing, Bound.moved] at h hz ⊢ <;> omega

structure Shortfall where
  /-- What has to hold for a result. -/
  bound : Bound
  /-- How much is missing today. -/
  amount : Nat
  deriving DecidableEq, Repr

/-- **By how much one input falls short today**, from a derivation over the open rows. -/
def shortfall? (ρ : Env Γ) (e : Tm Γ a) (as : List Bound) (D : Derivation) : Except Withheld Shortfall := match as.find? fun b => ¬ b.Holds (inputs ρ) with
  | some b => .error (.assumed b)
  | none => match law? e as D with
    | .error w => .error w
    | .ok r => match claim? r with
      | .error w => .error w
      | .ok b => if b.Holds (inputs ρ) then .error (.kept b) else .ok ⟨b, b.missing (inputs ρ)⟩

/-- **What a shortfall says.** Today there is no result, although the assumed bounds hold. Wherever they hold and there is a result, this input has moved by at least so much. -/
structure Needs (ρ : Env Γ) (e : Tm Γ a) (as : List Bound) (s : Shortfall) : Prop where
  none : Excl ρ e
  today : ∀ b ∈ as, b.Holds (inputs ρ)
  positive : 0 < s.amount
  /-- Wherever there is a result. -/
  bound : ∀ {ρ' : Env Γ} {v : Val a}, Total v → Derives ρ' e v → (∀ b ∈ as, b.Holds (inputs ρ')) → s.bound.Holds (inputs ρ')
  least : ∀ {ρ' : Env Γ} {v : Val a}, Total v → Derives ρ' e v → (∀ b ∈ as, b.Holds (inputs ρ')) → (s.amount : Int) ≤ s.bound.moved (inputs ρ) (inputs ρ')

theorem shortfall_ok {s : Shortfall} (h : shortfall? ρ e as D = .ok s) : Needs ρ e as s := by
  unfold shortfall? at h
  split at h
  · cases h
  · rename_i ha
    split at h
    · cases h
    · rename_i r hr
      split at h
      · cases h
      · rename_i b hb
        split at h
        · cases h
        · rename_i hn
          cases h
          have today : ∀ b ∈ as, b.Holds (inputs ρ) := fun b hb => by
            have := List.find?_eq_none.mp ha b hb
            simpa using this
          have bound : ∀ {ρ' : Env Γ} {v : Val a}, Total v → Derives ρ' e v → (∀ b ∈ as, b.Holds (inputs ρ')) → b.Holds (inputs ρ') :=
            fun hv hd h' => (claim_iff hb).mpr (law_holds hr hv hd h')
          refine ⟨fun v hv hd => hn (bound hv hd today), today, ?_, bound, fun hv hd h' => Bound.missing_le hn (bound hv hd h')⟩
          exact Bound.missing_pos hn

/-- **The least change is enough**, a claim of its own: some input keeps to the assumed bounds, has a result, and moves by no more. -/
def Reached (ρ : Env Γ) (e : Tm Γ a) (as : List Bound) (s : Shortfall) : Prop :=
  ∃ (ρ' : Env Γ) (v : Val a), Total v ∧ Derives ρ' e v ∧ (∀ b ∈ as, b.Holds (inputs ρ')) ∧ s.bound.moved (inputs ρ) (inputs ρ') = s.amount

/-! ## From evidence about today's numbers -/

/-- The lines so far, the new number of each old line, and the bounds that are assumed. -/
structure State where
  lines : List Line := []
  places : List Nat := []
  assumed : List Bound := []

section Carry

variable (e : Tm Γ a) (xs : List Nat) (free : Nat → Bool)

/-- The row of a source, or an empty one. The check refuses a line that uses it. -/
def State.row (s : State) (r : Rule) : M23Round.Row :=
  match derive (openSystem e).1 (find (openSystem e).1 (openRows e s.assumed) s.lines s.lines.length) r with
  | .ok r => r
  | .error _ => ([], 0)

def State.add (s : State) (r : Rule) : State := { s with lines := s.lines ++ [⟨r, s.row e r⟩] }

/-- Today's number for an input with the coefficient `c`: it is assumed not to be better, in the direction that removes the input. -/
def State.fix (s : State) : List (Nat × Int) → List (Int × Src) × State
  | [] => ([], s)
  | (i, c) :: ps =>
    let b : Bound := ⟨i, if 0 < c then .atLeast else .atMost, (xs.getD i 0 : Nat)⟩
    let j := s.assumed.idxOf b
    let s := if j < s.assumed.length then s else { s with assumed := s.assumed ++ [b] }
    let (qs, s) := s.fix ps
    ((c.natAbs, .row ((openSystem e).2.length + j)) :: qs, s)

/-- The inputs in a row that aren't free, where `d` doesn't divide the coefficient. For `d = 0` these are all. -/
def fixed (d : Nat) (r : M23Round.Row) : List (Nat × Int) := (nonzero (r.1.drop (privates e)) 0).filter fun p => !free p.1 && !decide (p.2 % (d : Int) = 0)

def State.src (s : State) : Src → Src
  | .line i => .line (s.places.getD i 0)
  | s => s

/-- One line. Before a division, inputs that stand in its way are fixed. -/
def State.step (s : State) (l : Line) : State := match l.how with
  | .sum ps => let t := s.add e (.sum (ps.map fun p => (p.1, s.src p.2))); { t with places := s.places ++ [s.lines.length] }
  | .div d of =>
    let of := s.src of
    let (qs, t) := s.fix e xs (fixed e free d (s.row e (.sum [(1, of)])))
    let t := t.add e (.sum ((1, of) :: qs))
    let t := t.add e (.div d (.line s.lines.length))
    { t with places := s.places ++ [s.lines.length + 1] }

/-- **The evidence over the open rows.** In the last row private unknowns with a positive coefficient are removed by `0 ≤ y`, and inputs that aren't free by today's numbers. -/
def carry (D : Derivation) : List Bound × Derivation :=
  let s := D.lines.foldl (State.step e xs free) {}
  let last := s.src D.last
  let r := s.row e (.sum [(1, last)])
  let (qs, t) := s.fix e xs (fixed e free 0 r)
  let t := t.add e (.sum ((1, last) :: ((nonzero (r.1.take (privates e)) 0).filter fun p => 0 < p.2).map (fun p => (p.2, .unknown p.1)) ++ qs))
  (t.assumed, ⟨t.lines, .line s.lines.length⟩)

end Carry

/-- **The weighted inequality behind the evidence**: with no input fixed, so it holds wherever there is a result. -/
def weighted? (ρ : Env Γ) (e : Tm Γ a) (D : Derivation) : Except Withheld M23Round.Row := match checkGuards ρ e D with
  | some r => .error (.refused r)
  | none => law? e [] (carry e (inputs ρ) (fun _ => true) D).2

/-- The amount for the input `i`, and the bounds on other inputs that it takes. The evidence about today's numbers is checked first. -/
def explain? (ρ : Env Γ) (e : Tm Γ a) (i : Nat) (D : Derivation) : Except Withheld (List Bound × Shortfall) := match checkGuards ρ e D with
  | some r => .error (.refused r)
  | none =>
    let c := carry e (inputs ρ) (· == i) D
    match shortfall? ρ e c.1 c.2 with
    | .error w => .error w
    | .ok s => .ok (c.1, s)

theorem weighted_holds {r : M23Round.Row} (h : weighted? ρ e D = .ok r) {ρ' : Env Γ} (hv : Total v) (hd : Derives ρ' e v) : dot r.1 (inputs ρ') + r.2 ≤ 0 := by
  unfold weighted? at h
  split at h
  · cases h
  · exact law_holds h hv hd nofun

theorem explain_ok {i : Nat} {s : Shortfall} (h : explain? ρ e i D = .ok (as, s)) : Needs ρ e as s := by
  unfold explain? at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · rename_i hs
      cases h
      exact shortfall_ok hs

end Laws

end Cleap.Bridge.M148Short
