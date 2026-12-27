import Cleap.Bridge.M92Joint
import Cleap.Bridge.M95Reach
import Cleap.Bridge.M96Gate

/-!
# Cleap.Bridge.M113Guard: the simplex method with a guard that a caller chooses (step M113, an experiment)

doc/TASK-LEAN-AFTER-928.md M113; doc/reports/REPORT-M113.md. Steps M57, M76 and M92 ask for the length of each number before an operation. Here what is asked is an argument, so that a round can choose.

* `Guard`: what is asked at the start of a round, before a comparison of ratios, at a pivot, and before a sum's row is used.
* `metered`: the checks of steps M57, M76 and M92. **No number that an operation makes is above the limit.**
* `stored`: only a table that is kept is within the limit. The step to it is made first.
* `free`: nothing is asked. `free_settle`, `free_bound`: this is step M30's method.
* `Guard.settle`, `Guard.bound`: the method. `metered_settle`, `metered_bound`: with `metered` it is step M57's.
* `Below e P G G'`: on the tables that `P` allows, `G` does what `G'` does, or, where `e` holds, stops. `Below.settle`, `Below.bound`: then the whole method does too, and it ends with a table that `P` allows.

**Nothing here is trusted.** Of the commands only `#logic_neg_find` runs it (step LU4).
-/

namespace Cleap.Bridge.M113Guard

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M41Pair (Direction objective)
open Cleap.Bridge.M57Bits (Op Gauge longest numbers enters_ok leaves_pos)

variable {ν : Type}

/-- **What is asked, and when.** Each question can end the run, and what was noted so far is kept then. -/
structure Guard (ν : Type) where
  /-- Of the table that a round starts with. -/
  enter : Tab → ν → M76Loop.Run ν Unit
  /-- Before the ratios for a column are compared. -/
  ratio : Tab → Nat → ν → Except (M57Bits.Halt × ν) ν
  /-- A pivot, with what is asked before or after it. -/
  pivot : Tab → Eqn → Nat → ν → M57Bits.Run ν Tab
  /-- Of the row for a sum of unknowns. A number is its length, and a refusal. -/
  row : Eqn → Option Nat

/-! ## The method -/

/-- `Tab.settle`. -/
def Guard.settle (g : Guard ν) : Nat → Tab → ν → M57Bits.Run ν (Corner × Nat)
  | fuel, t, s =>
    let bad := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
      if 0 ≤ r.const then best else match best with
      | some b => if Src.before r.owner b.owner then some r else best
      | none => some r
    match bad with
    | none => .ok ((.reached t, fuel), s)
    | some r => match t.enters r (· < 0) with
      | none => .ok ((.clash t r, fuel), s)
      | some q => match fuel with
        | 0 => .ok ((.spent, 0), s)
        | fuel + 1 => match g.pivot t r q s with
          | .error e => .error e
          | .ok (t, s) => g.settle fuel t s

/-- `Tab.bound`. -/
def Guard.bound (g : Guard ν) (j : Nat) : Nat → Tab → ν → M57Bits.Run ν (Best × Nat)
  | fuel, t, s =>
    let owned : Option Eqn := t.eqns.find? (·.owner == .unknown j)
    let enters : Option Nat := match owned with
      | some r => t.enters r (· < 0)
      | none => t.columns.findIdx? (· == Src.unknown j)
    match enters, owned with
    | none, some r => .ok ((.bounded t r, fuel), s)
    | none, none => .ok ((.unbounded t, fuel), s)
    | some q, _ => match g.ratio t q s with
      | .error e => .error e
      | .ok s =>
        let leaves := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
          let x := r.entries.getD q 0
          if x ≤ 0 then best else match best with
          | none => some r
          | some b =>
            let y := b.entries.getD q 0
            if r.const * y < b.const * x || (r.const * y == b.const * x && Src.before r.owner b.owner) then some r else best
        match leaves, fuel with
        | none, _ => .ok ((.unbounded t, fuel), s)
        | some _, 0 => .ok ((.spent, 0), s)
        | some p, fuel + 1 => match g.pivot t p q s with
          | .error e => .error e
          | .ok (t, s) => g.bound j fuel t s

/-- From the table of a round to its corner. -/
def Guard.solve (g : Guard ν) (fuel : Nat) (t : Tab) (s : ν) : M76Loop.Run ν (Corner × Nat) :=
  match g.enter t s with
  | .error e => .error e
  | .ok (_, s) => M76Loop.lift (g.settle fuel t s)

/-! ## The guards -/

/-- **Nothing is asked.** What is done is still noted, and `m.digits` isn't used. -/
def free (m : M76Loop.Meter ν) : Guard ν where
  enter t s := .ok ((), m.begin t s)
  ratio t q s := .ok (m.note (.ratio t q) s)
  pivot t p q s := .ok (t.pivot p q, m.note (.pivot t p q) s)
  row _ := none

/-- **The checks of steps M57, M76 and M92**: the room for an operation is asked for before it. -/
def metered (m : M76Loop.Meter ν) : Guard ν where
  enter := m.enter
  ratio t q := m.allow (.ratio t q)
  pivot := m.pivot
  row z := let bits := longest (numbers z); if bits ≤ m.digits then none else some bits

/-- **Only what is kept is within the limit.** A pivot is made, and noted, before its result is looked at. The products for the ratios aren't kept, so nothing is asked there. -/
def stored (m : M76Loop.Meter ν) : Guard ν where
  enter := m.enter
  ratio t q s := .ok (m.note (.ratio t q) s)
  pivot t p q s :=
    if p.entries.getD q 0 = 0 then .error (.zero, s) else
    let s := m.note (.pivot t p q) s
    let u := t.pivot p q
    let bits := M57Bits.Tab.size u
    if bits ≤ m.digits then .ok (u, s) else .error (.long bits, s)
  row z := let bits := longest (numbers z); if bits ≤ m.digits then none else some bits

theorem free_settle (m : M76Loop.Meter ν) : ∀ (fuel : Nat) (t : Tab) (s : ν), ∃ s', (free m).settle fuel t s = .ok (t.settle fuel, s') := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s; unfold Guard.settle Tab.settle; dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨_, rfl⟩
    | some r => dsimp only; cases t.enters r (· < 0) <;> exact ⟨_, rfl⟩
  | succ fuel ih =>
    intro t s; unfold Guard.settle Tab.settle; dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨_, rfl⟩
    | some r =>
      dsimp only
      cases t.enters r (· < 0) with
      | none => exact ⟨_, rfl⟩
      | some q => exact ih _ _

theorem free_bound (m : M76Loop.Meter ν) (j : Nat) : ∀ (fuel : Nat) (t : Tab) (s : ν), ∃ s', (free m).bound j fuel t s = .ok (t.bound j fuel, s') := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s; unfold Guard.bound Tab.bound; dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨_, rfl⟩
      | some q => dsimp only [free]; generalize t.eqns.foldl _ _ = leaves; cases leaves <;> exact ⟨_, rfl⟩
  | succ fuel ih =>
    intro t s; unfold Guard.bound Tab.bound; dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨_, rfl⟩
      | some q =>
        dsimp only [free]; generalize t.eqns.foldl _ _ = leaves
        cases leaves with
        | none => exact ⟨_, rfl⟩
        | some p => exact ih _ _

theorem metered_settle (m : M76Loop.Meter ν) : ∀ (fuel : Nat) (t : Tab) (s : ν), (metered m).settle fuel t s = m.settle fuel t s := by
  intro fuel
  induction fuel with
  | zero => intro t s; unfold Guard.settle Gauge.settle; rfl
  | succ fuel ih =>
    intro t s; unfold Guard.settle Gauge.settle; dsimp only [metered]
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => rfl
    | some r =>
      dsimp only
      cases t.enters r (· < 0) with
      | none => rfl
      | some q =>
        dsimp only
        cases m.pivot t r q s with
        | error => rfl
        | ok x => exact ih _ _

theorem metered_bound (m : M76Loop.Meter ν) (j : Nat) : ∀ (fuel : Nat) (t : Tab) (s : ν), (metered m).bound j fuel t s = m.bound j fuel t s := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s; unfold Guard.bound Gauge.bound; dsimp only [metered]
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => rfl
      | some q =>
        dsimp only
        cases m.allow (.ratio t q) s with
        | error => rfl
        | ok s => dsimp only; generalize t.eqns.foldl _ _ = leaves; cases leaves <;> rfl
  | succ fuel ih =>
    intro t s; unfold Guard.bound Gauge.bound; dsimp only [metered]
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => rfl
      | some q =>
        dsimp only
        cases m.allow (.ratio t q) s with
        | error => rfl
        | ok s =>
          dsimp only
          generalize t.eqns.foldl _ _ = leaves
          cases leaves with
          | none => rfl
          | some p =>
            dsimp only
            cases m.pivot t p q s with
            | error => rfl
            | ok x => exact ih _ _

theorem metered_solve (m : M76Loop.Meter ν) (fuel : Nat) (t : Tab) (s : ν) : (metered m).solve fuel t s = m.solve fuel t s := by
  unfold Guard.solve M76Loop.Meter.solve
  show (match m.enter t s with | .error e => _ | .ok (_, s) => _) = _
  cases m.enter t s with
  | error => rfl
  | ok x => exact congrArg M76Loop.lift (metered_settle ..)

/-! ## Two guards -/

/-- `x` is `y`, and what it gives has `Q`. Or it is an error, where `e` allows that. -/
def Rel {ε α : Type} (e : Prop) (Q : α → Prop) (x y : Except ε α) : Prop := (e ∧ ∃ h, x = .error h) ∨ (x = y ∧ ∀ a, x = .ok a → Q a)

theorem Rel.error {ε α : Type} {e : Prop} {Q : α → Prop} {h : ε} : Rel e Q (.error h : Except ε α) (.error h) := .inr ⟨rfl, fun _ h => nomatch h⟩

theorem Rel.ok {ε α : Type} {e : Prop} {Q : α → Prop} {a : α} (h : Q a) : Rel (ε := ε) e Q (.ok a) (.ok a) := .inr ⟨rfl, fun _ k => by cases k; exact h⟩

/-- On the tables of `P` the guard `g` is `g'`, or stops where `e` holds. **`P` is kept by what `g` lets through.** -/
structure Below (e : Prop) (P : Tab → Prop) (g g' : Guard ν) : Prop where
  ratio : ∀ {t : Tab}, P t → ∀ (q : Nat) (s : ν), Rel e (fun _ => True) (g.ratio t q s) (g'.ratio t q s)
  pivot : ∀ {t : Tab}, P t → ∀ {p : Eqn}, p ∈ t.eqns → ∀ {q : Nat}, p.entries.getD q 0 ≠ 0 → ∀ s : ν, Rel e (fun x => P x.1) (g.pivot t p q s) (g'.pivot t p q s)

def OnCorner (P : Tab → Prop) : Corner → Prop
  | .clash t _ | .reached t => P t
  | .spent => True

def OnBest (P : Tab → Prop) : Best → Prop
  | .bounded t _ | .unbounded t => P t
  | .spent => True

variable {e : Prop} {P : Tab → Prop} {g g' : Guard ν}

theorem Below.settle (b : Below e P g g') : ∀ (fuel : Nat) (t : Tab) (s : ν), P t → Rel e (fun x => OnCorner P x.1.1) (g.settle fuel t s) (g'.settle fuel t s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s h; unfold Guard.settle; dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact .ok h
    | some r =>
      dsimp only
      cases t.enters r (· < 0) with
      | none => exact .ok h
      | some q => exact .ok trivial
  | succ fuel ih =>
    intro t s h; unfold Guard.settle; dsimp only
    generalize e1 : t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact .ok h
    | some r =>
      have hr : r ∈ t.eqns := by
        refine M87Run.picked (fun b r a h => ?_) e1
        split at h
        · exact .inl h
        · split at h
          · split at h
            · cases h; exact .inr rfl
            · exact .inl h
          · cases h; exact .inr rfl
      dsimp only
      cases e2 : t.enters r (· < 0) with
      | none => exact .ok h
      | some q =>
        have nz : r.entries.getD q 0 ≠ 0 := by have := of_decide_eq_true (enters_ok e2); omega
        dsimp only
        rcases b.pivot h hr nz s with ⟨he, k, hk⟩ | ⟨hk, hP⟩
        · rw [hk]; exact .inl ⟨he, k, rfl⟩
        · rw [← hk]
          cases hx : g.pivot t r q s with
          | error => exact .error
          | ok x => exact ih _ _ (hP x hx)

theorem Below.bound (b : Below e P g g') (j : Nat) : ∀ (fuel : Nat) (t : Tab) (s : ν), P t → Rel e (fun x => OnBest P x.1.1) (g.bound j fuel t s) (g'.bound j fuel t s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s h; unfold Guard.bound; dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact .ok h
      | some q =>
        dsimp only
        rcases b.ratio h q s with ⟨he, k, hk⟩ | ⟨hk, -⟩
        · rw [hk]; exact .inl ⟨he, k, rfl⟩
        · rw [← hk]
          cases g.ratio t q s with
          | error => exact .error
          | ok s =>
            dsimp only
            generalize t.eqns.foldl _ _ = leaves
            cases leaves with
            | none => exact .ok h
            | some p => exact .ok trivial
  | succ fuel ih =>
    intro t s h; unfold Guard.bound; dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact .ok h
      | some q =>
        dsimp only
        rcases b.ratio h q s with ⟨he, k, hk⟩ | ⟨hk, -⟩
        · rw [hk]; exact .inl ⟨he, k, rfl⟩
        · rw [← hk]
          cases g.ratio t q s with
          | error => exact .error
          | ok s =>
            dsimp only
            generalize e1 : t.eqns.foldl _ _ = leaves
            cases leaves with
            | none => exact .ok h
            | some p =>
              have nz := leaves_pos (q := q) (fun b r => by cases b <;> rfl) e1
              have hp : p ∈ t.eqns := by
                refine M87Run.picked (fun b r a h => ?_) e1
                split at h
                · exact .inl h
                · split at h
                  · cases h; exact .inr rfl
                  · split at h
                    · cases h; exact .inr rfl
                    · exact .inl h
              dsimp only
              rcases b.pivot h hp nz s with ⟨he, k, hk⟩ | ⟨hk, hP⟩
              · rw [hk]; exact .inl ⟨he, k, rfl⟩
              · rw [← hk]
                cases hx : g.pivot t p q s with
                | error => exact .error
                | ok x => exact ih _ _ (hP x hx)

/-! ## What is noted -/

/-- What a guard notes has `I`, and what it lets through has `P`. -/
structure Notes (I : ν → Prop) (P : Tab → Prop) (g : Guard ν) : Prop where
  enter : ∀ (t : Tab) {s : ν}, I s → match g.enter t s with | .ok (_, s) => I s ∧ P t | .error (_, s) => I s
  ratio : ∀ {t : Tab}, P t → ∀ (q : Nat) {s : ν}, I s → match g.ratio t q s with | .ok s => I s | .error (_, s) => I s
  pivot : ∀ {t : Tab}, P t → ∀ {p : Eqn}, p ∈ t.eqns → ∀ (q : Nat) {s : ν}, I s → match g.pivot t p q s with | .ok (u, s) => I s ∧ P u | .error (_, s) => I s

theorem Notes.settle {I : ν → Prop} (b : Notes I P g) : ∀ (fuel : Nat) (t : Tab) {s : ν}, P t → I s →
    match g.settle fuel t s with | .ok (x, s) => I s ∧ OnCorner P x.1 | .error (_, s) => I s := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s h hs; unfold Guard.settle; dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨hs, h⟩
    | some r =>
      dsimp only
      cases t.enters r (· < 0) with
      | none => exact ⟨hs, h⟩
      | some q => exact ⟨hs, trivial⟩
  | succ fuel ih =>
    intro t s h hs; unfold Guard.settle; dsimp only
    generalize e1 : t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨hs, h⟩
    | some r =>
      have hr : r ∈ t.eqns := by
        refine M87Run.picked (fun b r a h => ?_) e1
        split at h
        · exact .inl h
        · split at h
          · split at h
            · cases h; exact .inr rfl
            · exact .inl h
          · cases h; exact .inr rfl
      dsimp only
      cases t.enters r (· < 0) with
      | none => exact ⟨hs, h⟩
      | some q =>
        dsimp only
        have := b.pivot h hr q hs
        cases hx : g.pivot t r q s with
        | error => rw [hx] at this; exact this
        | ok x => rw [hx] at this; exact ih _ this.2 this.1

theorem Notes.bound {I : ν → Prop} (b : Notes I P g) (j : Nat) : ∀ (fuel : Nat) (t : Tab) {s : ν}, P t → I s →
    match g.bound j fuel t s with | .ok (x, s) => I s ∧ OnBest P x.1 | .error (_, s) => I s := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s h hs; unfold Guard.bound; dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨hs, h⟩
      | some q =>
        dsimp only
        have := b.ratio h q hs
        cases hx : g.ratio t q s with
        | error => rw [hx] at this; exact this
        | ok s =>
          rw [hx] at this
          dsimp only
          generalize t.eqns.foldl _ _ = leaves
          cases leaves with
          | none => exact ⟨this, h⟩
          | some p => exact ⟨this, trivial⟩
  | succ fuel ih =>
    intro t s h hs; unfold Guard.bound; dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨hs, h⟩
      | some q =>
        dsimp only
        have := b.ratio h q hs
        cases hx : g.ratio t q s with
        | error => rw [hx] at this; exact this
        | ok s =>
          rw [hx] at this
          dsimp only
          generalize e1 : t.eqns.foldl _ _ = leaves
          cases leaves with
          | none => exact ⟨this, h⟩
          | some p =>
            have hp : p ∈ t.eqns := by
              refine M87Run.picked (fun b r a h => ?_) e1
              split at h
              · exact .inl h
              · split at h
                · cases h; exact .inr rfl
                · split at h
                  · cases h; exact .inr rfl
                  · exact .inl h
            dsimp only
            have := b.pivot h hp q this
            cases hx : g.pivot t p q s with
            | error => rw [hx] at this; exact this
            | ok x => rw [hx] at this; exact ih _ this.2 this.1

end Cleap.Bridge.M113Guard
