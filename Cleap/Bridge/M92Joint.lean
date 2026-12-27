import Cleap.Bridge.M76Loop
import Cleap.Bridge.M83Sums

/-!
# Cleap.Bridge.M92Joint: one finder with a limit before each stage (step M92, an experiment)

doc/TASK-LEAN-AFTER-811.md M92; doc/reports/REPORT-M92.md. Step M76 checks the tables of step M30's search, and step M83 the sums of step M63's. Here both are in one
search. `Cleap/Bridge/M92Stages.lean` says how long the numbers get at each stage.

* `Caps`: three limits, in bits: for the tables, for the sums of the rounds, and for the last sum of a derivation.
* `Kept`: step M83's state, and what is noted of the tables and of the other stages. A client chooses the notes: all of them for the proofs, none for a run.
* `rounds`: step M83's rounds with step M76's check of each starting table, step M57's of each step, and a check of the row that bounds a sum of unknowns, which had none.
* `rounds_plain`: **where no table was refused, these are step M83's rounds**, whatever sums were refused.
* `find`: both halves. `find_sums`: without a refused table this is step M83's finder. `find_same`: without any refusal it is step M63's.
* `final_more`: a larger limit for the last sum alone loses no answer.
* `seek_excl`, `seekValue_excl`, `seek_result`: what the answers say of the original term, for all limits.

**A refused table ends its half**, as in step M76. A refused sum of the rounds is left out, as in step M83. Neither says anything about the rows.
**Nothing here is trusted.** Of the commands only `#logic_neg_find` runs it (step LU4).
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M92Joint

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Stop Tab Eqn start accept pruned lowest tryPoint)
open Cleap.Bridge.M41Pair (Direction directions objective common)
open Cleap.Bridge.M63Joined (Left walk)
open Cleap.Bridge.M76Loop (Meter)
open Cleap.Bridge.M57Bits (longest numbers)
open Cleap.Bridge.M83Sums (Engine Follows Held Met Place Wide Closed gated finish firstHalf secondHalf)

/-! ## The limits and the notes -/

/-- The limits that the rounds have, in bits. **The one for the last sum isn't among them**, so they can't depend on it. -/
structure Inner where
  /-- For each table, and for what a step of the simplex method makes. -/
  table : Nat := 256
  /-- For each sum of the rounds. -/
  rounds : Nat := 128
  deriving DecidableEq, Repr

/-- The three limits, in bits. -/
structure Caps extends inner : Inner where
  /-- For the last sum of a derivation. -/
  final : Nat := 256
  deriving DecidableEq, Repr

/-- **What the search does outside the tables**, noted where it is done. -/
inductive Event where
  /-- The row for a sum of unknowns, made from this table. -/
  | objective (t : Tab) (dir : Direction)
  /-- Terms that were read off a table, before their common divisor is taken out. -/
  | terms (parts : List (Int × Src))
  /-- A sum of the rounds, and its division. -/
  | sum (place : Place) (lines : List Line) (parts : List (Int × Src)) (divisor : Row → Nat)
  /-- A point that is tried on the rows. -/
  | point (y : List Nat)

/-- What a client notes: of the tables as in step M76, and of the rest. -/
structure Notes (ν μ : Type) where
  start : Tab → ν → ν
  op : M57Bits.Op → ν → ν
  event : Event → μ → μ

/-- Nothing. -/
def Notes.none : Notes Unit Unit := ⟨fun _ s => s, fun _ s => s, fun _ s => s⟩

def Notes.meter {ν μ : Type} (w : Notes ν μ) (c : Inner) : Meter ν := ⟨⟨c.table, w.op⟩, w.start⟩

structure Kept (σ ν μ : Type) where
  held : Held σ
  tables : ν
  events : μ

/-! ## The rounds -/

/-- **Why a half stopped at a table.** -/
inductive Halt where
  /-- The table that a round starts with. -/
  | start (bits : Nat)
  /-- The row for a sum of unknowns. -/
  | objective (bits : Nat)
  /-- A pivot, or a comparison of ratios. -/
  | step (why : M57Bits.Halt)
  deriving DecidableEq, Repr

def Halt.of : M76Loop.Halt → Halt
  | .start b => .start b
  | .step h => .step h

/-- How the rounds end: as in step M83, or at a table. -/
inductive Way (n : Nat) (gs : List Con) where
  | met (m : Met n gs)
  | table (why : Halt)

/-- What a stage gives on its way: a reply, or a halt. -/
inductive Out (n : Nat) (gs : List Con) where
  | reply (r : Reply n gs)
  | halt (why : Halt)

def Out.way {n : Nat} {gs : List Con} : Out n gs → Way n gs
  | .reply r => .met (.reply r)
  | .halt h => .table h

/-- After a halt, `pivots` is what was left before the operation that was refused, or before the last run of steps. -/
structure End (n : Nat) (gs : List Con) (σ ν μ : Type) where
  way : Way n gs
  rounds : Nat
  pivots : Nat
  divisors : Nat
  left : Option Left
  enter : Kept σ ν μ
  last : Kept σ ν μ

section Rounds

variable {σ ν μ : Type} (E : Engine σ) (n : Nat) (gs : List Con) (c : Inner) (w : Notes ν μ)

def note (e : Event) (a : Kept σ ν μ) : Kept σ ν μ := { a with events := w.event e a.events }

/-- **Step M83's check before a sum of the rounds.** A sum that is made is noted. -/
def Kept.add (a : Kept σ ν μ) (p : Place) (ps : List (Int × Src)) (d : Row → Nat) : Kept σ ν μ :=
  let h := (gated E n gs (some c.rounds)).add a.held p ps d
  if h.refused = a.held.refused then ⟨h, a.tables, w.event (.sum p (E.lines a.held.st) ps d) a.events⟩ else { a with held := h }

def Kept.cut (a : Kept σ ν μ) (k : M46Allow.Cut) : Kept σ ν μ := a.add E n gs c w (.cut k.2) k.1 fun _ => k.2

/-- The corner is tried on the rows, if its numbers are whole. -/
def visit (t : Tab) (a : Kept σ ν μ) : Option (Reply n gs) × Kept σ ν μ := match t.corner n with
  | none => (none, a)
  | some y => (tryPoint n gs y, note w (.point y) a)

def bounds : List Nat → Nat → Tab → Kept σ ν μ → Option (Out n gs) × Nat × Kept σ ν μ
  | [], fuel, _, a => (none, fuel, a)
  | j :: js, fuel, t, a =>
    let next := fun (t : Tab) (a : Kept σ ν μ) (fuel : Nat) => match visit n gs w t a with
      | (some r, a) => (some (.reply r), fuel, a)
      | (none, a) => bounds js fuel t a
    match (w.meter c).bound j fuel t a.tables with
    | .error (h, s) => (some (.halt (.step h)), fuel, { a with tables := s })
    | .ok ((.spent, fuel), s) => (some (.reply (.stopped .pivots)), fuel, { a with tables := s })
    | .ok ((.unbounded t, fuel), s) => next t { a with tables := s } fuel
    | .ok ((.bounded t r, fuel), s) =>
      let a := note w (.terms (t.parts r)) { a with tables := s }
      next t (a.add E n gs c w (.bound j) (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) fuel

/-- **Before a sum of unknowns is bounded, its row is checked.** The rest of the table is checked already. -/
def sums : List Direction → Nat → Tab → Kept σ ν μ → Option (Out n gs) × Nat × Kept σ ν μ
  | [], fuel, _, a => (none, fuel, a)
  | dir :: dirs, fuel, t, a =>
    let next := fun (t : Tab) (a : Kept σ ν μ) (fuel : Nat) =>
      let t := { t with eqns := t.eqns.filter (·.owner != .unknown n) }
      match visit n gs w t a with
      | (some r, a) => (some (.reply r), fuel, a)
      | (none, a) => sums dirs fuel t a
    let a := note w (.objective t dir) a
    let z := objective n t dir
    let bits := longest (numbers z)
    if bits ≤ c.table then
      match (w.meter c).bound n fuel { t with eqns := t.eqns ++ [z] } a.tables with
      | .error (h, s) => (some (.halt (.step h)), fuel, { a with tables := s })
      | .ok ((.spent, fuel), s) => (some (.reply (.stopped .pivots)), fuel, { a with tables := s })
      | .ok ((.unbounded t, fuel), s) => next t { a with tables := s } fuel
      | .ok ((.bounded t r, fuel), s) =>
        let a := note w (.terms (t.parts r)) { a with tables := s }
        next t (a.add E n gs c w (.sum dir) (lowest (t.parts r)) common) fuel
    else (some (.halt (.objective bits)), fuel, a)

def rounds : (k fuel allow : Nat) → Option Left → Kept σ ν μ → End n gs σ ν μ
  | 0, fuel, allow, left, a => ⟨.met (.reply (.stopped .rounds)), 0, fuel, allow, left, a, a⟩
  | k + 1, fuel, allow, left, a =>
    match (w.meter c).solve fuel (start n (E.facts a.held.st)) a.tables with
    | .error (h, s) => ⟨.table (.of h), k + 1, fuel, allow, left, a, { a with tables := s }⟩
    | .ok ((.spent, fuel), s) => ⟨.met (.reply (.stopped .pivots)), k + 1, fuel, allow, left, a, { a with tables := s }⟩
    | .ok ((.clash t r, fuel), s) =>
      let parts := (t.den, r.owner) :: t.parts r
      ⟨.met (.clash (lowest parts)), k + 1, fuel, allow, left, a, note w (.terms parts) { a with tables := s }⟩
    | .ok ((.reached t, fuel), s) => match visit n gs w t { a with tables := s } with
      | (some r, b) => ⟨.met (.reply r), k + 1, fuel, allow, left, a, b⟩
      | (none, b) => match bounds E n gs c w (List.range n) fuel t b with
        | (some o, fuel, b) => ⟨o.way, k + 1, fuel, allow, left, a, b⟩
        | (none, fuel, b) => match sums E n gs c w E.dirs fuel t b with
          | (some o, fuel, b) => ⟨o.way, k + 1, fuel, allow, left, a, b⟩
          | (none, fuel, b) =>
            let x := walk (fun a => E.idle a.held.st) (Kept.cut E n gs c w) (E.facts a.held.st) allow b
            if E.same x.1.held.st a.held.st then
              ⟨.met ((E.quiet x.1.held.st).elim .archive fun s => .reply (.stopped s)), k + 1, fuel, x.2.1, left <|> x.2.2, a, x.1⟩
            else rounds k fuel x.2.1 (left <|> x.2.2) x.1

end Rounds

/-! ## Without a refused table these are step M83's rounds -/

section Plain

variable {σ ν μ : Type} {E : Engine σ} {n : Nat} {gs : List Con} {c : Inner} {w : Notes ν μ}

theorem bound_ok {g : M57Bits.Gauge ν} {j fuel : Nat} {t : Tab} {s s' : ν} {x : M30Bound.Best × Nat} (h : g.bound j fuel t s = .ok (x, s')) : t.bound j fuel = x := by
  have := M57Bits.bound_agrees (g := g) (g' := g) (Nat.le_refl _) j fuel t s s
  rw [h] at this; exact this.1.symm

theorem solve_ok {g : Meter ν} {fuel : Nat} {t : Tab} {s s' : ν} {x : M30Bound.Corner × Nat} (h : g.solve fuel t s = .ok (x, s')) : t.settle fuel = x := by
  have := M76Loop.solve_agrees (g := g) (g' := g) (f := g.toGauge) (Nat.le_refl _) (Nat.le_refl _) fuel t s s s
  rw [h] at this; exact this.1.symm

theorem add_held (a : Kept σ ν μ) (p : Place) (ps : List (Int × Src)) (d : Row → Nat) :
    (a.add E n gs c w p ps d).held = (gated E n gs (some c.rounds)).add a.held p ps d := by
  unfold Kept.add; dsimp only; split <;> rfl

theorem visit_plain (t : Tab) (a : Kept σ ν μ) : (visit n gs w t a).1 = (t.corner n).bind (tryPoint n gs) ∧ (visit n gs w t a).2.held = a.held := by
  unfold visit
  cases t.corner n with
  | none => exact ⟨rfl, rfl⟩
  | some y => exact ⟨rfl, rfl⟩

/-- What a stage of step M83 gives where this one doesn't halt. -/
def Plain (x : Option (Out n gs) × Nat × Kept σ ν μ) (y : Option (Reply n gs) × Nat × Held σ) : Prop :=
  match x with
  | (some (.halt _), _) => True
  | (some (.reply r), fuel, a) => y = (some r, fuel, a.held)
  | (none, fuel, a) => y = (none, fuel, a.held)

theorem visit_next {t : Tab} {a : Kept σ ν μ} {h : Held σ} (e : a.held = h) {fuel : Nat} {f : Kept σ ν μ → Option (Out n gs) × Nat × Kept σ ν μ}
    {g : Option (Reply n gs) × Nat × Held σ} (hf : ∀ b : Kept σ ν μ, b.held = h → Plain (f b) g) :
    Plain (match visit n gs w t a with | (some r, a) => (some (.reply r), fuel, a) | (none, a) => f a)
      (match (t.corner n).bind (tryPoint n gs) with | some r => (some r, fuel, h) | none => g) := by
  obtain ⟨h1, h2⟩ := visit_plain (n := n) (gs := gs) (w := w) t a
  rw [← h1]
  generalize visit n gs w t a = v at h2 ⊢
  obtain ⟨o, b⟩ := v
  have h3 : b.held = h := h2.trans e
  cases o with
  | some r => show (some r, fuel, h) = _; rw [h3]
  | none => exact hf b h3

theorem bounds_plain : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a : Kept σ ν μ),
    Plain (bounds E n gs c w js fuel t a) ((gated E n gs (some c.rounds)).bounds n gs js fuel t a.held)
  | [], _, _, _ => rfl
  | j :: js, fuel, t, a => by
    unfold bounds
    rw [Engine.bounds]
    dsimp only
    cases e : (w.meter c).bound j fuel t a.tables with
    | error x => trivial
    | ok x =>
      obtain ⟨⟨b, fuel⟩, s⟩ := x
      rw [bound_ok e]
      cases b with
      | spent => rfl
      | unbounded t => exact visit_next (a := { a with tables := s }) rfl fun b hb => hb ▸ bounds_plain js fuel t b
      | bounded t r => exact visit_next (add_held ..) fun b hb => hb ▸ bounds_plain js fuel t b

theorem sums_plain : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (a : Kept σ ν μ),
    Plain (sums E n gs c w ds fuel t a) ((gated E n gs (some c.rounds)).sums n gs ds fuel t a.held)
  | [], _, _, _ => rfl
  | dir :: ds, fuel, t, a => by
    unfold sums
    rw [Engine.sums]
    dsimp only
    split
    · cases e : (w.meter c).bound n fuel { t with eqns := t.eqns ++ [objective n t dir] } (note w (.objective t dir) a).tables with
      | error x => trivial
      | ok x =>
        obtain ⟨⟨b, fuel⟩, s⟩ := x
        rw [bound_ok e]
        cases b with
        | spent => rfl
        | unbounded t => exact visit_next (a := { note w (.objective _ dir) a with tables := s }) rfl fun b hb => hb ▸ sums_plain ds fuel _ b
        | bounded t r => exact visit_next (add_held ..) fun b hb => hb ▸ sums_plain ds fuel _ b
    · trivial

theorem walk_plain (facts : List (Src × Row)) (allow : Nat) (a : Kept σ ν μ) :
    walk (gated E n gs (some c.rounds)).idle ((gated E n gs (some c.rounds)).cut) facts allow a.held =
      ((walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) facts allow a).1.held,
        (walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) facts allow a).2) := by
  have divs : ∀ (s : Src) (r : Row) (allow todo d : Nat) (a : Kept σ ν μ),
      M63Joined.divisors (gated E n gs (some c.rounds)).idle ((gated E n gs (some c.rounds)).cut) s r allow todo d a.held =
        ((M63Joined.divisors (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) s r allow todo d a).1.held,
          (M63Joined.divisors (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) s r allow todo d a).2) := by
    intro s r allow todo
    induction todo generalizing allow with
    | zero => intro d a; unfold M63Joined.divisors; rfl
    | succ todo ih =>
      intro d a
      cases allow with
      | zero => unfold M63Joined.divisors; rfl
      | succ allow =>
        unfold M63Joined.divisors
        show (if E.idle a.held.st = true then _ else _) = _
        by_cases h : E.idle a.held.st = true
        · simp only [h, ↓reduceIte]
        · rw [ite_eq_right h, ite_eq_right h, ← ih]
          exact congrArg _ (add_held ..).symm
  induction facts generalizing allow a with
  | nil => rfl
  | cons f facts ih =>
    obtain ⟨s, r⟩ := f
    unfold walk
    rw [divs]
    generalize M63Joined.divisors (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) s r allow _ 2 a = x
    obtain ⟨b, l, m⟩ := x
    cases m with
    | some => rfl
    | none => exact ih l b

/-- Step M83's end, if no table was refused. -/
def End.plain (e : End n gs σ ν μ) : Option (M83Sums.End n gs (Held σ)) := match e.way with
  | .met m => some ⟨m, e.rounds, e.pivots, e.divisors, e.left, e.enter.held, e.last.held⟩
  | .table _ => none

/-- **Where no table was refused, these are step M83's rounds**: the same end, the same work, the same refused sums. -/
theorem rounds_plain : ∀ (k fuel allow : Nat) (left : Option Left) (a : Kept σ ν μ) (e : M83Sums.End n gs (Held σ)),
    (rounds E n gs c w k fuel allow left a).plain = some e → (gated E n gs (some c.rounds)).rounds n gs k fuel allow left a.held = e
  | 0, _, _, _, _, _, h => by cases h; rfl
  | k + 1, fuel, allow, left, a, e, h => by
    unfold rounds at h
    unfold Engine.rounds
    rw [show (gated E n gs (some c.rounds)).facts a.held = E.facts a.held.st from rfl, show (gated E n gs (some c.rounds)).dirs = E.dirs from rfl]
    cases es : (w.meter c).solve fuel (start n (E.facts a.held.st)) a.tables with
    | error x => rw [es] at h; cases h
    | ok x =>
      obtain ⟨⟨b, fuel⟩, s⟩ := x
      rw [es] at h
      rw [solve_ok es]
      cases b with
      | spent => cases h; rfl
      | clash t r => cases h; rfl
      | reached t =>
        dsimp only at h ⊢
        obtain ⟨v1, v2⟩ := visit_plain (n := n) (gs := gs) (w := w) t { a with tables := s }
        rw [← v1]
        generalize visit n gs w t { a with tables := s } = v at h v2 ⊢
        obtain ⟨o, b⟩ := v
        have v2 : b.held = a.held := v2
        cases o with
        | some r => cases h; dsimp only; rw [v2]
        | none =>
          dsimp only at h ⊢
          have hb := bounds_plain (E := E) (n := n) (gs := gs) (c := c) (w := w) (List.range n) fuel t b
          rw [v2] at hb
          generalize bounds E n gs c w (List.range n) fuel t b = x at h hb
          obtain ⟨o, f, b⟩ := x
          cases o with
          | some o =>
            cases o with
            | halt => cases h
            | reply r => rw [show _ = _ from hb]; cases h; rfl
          | none =>
            rw [show _ = _ from hb]
            dsimp only at h ⊢
            have hs := sums_plain (E := E) (n := n) (gs := gs) (c := c) (w := w) E.dirs f t b
            generalize sums E n gs c w E.dirs f t b = x at h hs
            obtain ⟨o, f, b⟩ := x
            cases o with
            | some o =>
              cases o with
              | halt => cases h
              | reply r => rw [show _ = _ from hs]; cases h; rfl
            | none =>
              rw [show _ = _ from hs]
              dsimp only at h ⊢
              rw [walk_plain (w := w)]
              generalize walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) (E.facts a.held.st) allow b = x at h ⊢
              by_cases hn : E.same x.1.held.st a.held.st = true
              · rw [ite_eq_left hn] at h
                rw [ite_eq_left (show (gated E n gs (some c.rounds)).same x.1.held a.held = true from hn)]
                cases h; rfl
              · rw [ite_eq_right hn] at h
                rw [ite_eq_right (show ¬ (gated E n gs (some c.rounds)).same x.1.held a.held = true from hn)]
                exact rounds_plain k f _ _ _ e h

end Plain

/-! ## The finder -/

structure Limits extends joined : M63Joined.Limits where
  caps : Caps := {}

/-- Step M83's limits with the same numbers for the sums. It has none for the tables. -/
def Limits.sums (lim : Limits) : M83Sums.Limits := { joined := lim.joined, bits := some lim.caps.rounds, final := some lim.caps.final }

/-- The end of a half: step M83's, or a halt at a table. -/
inductive Told (n : Nat) (gs : List Con) where
  | closed (c : Closed n gs)
  | table (why : Halt)

def Told.answers {n : Nat} {gs : List Con} : Told n gs → Bool
  | .closed c => c.answers
  | .table _ => false

def Told.halt {n : Nat} {gs : List Con} : Told n gs → Option Halt
  | .closed _ => none
  | .table h => some h

structure Part (n : Nat) (gs : List Con) (σ ν μ : Type) where
  told : Told n gs
  ending : End n gs σ ν μ

/-- The last sum and its replay, as in step M83. -/
def End.told {n : Nat} {gs : List Con} {σ ν μ : Type} (E : Engine σ) (c : Caps) (e : End n gs σ ν μ) : Told n gs := match e.way with
  | .met m => .closed (finish (some c.rounds) (some c.final) (E.lines e.enter.held.st) m)
  | .table h => .table h

/-- **What comes back**: step M83's reply, or a stop where a table was refused, with the halt of each half. An answer is always step M83's. -/
inductive Found (n : Nat) (gs : List Con) where
  | sums (f : M83Sums.Found n gs)
  | table (first second : Option Halt)

structure Result (n : Nat) (gs : List Con) (ν μ : Type) where
  found : Found n gs
  first : Part n gs M30Bound.State ν μ
  second : Option (Part n gs M51Retire.State ν μ)

section Finder

variable {ν μ : Type} (n : Nat) (gs : List Con) (lim : Limits) (w : Notes ν μ) (s : ν) (e : μ)

def firstPart : Part n gs M30Bound.State ν μ :=
  let E := firstHalf n gs lim.facts lim.early
  let x := rounds E n gs lim.caps.inner w lim.rounds lim.pivots lim.divisors none ⟨{ st := M46Allow.initial gs }, s, e⟩
  ⟨x.told E lim.caps, x⟩

/-- The second half has the steps and divisors that the first one left. **The first half is handed over as a value**, so it isn't run again. -/
def laterPart (a : Part n gs M30Bound.State ν μ) : Part n gs M51Retire.State ν μ :=
  let E := secondHalf n gs lim.toLimits lim.early
  let used := lim.pivots - a.ending.pivots
  let x := rounds E n gs lim.caps.inner w lim.rounds (lim.pivots - used) (lim.second.getD a.ending.divisors) none
    ⟨{ st := M51Retire.initial gs }, a.ending.last.tables, a.ending.last.events⟩
  ⟨x.told E lim.caps, x⟩

variable {n gs}

/-- One half was enough. -/
def one (a : Part n gs M30Bound.State ν μ) : Found n gs := match a.told with
  | .closed c => .sums (M83Sums.conclude a.ending.last.held.wide none a.ending.left c)
  | .table h => .table (some h) none

/-- Of an answer it doesn't matter whether the first half came to a halt. -/
def two (a : Part n gs M30Bound.State ν μ) (b : Part n gs M51Retire.State ν μ) : Found n gs := match a.told.halt, b.told with
  | x, .table h => .table x (some h)
  | none, .closed c => .sums (M83Sums.conclude a.ending.last.held.wide b.ending.last.held.wide b.ending.left c)
  | some h, .closed c => if c.answers then .sums (M83Sums.conclude a.ending.last.held.wide b.ending.last.held.wide b.ending.left c) else .table (some h) none

variable (n gs)

/-- **The finder.** The second half runs where the first one has no answer, also after a halt. -/
def find : Result n gs ν μ :=
  let a := firstPart n gs lim w s e
  if a.told.answers then ⟨one a, a, none⟩
  else
    let b := laterPart n gs lim w a
    ⟨two a b, a, some b⟩

/-- Without notes. -/
def run : Result n gs Unit Unit := find n gs lim .none () ()

end Finder

section Agreement

variable {ν μ : Type} {n : Nat} {gs : List Con} {lim : Limits} {w : Notes ν μ} {s : ν} {e : μ}

/-- No table was refused. -/
def Result.untabled (r : Result n gs ν μ) : Bool := r.first.told.halt.isNone && match r.second with | some b => b.told.halt.isNone | none => true

theorem told_plain {σ : Type} {E : Engine σ} {c : Caps} {x : End n gs σ ν μ} (h : (x.told E c).halt = none) :
    ∃ y, x.plain = some y ∧ x.told E c = .closed (finish (some c.rounds) (some c.final) (E.lines y.enter.st) y.met) ∧ y.last = x.last.held ∧ y.left = x.left ∧
      y.pivots = x.pivots ∧ y.divisors = x.divisors := by
  obtain ⟨o, r, p, d, l, a, b⟩ := x
  cases o with
  | met m => exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | table => cases h

/-- **The first half is step M83's**, if no table was refused in it. -/
theorem first_sums (h : (firstPart n gs lim w s e).told.halt = none) :
    (firstPart n gs lim w s e).told = .closed (M83Sums.firstPart n gs lim.sums).told ∧
    (firstPart n gs lim w s e).ending.last.held = (M83Sums.firstPart n gs lim.sums).ending.last ∧
    (firstPart n gs lim w s e).ending.left = (M83Sums.firstPart n gs lim.sums).ending.left ∧
    (firstPart n gs lim w s e).ending.pivots = (M83Sums.firstPart n gs lim.sums).ending.pivots ∧
    (firstPart n gs lim w s e).ending.divisors = (M83Sums.firstPart n gs lim.sums).ending.divisors := by
  obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := told_plain h
  have := rounds_plain _ _ _ _ _ _ h1
  subst this
  exact ⟨h2, h3.symm, h4.symm, h5.symm, h6.symm⟩

theorem later_sums (h : (firstPart n gs lim w s e).told.halt = none) (h' : (laterPart n gs lim w (firstPart n gs lim w s e)).told.halt = none) :
    (laterPart n gs lim w (firstPart n gs lim w s e)).told = .closed (M83Sums.laterPart n gs lim.sums (M83Sums.firstPart n gs lim.sums)).told ∧
    (laterPart n gs lim w (firstPart n gs lim w s e)).ending.last.held = (M83Sums.laterPart n gs lim.sums (M83Sums.firstPart n gs lim.sums)).ending.last ∧
    (laterPart n gs lim w (firstPart n gs lim w s e)).ending.left = (M83Sums.laterPart n gs lim.sums (M83Sums.firstPart n gs lim.sums)).ending.left := by
  obtain ⟨-, -, -, a1, a2⟩ := first_sums h
  obtain ⟨y, h1, h2, h3, h4, -, -⟩ := told_plain h'
  have := rounds_plain _ _ _ _ _ _ h1
  subst this
  exact ⟨h2.trans (by rw [a1, a2]; rfl), h3.symm.trans (by rw [a1, a2]; rfl), h4.symm.trans (by rw [a1, a2]; rfl)⟩

/-- **Where no table was refused, this is step M83's finder**, also after refused sums. -/
theorem find_sums (h : (find n gs lim w s e).untabled = true) : (find n gs lim w s e).found = .sums (M83Sums.find n gs lim.sums).found := by
  unfold find at h ⊢
  unfold M83Sums.find
  dsimp only at h ⊢
  by_cases ha : (firstPart n gs lim w s e).told.answers = true
  · rw [ite_eq_left ha] at h ⊢
    obtain ⟨h1, h2, h3, -, -⟩ := first_sums (Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp h).1)
    unfold one
    dsimp only
    rw [h1, h2, h3]
    rw [h1] at ha
    rw [ite_eq_left (show (M83Sums.firstPart n gs lim.sums).told.answers = true from ha)]
  · rw [ite_eq_right ha] at h ⊢
    have h := Bool.and_eq_true_iff.mp h
    have g1 := Option.isNone_iff_eq_none.mp h.1
    have g2 := Option.isNone_iff_eq_none.mp h.2
    obtain ⟨h1, h2, h3, -, -⟩ := first_sums g1
    obtain ⟨b1, b2, b3⟩ := later_sums g1 g2
    unfold two
    dsimp only
    rw [g1, b1, b2, b3, h2]
    rw [h1] at ha
    rw [ite_eq_right (show ¬ (M83Sums.firstPart n gs lim.sums).told.answers = true from ha)]

/-- No table and no sum was refused. -/
def Result.whole (r : Result n gs ν μ) : Bool := r.untabled && (part r.first && match r.second with | some b => part b | none => true)
where
  part {σ : Type} (p : Part n gs σ ν μ) : Bool := p.ending.last.held.wide.isNone && match p.told with | .closed (.said _) => true | _ => false

theorem part_whole {σ : Type} {p : Part n gs σ ν μ} {q : M83Sums.Part n gs σ} (h1 : p.told = .closed q.told) (h2 : p.ending.last.held = q.ending.last) :
    Result.whole.part p = q.whole := by
  unfold Result.whole.part M83Sums.Part.whole
  rw [h1, h2]
  cases q.told <;> rfl

/-- **Where nothing was refused, this is step M63's finder**: the same answer with the same evidence, or the same stop. -/
theorem find_same (h : (find n gs lim w s e).whole = true) : (find n gs lim w s e).found = .sums (.told (M63Joined.find n gs lim.joined).1) := by
  have h := Bool.and_eq_true_iff.mp h
  rw [find_sums h.1]
  refine congrArg _ (M83Sums.find_same (lim := lim.sums) ?_)
  obtain ⟨hu, h⟩ := h
  unfold find at hu h
  unfold M83Sums.find
  dsimp only at hu h ⊢
  by_cases ha : (firstPart n gs lim w s e).told.answers = true
  · rw [ite_eq_left ha] at hu h
    obtain ⟨h1, h2, -, -, -⟩ := first_sums (Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hu).1)
    rw [h1] at ha
    rw [ite_eq_left (show (M83Sums.firstPart n gs lim.sums).told.answers = true from ha)]
    have h := (Bool.and_eq_true_iff.mp h).1
    rw [part_whole h1 h2] at h
    exact Bool.and_eq_true_iff.mpr ⟨h, rfl⟩
  · rw [ite_eq_right ha] at hu h
    have hu := Bool.and_eq_true_iff.mp hu
    have g1 := Option.isNone_iff_eq_none.mp hu.1
    obtain ⟨h1, h2, -, -, -⟩ := first_sums g1
    obtain ⟨b1, b2, -⟩ := later_sums g1 (Option.isNone_iff_eq_none.mp hu.2)
    rw [h1] at ha
    rw [ite_eq_right (show ¬ (M83Sums.firstPart n gs lim.sums).told.answers = true from ha)]
    have h := Bool.and_eq_true_iff.mp h
    dsimp only at h
    rw [part_whole h1 h2, part_whole b1 b2] at h
    exact Bool.and_eq_true_iff.mpr h

end Agreement

/-! ## A larger limit for the last sum -/

section More

variable {ν μ : Type} {n : Nat} {gs : List Con} {lim : Limits} {w : Notes ν μ} {s : ν} {e : μ}

def Found.answers : Found n gs → Bool
  | .sums f => f.answers
  | .table .. => false

theorem one_answers (a : Part n gs M30Bound.State ν μ) : (one a).answers = a.told.answers := by
  unfold one
  cases a.told with
  | closed c => exact M83Sums.conclude_answers c
  | table => rfl

theorem two_answers (a : Part n gs M30Bound.State ν μ) (b : Part n gs M51Retire.State ν μ) : (two a b).answers = b.told.answers := by
  unfold two
  cases b.told with
  | table => cases a.told.halt <;> rfl
  | closed c =>
    cases a.told.halt with
    | none => exact M83Sums.conclude_answers c
    | some h =>
      dsimp only
      by_cases k : c.answers = true
      · rw [ite_eq_left k]; exact M83Sums.conclude_answers c
      · rw [ite_eq_right k]; exact ((Bool.not_eq_true _).mp k).symm

theorem told_more {σ : Type} {E : Engine σ} {c : Caps} {f : Nat} (hf : c.final ≤ f) {x : End n gs σ ν μ} (h : (x.told E c).answers = true) :
    (x.told E { c with final := f }).answers = true := by
  unfold End.told at h ⊢
  generalize x.way = o at h ⊢
  cases o with
  | table => exact h
  | met m =>
    dsimp only at h ⊢
    cases k : finish (some c.rounds) (some c.final) (E.lines x.enter.held.st) m with
    | wide => rw [k] at h; cases h
    | said g => rw [M83Sums.finish_more (a := some c.final) (b := some f) hf k]; rw [k] at h; exact h

/-- **A larger limit for the last sum alone loses no answer.** Nothing before the last sum depends on it, the tables' refusals included. -/
theorem final_more {f : Nat} (hf : lim.caps.final ≤ f) (h : (find n gs lim w s e).found.answers = true) :
    (find n gs { lim with caps := { lim.caps with final := f } } w s e).found.answers = true := by
  have h1 : (firstPart n gs lim w s e).told.answers = true → (firstPart n gs { lim with caps := { lim.caps with final := f } } w s e).told.answers = true :=
    fun h => told_more hf h
  have h2 : (laterPart n gs lim w (firstPart n gs lim w s e)).told.answers = true →
      (laterPart n gs { lim with caps := { lim.caps with final := f } } w (firstPart n gs { lim with caps := { lim.caps with final := f } } w s e)).told.answers = true :=
    fun h => told_more hf h
  unfold find at h ⊢
  dsimp only at h ⊢
  by_cases hb : (firstPart n gs { lim with caps := { lim.caps with final := f } } w s e).told.answers = true
  · rw [ite_eq_left hb]; exact (one_answers _).trans hb
  · rw [ite_eq_right fun ha => hb (h1 ha)] at h
    rw [ite_eq_right hb]
    exact (two_answers ..).trans (h2 ((two_answers ..).symm.trans h))

end More

/-! ## What a reply says -/

section Request

variable {n : Nat} {gs : List Con}

def Found.excludes : Found n gs → Bool
  | .sums f => f.excludes
  | .table .. => false

def Found.solves : Found n gs → Bool
  | .sums f => f.solves
  | .table .. => false

theorem Found.unsolvable {f : Found n gs} (h : f.excludes = true) (y : List Nat) : ¬ Sol gs y := match f, h with
  | .sums _, h => M83Sums.Found.unsolvable h y

theorem Found.solvable {f : Found n gs} (h : f.solves = true) : ∃ y : List Nat, y.length = n ∧ Sol gs y := match f, h with
  | .sums _, h => M83Sums.Found.solvable h

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}

/-- The finder on the guards of a request, for any value. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) := run (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 lim

/-- The finder on the rows of one requested value. -/
def seekValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) := run (valueSystem ρ e v).1 (valueSystem ρ e v).2 lim

/-- **An exclusion is one of the original term**, whatever was refused on the way. -/
theorem seek_excl {lim : Limits} (h : (seek lim ρ e).found.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Found.unsolvable h y hy

theorem seekValue_excl {lim : Limits} (h : (seekValue lim ρ e v).found.excludes = true) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨y, _, hy⟩ := valueSystem_sol hv hd
  Found.unsolvable h y hy

/-- **A point is a result**, in the grammar of step M26. -/
theorem seek_result {lim : Limits} (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek lim ρ e).found.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Found.solvable h)

end Request

end Cleap.Bridge.M92Joint
