import Cleap.Tests.REP11Queries

/-!
# Cleap.Tests.REP11Witnesses: REP5's independent witnesses, generated (step REP11, item 3)

doc/TASK-LEAN-AFTER-476.md, REP11.3. Step REP5 has a pair of programs for each of its four tests that only this test
tells apart (`Cleap/Tests/REP5Independent.lean`). Here each program is written with `@[logic]`, and has its own four
queries with their own proofs.

* **One written choice, demanded or not**: `both`, `second`, `first`. The labels are those of the written choices.
* **Two coins at one place**: the terms of step REP5 give one label to two written choices. A written program has that
  only if **one** choice runs twice, as named code. `ordered`, `crossed` are such programs. Their two coins have two
  identities and one place, so what an identity is seen as has to be supplied (`coinSites`).
* With two written choices the places differ, and then the whole pair tells the two apart (`apart_places`).
* **Exchanged places**: one generated program, two terms (`exchange`).
-/

namespace Cleap.Tests.REP11Witnesses

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.See Cleap.Tests.TraceCount Cleap.Tests.REP5Independent
open Cleap.Tests.REP11Queries (oneSite)
open KicsLean (ID Supply searchAt)

/-! ## Two coins at one place -/

/-- One written choice, as named code. -/
@[logic] def toss : Bool := false <|> true

/-- Two shared runs of one named choice. -/
def tosses (t : Tm [.shared Bit, .shared Bit, .code Bit] Bits) : Tm [] Bits :=
  .letN (coin 1) (.letS (.call .here) (.letS (.call (.there .here)) t))

section Terms

/-- A context in which `x` and `y` are the two coins. -/
abbrev Two : Ctx := [.shared Bit, .shared Bit, .code Bit]
abbrev x : Tm Two Bit := .var (.there .here)
abbrev y : Tm Two Bit := .var .here
def dropped (u : Tm Two Bit) : Tm Two Bit := .ite u (.lit false) (.lit false)
def thenAsk (u v : Tm Two Bit) : Tm Two Bit := .ite u v v

/-- `(x then y, x; false)`. -/
def ordered : Tm [] Bits := tosses (.pair (thenAsk x y) (dropped x))
/-- `(y then x, x; false)`. -/
def crossed : Tm [] Bits := tosses (.pair (thenAsk y x) (dropped x))
/-- `(x; false, x then y)`. -/
def lateXY : Tm [] Bits := tosses (.pair (dropped x) (thenAsk x y))
/-- `(x; false, y then x)`. -/
def lateYX : Tm [] Bits := tosses (.pair (dropped x) (thenAsk y x))

end Terms

/-- They are REP5's witnesses: the same outcomes, places included. -/
theorem as_rep5 : Agree ordered inOrder ∧ Agree crossed outOfOrder :=
  ⟨agree_of_bound 2 (by decide), agree_of_bound 2 (by decide)⟩

/-! ### The generated queries -/

@[logic] def orderedW : Bool × Bool :=
  let x := toss; let y := toss
    (match x with | false => y | true => y,
      match x with | false => false | true => false)
@[logic] def orderedF : Bool :=
  match (let x := toss; let y := toss
    (match x with | false => y | true => y,
      match x with | false => false | true => false)) with
  | (a, _) => a
@[logic] def orderedS : Bool :=
  match (let x := toss; let y := toss
    (match x with | false => y | true => y,
      match x with | false => false | true => false)) with
  | (_, b) => b
@[logic] def orderedR : Bool × Bool :=
  let p := (let x := toss; let y := toss
    (match x with | false => y | true => y,
      match x with | false => false | true => false))
  (p.2, p.1)

@[logic] def crossedW : Bool × Bool :=
  let x := toss; let y := toss
    (match y with | false => x | true => x,
      match x with | false => false | true => false)
@[logic] def crossedF : Bool :=
  match (let x := toss; let y := toss
    (match y with | false => x | true => x,
      match x with | false => false | true => false)) with
  | (a, _) => a
@[logic] def crossedS : Bool :=
  match (let x := toss; let y := toss
    (match y with | false => x | true => x,
      match x with | false => false | true => false)) with
  | (_, b) => b
@[logic] def crossedR : Bool × Bool :=
  let p := (let x := toss; let y := toss
    (match y with | false => x | true => x,
      match x with | false => false | true => false))
  (p.2, p.1)

@[logic] def lateXYW : Bool × Bool :=
  let x := toss; let y := toss
    (match x with | false => false | true => false,
      match x with | false => y | true => y)
@[logic] def lateXYF : Bool :=
  match (let x := toss; let y := toss
    (match x with | false => false | true => false,
      match x with | false => y | true => y)) with
  | (a, _) => a
@[logic] def lateXYS : Bool :=
  match (let x := toss; let y := toss
    (match x with | false => false | true => false,
      match x with | false => y | true => y)) with
  | (_, b) => b
@[logic] def lateXYR : Bool × Bool :=
  let p := (let x := toss; let y := toss
    (match x with | false => false | true => false,
      match x with | false => y | true => y))
  (p.2, p.1)

@[logic] def lateYXW : Bool × Bool :=
  let x := toss; let y := toss
    (match x with | false => false | true => false,
      match y with | false => x | true => x)
@[logic] def lateYXF : Bool :=
  match (let x := toss; let y := toss
    (match x with | false => false | true => false,
      match y with | false => x | true => x)) with
  | (a, _) => a
@[logic] def lateYXS : Bool :=
  match (let x := toss; let y := toss
    (match x with | false => false | true => false,
      match y with | false => x | true => x)) with
  | (_, b) => b
@[logic] def lateYXR : Bool × Bool :=
  let p := (let x := toss; let y := toss
    (match x with | false => false | true => false,
      match y with | false => x | true => x))
  (p.2, p.1)

/-! ### Their proofs

No command takes an `if`, so each is a proof by hand, from the five equations of the functions that the generator
wrote for this query. -/

/-- The equations of a generated `if`, at zero and at a successor. -/
local macro "branches" n:ident : term =>
  `(by cases $n:ident <;> exact ⟨rfl, rfl, fun _ _ _ => rfl, rfl, rfl⟩)

/-- And those of a `match` that returns a field. -/
local macro "reads" n:ident : term =>
  `(by cases $n:ident <;> exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩)

/-- `Alike.branch` for bits. -/
theorem if_alike (n : Nat) {e₀ e₁ c : _root_.Bool.L} {e₀' e₁' c' : KicsLean.Bool.L} {m : _root_.Bool.L → _root_.Bool.L}
    (hm : Branches e₀ e₁ m) (h₀ : AlikeBit e₀ e₀') (h₁ : AlikeBit e₁ e₁') (h : AlikeBit c c') :
    AlikeBit (m c) (kics.ite (a := .bit) n (fun _ => e₀') (fun _ => e₁') c') :=
  Alike.branch (a := .bit) (e₀' := fun _ => e₀') (e₁' := fun _ => e₁') n hm h₀ h₁ h

/-- A run of the coin, on both sides. -/
theorem toss_alike (n k : Nat) :
    AlikeBit (toss.L n (Cleap.Supply.site k Supply.root)) (tr kics n (coin 1 : Tm [] Bit) .nil [k] 0) :=
  Alike.choice2 (a := .bit) _ .false .true

/-- The two coins, as the generator writes them. -/
abbrev genX (n : Nat) : _root_.Bool.L := toss.L n (Cleap.Supply.site 0 Supply.root)
abbrev genY (n : Nat) : _root_.Bool.L := toss.L n (Cleap.Supply.site 1 Supply.root)

/-- The pair of `ordered`, for any two functions that satisfy the equations of its two `if`s. -/
theorem ordered_pair (n : Nat) {m₁ m₂ : _root_.Bool.L → _root_.Bool.L} (h₁ : Branches (genY n) (genY n) m₁)
    (h₂ : Branches .false .false m₂) : Alike Bits (Prod.L.mk (m₁ (genX n)) (m₂ (genX n))) (target ordered n) :=
  AlikePair.mk (if_alike n h₁ (toss_alike n 1) (toss_alike n 1) (toss_alike n 0)) (if_alike n h₂ .false .false (toss_alike n 0))
theorem orderedW_alike (n : Nat) : Alike Bits (orderedW.L n Supply.root) (target ordered n) :=
  ordered_pair n (m₁ := orderedW.M1.L n (fun _ => genY n) fun _ => genY n) (m₂ := orderedW.M2.L n (fun _ => .false) fun _ => .false)
    (branches n) (branches n)
theorem orderedF_alike (n : Nat) : Alike .bit (orderedF.L n Supply.root) (target (.fst ordered) n) :=
  AlikePair.consumer (c := .bit) (k := fun a _ => a) (m := orderedF.M3.L n fun a => a) (reads n)
    (Demand.reads_fst n) (fun h _ => h) <|
  ordered_pair n (m₁ := orderedF.M1.L n (fun _ => genY n) fun _ => genY n) (m₂ := orderedF.M2.L n (fun _ => .false) fun _ => .false)
    (branches n) (branches n)
theorem orderedS_alike (n : Nat) : Alike .bit (orderedS.L n Supply.root) (target (.snd ordered) n) :=
  AlikePair.consumer (c := .bit) (k := fun _ b => b) (m := orderedS.M3.L n fun b => b) (reads n)
    (Demand.reads_snd n) (fun _ h => h) <|
  ordered_pair n (m₁ := orderedS.M1.L n (fun _ => genY n) fun _ => genY n) (m₂ := orderedS.M2.L n (fun _ => .false) fun _ => .false)
    (branches n) (branches n)
theorem orderedR_alike (n : Nat) : Alike Bits (orderedR.L n Supply.root) (target (.letS ordered backward) n) :=
  have h := ordered_pair n (m₁ := orderedR.M1.L n (fun _ => genY n) fun _ => genY n) (m₂ := orderedR.M2.L n (fun _ => .false) fun _ => .false)
    (branches n) (branches n)
  AlikePair.mk (.sndO n h) (.fstO n h)
/-- The four queries for `ordered`. -/
def orderedQ (n : Nat) : Queries ordered n :=
  ⟨orderedW.L, orderedF.L, orderedS.L, orderedR.L, follows_of_alike (orderedW_alike n), follows_of_alike (orderedF_alike n),
    follows_of_alike (orderedS_alike n), follows_of_alike (orderedR_alike n)⟩

/-- The pair of `crossed`, for any two functions that satisfy the equations of its two `if`s. -/
theorem crossed_pair (n : Nat) {m₁ m₂ : _root_.Bool.L → _root_.Bool.L} (h₁ : Branches (genX n) (genX n) m₁)
    (h₂ : Branches .false .false m₂) : Alike Bits (Prod.L.mk (m₁ (genY n)) (m₂ (genX n))) (target crossed n) :=
  AlikePair.mk (if_alike n h₁ (toss_alike n 0) (toss_alike n 0) (toss_alike n 1)) (if_alike n h₂ .false .false (toss_alike n 0))
theorem crossedW_alike (n : Nat) : Alike Bits (crossedW.L n Supply.root) (target crossed n) :=
  crossed_pair n (m₁ := crossedW.M1.L n (fun _ => genX n) fun _ => genX n) (m₂ := crossedW.M2.L n (fun _ => .false) fun _ => .false)
    (branches n) (branches n)
theorem crossedF_alike (n : Nat) : Alike .bit (crossedF.L n Supply.root) (target (.fst crossed) n) :=
  AlikePair.consumer (c := .bit) (k := fun a _ => a) (m := crossedF.M3.L n fun a => a) (reads n)
    (Demand.reads_fst n) (fun h _ => h) <|
  crossed_pair n (m₁ := crossedF.M1.L n (fun _ => genX n) fun _ => genX n) (m₂ := crossedF.M2.L n (fun _ => .false) fun _ => .false)
    (branches n) (branches n)
theorem crossedS_alike (n : Nat) : Alike .bit (crossedS.L n Supply.root) (target (.snd crossed) n) :=
  AlikePair.consumer (c := .bit) (k := fun _ b => b) (m := crossedS.M3.L n fun b => b) (reads n)
    (Demand.reads_snd n) (fun _ h => h) <|
  crossed_pair n (m₁ := crossedS.M1.L n (fun _ => genX n) fun _ => genX n) (m₂ := crossedS.M2.L n (fun _ => .false) fun _ => .false)
    (branches n) (branches n)
theorem crossedR_alike (n : Nat) : Alike Bits (crossedR.L n Supply.root) (target (.letS crossed backward) n) :=
  have h := crossed_pair n (m₁ := crossedR.M1.L n (fun _ => genX n) fun _ => genX n) (m₂ := crossedR.M2.L n (fun _ => .false) fun _ => .false)
    (branches n) (branches n)
  AlikePair.mk (.sndO n h) (.fstO n h)
/-- The four queries for `crossed`. -/
def crossedQ (n : Nat) : Queries crossed n :=
  ⟨crossedW.L, crossedF.L, crossedS.L, crossedR.L, follows_of_alike (crossedW_alike n), follows_of_alike (crossedF_alike n),
    follows_of_alike (crossedS_alike n), follows_of_alike (crossedR_alike n)⟩

/-- The pair of `lateXY`, for any two functions that satisfy the equations of its two `if`s. -/
theorem lateXY_pair (n : Nat) {m₁ m₂ : _root_.Bool.L → _root_.Bool.L} (h₁ : Branches .false .false m₁)
    (h₂ : Branches (genY n) (genY n) m₂) : Alike Bits (Prod.L.mk (m₁ (genX n)) (m₂ (genX n))) (target lateXY n) :=
  AlikePair.mk (if_alike n h₁ .false .false (toss_alike n 0)) (if_alike n h₂ (toss_alike n 1) (toss_alike n 1) (toss_alike n 0))
theorem lateXYW_alike (n : Nat) : Alike Bits (lateXYW.L n Supply.root) (target lateXY n) :=
  lateXY_pair n (m₁ := lateXYW.M1.L n (fun _ => .false) fun _ => .false) (m₂ := lateXYW.M2.L n (fun _ => genY n) fun _ => genY n)
    (branches n) (branches n)
theorem lateXYF_alike (n : Nat) : Alike .bit (lateXYF.L n Supply.root) (target (.fst lateXY) n) :=
  AlikePair.consumer (c := .bit) (k := fun a _ => a) (m := lateXYF.M3.L n fun a => a) (reads n)
    (Demand.reads_fst n) (fun h _ => h) <|
  lateXY_pair n (m₁ := lateXYF.M1.L n (fun _ => .false) fun _ => .false) (m₂ := lateXYF.M2.L n (fun _ => genY n) fun _ => genY n)
    (branches n) (branches n)
theorem lateXYS_alike (n : Nat) : Alike .bit (lateXYS.L n Supply.root) (target (.snd lateXY) n) :=
  AlikePair.consumer (c := .bit) (k := fun _ b => b) (m := lateXYS.M3.L n fun b => b) (reads n)
    (Demand.reads_snd n) (fun _ h => h) <|
  lateXY_pair n (m₁ := lateXYS.M1.L n (fun _ => .false) fun _ => .false) (m₂ := lateXYS.M2.L n (fun _ => genY n) fun _ => genY n)
    (branches n) (branches n)
theorem lateXYR_alike (n : Nat) : Alike Bits (lateXYR.L n Supply.root) (target (.letS lateXY backward) n) :=
  have h := lateXY_pair n (m₁ := lateXYR.M1.L n (fun _ => .false) fun _ => .false) (m₂ := lateXYR.M2.L n (fun _ => genY n) fun _ => genY n)
    (branches n) (branches n)
  AlikePair.mk (.sndO n h) (.fstO n h)
/-- The four queries for `lateXY`. -/
def lateXYQ (n : Nat) : Queries lateXY n :=
  ⟨lateXYW.L, lateXYF.L, lateXYS.L, lateXYR.L, follows_of_alike (lateXYW_alike n), follows_of_alike (lateXYF_alike n),
    follows_of_alike (lateXYS_alike n), follows_of_alike (lateXYR_alike n)⟩

/-- The pair of `lateYX`, for any two functions that satisfy the equations of its two `if`s. -/
theorem lateYX_pair (n : Nat) {m₁ m₂ : _root_.Bool.L → _root_.Bool.L} (h₁ : Branches .false .false m₁)
    (h₂ : Branches (genX n) (genX n) m₂) : Alike Bits (Prod.L.mk (m₁ (genX n)) (m₂ (genY n))) (target lateYX n) :=
  AlikePair.mk (if_alike n h₁ .false .false (toss_alike n 0)) (if_alike n h₂ (toss_alike n 0) (toss_alike n 0) (toss_alike n 1))
theorem lateYXW_alike (n : Nat) : Alike Bits (lateYXW.L n Supply.root) (target lateYX n) :=
  lateYX_pair n (m₁ := lateYXW.M1.L n (fun _ => .false) fun _ => .false) (m₂ := lateYXW.M2.L n (fun _ => genX n) fun _ => genX n)
    (branches n) (branches n)
theorem lateYXF_alike (n : Nat) : Alike .bit (lateYXF.L n Supply.root) (target (.fst lateYX) n) :=
  AlikePair.consumer (c := .bit) (k := fun a _ => a) (m := lateYXF.M3.L n fun a => a) (reads n)
    (Demand.reads_fst n) (fun h _ => h) <|
  lateYX_pair n (m₁ := lateYXF.M1.L n (fun _ => .false) fun _ => .false) (m₂ := lateYXF.M2.L n (fun _ => genX n) fun _ => genX n)
    (branches n) (branches n)
theorem lateYXS_alike (n : Nat) : Alike .bit (lateYXS.L n Supply.root) (target (.snd lateYX) n) :=
  AlikePair.consumer (c := .bit) (k := fun _ b => b) (m := lateYXS.M3.L n fun b => b) (reads n)
    (Demand.reads_snd n) (fun _ h => h) <|
  lateYX_pair n (m₁ := lateYXS.M1.L n (fun _ => .false) fun _ => .false) (m₂ := lateYXS.M2.L n (fun _ => genX n) fun _ => genX n)
    (branches n) (branches n)
theorem lateYXR_alike (n : Nat) : Alike Bits (lateYXR.L n Supply.root) (target (.letS lateYX backward) n) :=
  have h := lateYX_pair n (m₁ := lateYXR.M1.L n (fun _ => .false) fun _ => .false) (m₂ := lateYXR.M2.L n (fun _ => genX n) fun _ => genX n)
    (branches n) (branches n)
  AlikePair.mk (.sndO n h) (.fstO n h)
/-- The four queries for `lateYX`. -/
def lateYXQ (n : Nat) : Queries lateYX n :=
  ⟨lateYXW.L, lateYXF.L, lateYXS.L, lateYXR.L, follows_of_alike (lateYXW_alike n), follows_of_alike (lateYXF_alike n),
    follows_of_alike (lateYXS_alike n), follows_of_alike (lateYXR_alike n)⟩

/-! ## What the four queries show of them -/

/-- **The places, supplied by hand**: both runs of the one written choice are at the place 1. The path of the identity
says which run of `toss` it is, and `0` that it is the first choice in it. -/
def coinSites : ID → Option Nat
  | .prog [0, 0] => some 1
  | .prog [0, 1] => some 1
  | _ => none

/-- The four terms number their choices alike, whatever is done with the coins. -/
theorem tosses_origins {t : Tm Two Bits} (ht : t.sites = 0) : Origins coinSites (tosses t) := by
  refine origins_of fun k rest site hk h => ?_
  have hs : (tosses t).sites = 1 + (1 + t.sites) := rfl
  match k, rest, h with
  | 0, [0], h => exact h
  | 0, (_ + 1) :: _, h => exact nomatch h
  | 1, [0], h => exact h
  | 1, (_ + 1) :: _, h => exact nomatch h
  | _ + 2, _, _ => omega

/-- **Only the reverse query tells `ordered` and `crossed` apart**, among the four and at any two levels. -/
theorem reverse_tells (n n' : Nat) :
    SeesSame (Own.outputs Bits) coinSites (orderedW.L n Supply.root) (Own.outputs Bits) coinSites
      (crossedW.L n' Supply.root) ∧
    SeesSame (Own.outputs Bit) coinSites (orderedF.L n Supply.root) (Own.outputs Bit) coinSites
      (crossedF.L n' Supply.root) ∧
    SeesSame (Own.outputs Bit) coinSites (orderedS.L n Supply.root) (Own.outputs Bit) coinSites
      (crossedS.L n' Supply.root) ∧
    ¬ SeesSame (Own.outputs Bits) coinSites (orderedR.L n Supply.root) (Own.outputs Bits) coinSites
      (crossedR.L n' Supply.root) := by
  have o : Origins coinSites ordered := tosses_origins rfl
  have c : Origins coinSites crossed := tosses_origins rfl
  exact ⟨(sees_iff_agree (orderedQ n).whole_follows (crossedQ n').whole_follows o c).mpr
      (agree_of_bound 2 (by decide)),
    (sees_iff_agree (orderedQ n).first_follows (crossedQ n').first_follows o.fst c.fst).mpr
      (agree_of_bound 2 (by decide)),
    (sees_iff_agree (orderedQ n).second_follows (crossedQ n').second_follows o.snd c.snd).mpr
      (agree_of_bound 1 (by decide)),
    fun h => not_agree [false, true] (by decide)
      ((sees_iff_agree (orderedQ n).reverse_follows (crossedQ n').reverse_follows o.reverse c.reverse).mp h)⟩

/-- **Only the whole pair tells `lateXY` and `lateYX` apart.** -/
theorem whole_tells (n n' : Nat) :
    ¬ SeesSame (Own.outputs Bits) coinSites (lateXYW.L n Supply.root) (Own.outputs Bits) coinSites
      (lateYXW.L n' Supply.root) ∧
    SeesSame (Own.outputs Bit) coinSites (lateXYF.L n Supply.root) (Own.outputs Bit) coinSites
      (lateYXF.L n' Supply.root) ∧
    SeesSame (Own.outputs Bit) coinSites (lateXYS.L n Supply.root) (Own.outputs Bit) coinSites
      (lateYXS.L n' Supply.root) ∧
    SeesSame (Own.outputs Bits) coinSites (lateXYR.L n Supply.root) (Own.outputs Bits) coinSites
      (lateYXR.L n' Supply.root) := by
  have o : Origins coinSites lateXY := tosses_origins rfl
  have c : Origins coinSites lateYX := tosses_origins rfl
  exact ⟨fun h => not_agree [false, true] (by decide)
      ((sees_iff_agree (lateXYQ n).whole_follows (lateYXQ n').whole_follows o c).mp h),
    (sees_iff_agree (lateXYQ n).first_follows (lateYXQ n').first_follows o.fst c.fst).mpr
      (agree_of_bound 1 (by decide)),
    (sees_iff_agree (lateXYQ n).second_follows (lateYXQ n').second_follows o.snd c.snd).mpr
      (agree_of_bound 2 (by decide)),
    (sees_iff_agree (lateXYQ n).reverse_follows (lateYXQ n').reverse_follows o.reverse c.reverse).mpr
      (agree_of_bound 2 (by decide))⟩

/-- **Without the supplied places the other queries tell them apart too**: seen by identities, the whole pairs of
`ordered` and `crossed` differ at the first request. So identities show more here than any source client gets. -/
theorem identities_tell (n n' : Nat) : ¬ SeesSame (Own.outputs Bits) (id : ID → ID) (orderedW.L n Supply.root)
    (Own.outputs Bits) id (crossedW.L n' Supply.root) := fun h => by
  have h := h []
  cases n <;> cases n' <;> exact nomatch h

/-- The coins of step REP5's terms, as two written choices with a place each. -/
def written (t : Tm Coins Bits) : Tm [] Bits := .letS (coin 1) (.letS (coin 2) t)
/-- **Two written choices have two places**, and then the whole pair tells the two orders apart, and so does the first
projection. The reverse test isn't needed for this pair. -/
theorem apart_places :
    ¬ Agree (written (.pair (andThen REP5Independent.x REP5Independent.y) (drop REP5Independent.x)))
      (written (.pair (andThen REP5Independent.y REP5Independent.x) (drop REP5Independent.x))) ∧
    ¬ Agree (.fst (written (.pair (andThen REP5Independent.x REP5Independent.y) (drop REP5Independent.x))))
      (.fst (written (.pair (andThen REP5Independent.y REP5Independent.x) (drop REP5Independent.x)))) :=
  ⟨not_agree [] (by decide), not_agree [] (by decide)⟩

/-! ## One written choice, demanded or not -/

@[logic] def bothW : Bool × Bool := let x := (false <|> false); (x, x)
@[logic] def bothF : Bool := match (let x := (false <|> false); (x, x)) with | (a, _) => a
@[logic] def bothS : Bool := match (let x := (false <|> false); (x, x)) with | (_, b) => b
@[logic] def bothR : Bool × Bool := let p := (let x := (false <|> false); (x, x)); (p.2, p.1)
#guard_msgs (drop info) in
#logic_follows_match bothW against both as follows
#guard_msgs (drop info) in
#logic_follows_match bothF against (.fst both) as follows
#guard_msgs (drop info) in
#logic_follows_match bothS against (.snd both) as follows
#guard_msgs (drop info) in
#logic_follows_match bothR against (.letS both backward) as follows

@[logic] def secondW : Bool × Bool := (false, false <|> false)
@[logic] def secondF : Bool := match ((false, false <|> false)) with | (a, _) => a
@[logic] def secondS : Bool := match ((false, false <|> false)) with | (_, b) => b
@[logic] def secondR : Bool × Bool := let p := ((false, false <|> false)); (p.2, p.1)
#guard_msgs (drop info) in
#logic_follows_match secondW against second as follows
#guard_msgs (drop info) in
#logic_follows_match secondF against (.fst second) as follows
#guard_msgs (drop info) in
#logic_follows_match secondS against (.snd second) as follows
#guard_msgs (drop info) in
#logic_follows_match secondR against (.letS second backward) as follows

@[logic] def firstW : Bool × Bool := (false <|> false, false)
@[logic] def firstF : Bool := match ((false <|> false, false)) with | (a, _) => a
@[logic] def firstS : Bool := match ((false <|> false, false)) with | (_, b) => b
@[logic] def firstR : Bool × Bool := let p := ((false <|> false, false)); (p.2, p.1)
#guard_msgs (drop info) in
#logic_follows_match firstW against first as follows
#guard_msgs (drop info) in
#logic_follows_match firstF against (.fst first) as follows
#guard_msgs (drop info) in
#logic_follows_match firstS against (.snd first) as follows
#guard_msgs (drop info) in
#logic_follows_match firstR against (.letS first backward) as follows

theorem both_origins : Origins oneSite both :=
  origins_of fun
    | 0, [], _, _, h => h
    | 0, _ :: _, _, _, h => nomatch h
    | _ + 1, _, _, hk, _ => absurd (Nat.lt_of_succ_lt_succ hk) (Nat.not_lt_zero _)
theorem second_origins : Origins oneSite second :=
  origins_of fun
    | 0, [], _, _, h => h
    | 0, _ :: _, _, _, h => nomatch h
    | _ + 1, _, _, hk, _ => absurd (Nat.lt_of_succ_lt_succ hk) (Nat.not_lt_zero _)
theorem first_origins : Origins oneSite first :=
  origins_of fun
    | 0, [], _, _, h => h
    | 0, _ :: _, _, _, h => nomatch h
    | _ + 1, _, _, hk, _ => absurd (Nat.lt_of_succ_lt_succ hk) (Nat.not_lt_zero _)

/-- **Only the first projection tells `both` and `second` apart**, and only the second `both` and `first`. -/
theorem projections_tell (n n' : Nat) :
    (SeesSame (Own.outputs Bits) oneSite (bothW.L n Supply.root) (Own.outputs Bits) oneSite
        (secondW.L n' Supply.root) ∧
      ¬ SeesSame (Own.outputs Bit) oneSite (bothF.L n Supply.root) (Own.outputs Bit) oneSite
        (secondF.L n' Supply.root) ∧
      SeesSame (Own.outputs Bit) oneSite (bothS.L n Supply.root) (Own.outputs Bit) oneSite
        (secondS.L n' Supply.root) ∧
      SeesSame (Own.outputs Bits) oneSite (bothR.L n Supply.root) (Own.outputs Bits) oneSite
        (secondR.L n' Supply.root)) ∧
    (SeesSame (Own.outputs Bits) oneSite (bothW.L n Supply.root) (Own.outputs Bits) oneSite
        (firstW.L n' Supply.root) ∧
      SeesSame (Own.outputs Bit) oneSite (bothF.L n Supply.root) (Own.outputs Bit) oneSite
        (firstF.L n' Supply.root) ∧
      ¬ SeesSame (Own.outputs Bit) oneSite (bothS.L n Supply.root) (Own.outputs Bit) oneSite
        (firstS.L n' Supply.root) ∧
      SeesSame (Own.outputs Bits) oneSite (bothR.L n Supply.root) (Own.outputs Bits) oneSite
        (firstR.L n' Supply.root)) := by
  have b := both_origins
  have s := second_origins
  have f := first_origins
  exact ⟨⟨(sees_iff_agree (bothW.follows n) (secondW.follows n') b s).mpr needs_fst.1,
      fun h => needs_fst.2.1 ((sees_iff_agree (bothF.follows n) (secondF.follows n') b.fst s.fst).mp h),
      (sees_iff_agree (bothS.follows n) (secondS.follows n') b.snd s.snd).mpr needs_fst.2.2.1,
      (sees_iff_agree (bothR.follows n) (secondR.follows n') b.reverse s.reverse).mpr needs_fst.2.2.2⟩,
    (sees_iff_agree (bothW.follows n) (firstW.follows n') b f).mpr needs_snd.1,
    (sees_iff_agree (bothF.follows n) (firstF.follows n') b.fst f.fst).mpr needs_snd.2.1,
    fun h => needs_snd.2.2.1 ((sees_iff_agree (bothS.follows n) (firstS.follows n') b.snd f.snd).mp h),
    (sees_iff_agree (bothR.follows n) (firstR.follows n') b.reverse f.reverse).mpr needs_snd.2.2.2⟩

/-! ## Exchanged places -/

/-- `(coin, coin)` with its labels exchanged. -/
def relabelled : Tm [] Bits := .pair (coin 2) (coin 1)

@[logic] def twoW : Bool × Bool := (false <|> true, false <|> true)
@[logic] def twoF : Bool := match ((false <|> true, false <|> true)) with | (a, _) => a
@[logic] def twoS : Bool := match ((false <|> true, false <|> true)) with | (_, b) => b
@[logic] def twoR : Bool × Bool := let p := ((false <|> true, false <|> true)); (p.2, p.1)
#guard_msgs (drop info) in
#logic_follows_match twoW against p5 as follows
#guard_msgs (drop info) in
#logic_follows_match twoF against (.fst p5) as follows
#guard_msgs (drop info) in
#logic_follows_match twoS against (.snd p5) as follows
#guard_msgs (drop info) in
#logic_follows_match twoR against (.letS p5 backward) as follows

/-- **The same four generated queries follow both terms.** -/
def twoQ (n : Nat) : Queries p5 n :=
  ⟨twoW.L, twoF.L, twoS.L, twoR.L, twoW.follows n, twoF.follows n, twoS.follows n, twoR.follows n⟩
def relabelledQ (n : Nat) : Queries relabelled n :=
  ⟨twoW.L, twoF.L, twoS.L, twoR.L, (follows_labels rfl).mp (twoW.follows n), (follows_labels rfl).mp (twoF.follows n),
    (follows_labels rfl).mp (twoS.follows n), (follows_labels rfl).mp (twoR.follows n)⟩

/-- **The generated side shows less**: the two sources disagree in all four tests, and the generated programs are the
same, so without places nothing tells the two apart, in any generated context. -/
theorem exchange (n : Nat) : (∀ {β : Type} (P : ID → β), SeesSame (Own.outputs Bits) P ((twoQ n).whole n Supply.root)
      (Own.outputs Bits) P ((relabelledQ n).whole n Supply.root)) ∧
    ¬ Agree p5 relabelled ∧ ¬ Agree (.fst p5) (.fst relabelled) ∧ ¬ Agree (.snd p5) (.snd relabelled) ∧
    ¬ Agree (.letS p5 backward) (.letS relabelled backward) :=
  ⟨fun _ _ => rfl, not_agree [] (by decide), not_agree [] (by decide), not_agree [] (by decide),
    not_agree [] (by decide)⟩

/-- **No map from identities has the places of every source.** So it is an input for each program. -/
theorem no_common_origins : ¬ ∃ P, ∀ e : Tm [] Bits, Origins P e := fun ⟨_, h⟩ =>
  nomatch (h p5 (.prog [0]) 1 rfl).symm.trans (h relabelled (.prog [0]) 2 rfl)

/-- A choice that nothing demands, and then `outside`'s pair. -/
def later : Tm [] Bits := .snd (.pair (coin 9) REP11Queries.outside)
set_option linter.unusedVariables false in
@[logic] def laterW : Bool × Bool := let p := (false <|> true, (false, false) <|> (true, true)); p.2
#guard_msgs (drop info) in
#logic_follows_match laterW against later as follows
/-- **And it shows more**: these two sources agree, and their identities differ. So agreement by identities neither
follows from agreement of the sources nor gives it (`exchange`). -/
theorem identities_more (n n' : Nat) : Agree later REP11Queries.outside ∧
    ¬ SeesSame (Own.outputs Bits) (id : ID → ID) (laterW.L n Supply.root) (Own.outputs Bits) id
      (REP11Queries.outW.L n' Supply.root) := by
  refine ⟨agree_of_bound 1 (by decide), fun h => ?_⟩
  have h := h []
  cases n <;> cases n' <;> exact nomatch h

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP11Witnesses.reverse_tells' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reverse_tells
/-- info: 'Cleap.Tests.REP11Witnesses.projections_tell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms projections_tell

end Cleap.Tests.REP11Witnesses
