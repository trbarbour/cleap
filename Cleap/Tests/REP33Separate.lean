import Cleap.Bridge.REP29Decide
import Cleap.Tests.REP27Env

/-!
# Step REP33, tests: the search program and Lean mean the same by "a test tells these pieces apart"

doc/TASK-LEAN-AFTER-625.md; results in doc/reports/REPORT-REP33.md. `scripts/rep33/separate.rs` looks for two pieces
that agree in 23 of the 26 orders of `fields_iff` and differ in one of the other three. It has a semantics of its own.
This module translates its environments and pieces to source programs (`EnvData.tm`, `PieceData.tm`) and compares its
verdicts with those of Lean, on all 26 orders.

* `found_right`, `two_first`, `two_second`: pairs that the controls of the search found.
* `nearMiss_right`: with one of the 23 orders left out, an order in question does tell a pair apart.
* `sampled_right`, `sampledPlaces_right`: pairs from random environments, with the set of orders that tell them apart.

No theorem here is about all pairs. The module uses only REP29's 26 orders, and no argument that 23 are enough.
-/

namespace Cleap.Tests.REP33Separate

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (toss thenDo Fields)

/-! ## The data of the search as source programs -/

/-- A field: it asks for shared coins, one after another, and then gives a bit. -/
inductive FieldData where
  | is (b : Bool)
  | ask (coin : Fin 3) (no yes : FieldData)

/-- Three shared coins, the first one `0`. -/
abbrev Coins : Ctx := [.shared Bit, .shared Bit, .shared Bit]

def coin : Fin 3 → Tm Coins Bit
  | 0 => .var (.there (.there .here))
  | 1 => .var (.there .here)
  | 2 => .var .here

def FieldData.tm : FieldData → Tm Coins Bit
  | .is b => .lit b
  | .ask c no yes => .ite (coin c) no.tm yes.tm

structure EnvData where
  fst : FieldData
  snd : FieldData
  thd : FieldData

/-- A coin of the environment. With `places` a client can tell whose coin was tossed. -/
def coinAt {Γ : Ctx} (places : Bool) (n : Nat) : Tm Γ Bit := if places then .choice (n + 2) (.lit false) (.lit true) else toss

/-- `let c₀ := toss; let c₁ := toss; let c₂ := toss; e`. A coin that no field asks for is never tossed. -/
def withCoins {a : Ty} (places : Bool) (e : Tm Coins a) : Tm [] a :=
  .letS (coinAt places 0) (.letS (coinAt places 1) (.letS (coinAt places 2) e))

def EnvData.tm (places : Bool) (d : EnvData) : Tm [] Fields :=
  withCoins places (.pair d.fst.tm (.pair d.snd.tm d.thd.tm))

abbrev Piece : Type := Tm [.shared Fields] Bit

/-- A piece: a result, a coin of its own, or a field of the environment, and then what it does by the answer. -/
inductive PieceData where
  | gives (b : Bool)
  | toss (no yes : PieceData)
  | field (f : Fin 3) (no yes : PieceData)

def field : Fin 3 → Piece
  | 0 => .fst (.var .here)
  | 1 => .fst (.snd (.var .here))
  | 2 => .snd (.snd (.var .here))

def PieceData.tm : PieceData → Piece
  | .gives b => .lit b
  | .toss no yes => .ite REP27Env.toss no.tm yes.tm
  | .field f no yes => .ite (REP33Separate.field f) no.tm yes.tm

/-! ## The comparison -/

abbrev x₁ : Leaf Fields := .fst .bit
abbrev x₂ : Leaf Fields := .snd (.fst .bit)
abbrev x₃ : Leaf Fields := .snd (.snd .bit)

/-- The fields before the result, and those after it. -/
abbrev Order : Type := List (Leaf Fields) × List (Leaf Fields)

/-- What the search program says: these orders tell the two pieces apart, and no other of the 26. -/
structure Row where
  env : EnvData
  one : PieceData
  two : PieceData
  differ : List Order

/-- **Lean says the same as the search program.** -/
def Row.Right (places : Bool) (r : Row) : Prop := (∀ o ∈ r.differ, o ∈ orders Fields) ∧
  ∀ o ∈ orders Fields, SameOn (r.env.tm places) r.one.tm r.two.tm (order o.1 o.2) ↔ o ∉ r.differ

def Row.check (places : Bool) (r : Row) : Bool := r.differ.all (fun o => decide (o ∈ orders Fields)) &&
  (orders Fields).all fun o => sameWhole (r.env.tm places) r.one.tm r.two.tm o.1 o.2 == !decide (o ∈ r.differ)

theorem Row.check_sound {places : Bool} {r : Row} (h : r.check places = true) : r.Right places := by
  obtain ⟨h₀, h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun o ho => of_decide_eq_true (List.all_eq_true.mp h₀ o ho), fun o ho => ?_⟩
  have h := eq_of_beq (List.all_eq_true.mp h o ho)
  rw [← sameWhole_iff, h, Bool.not_eq_true', decide_eq_false_iff_not]

theorem all_right {places : Bool} {rows : List Row} (h : rows.all (Row.check places) = true) :
    ∀ r ∈ rows, r.Right places :=
  fun r hr => Row.check_sound (List.all_eq_true.mp h r hr)

/-! ## The controls of the search

Each pair is told apart by one order only, so that order can't be left out (REP29's `needed` has such a pair for each of
the 23). The search found these with at most three questions in a row. -/

def found : List Row := [
  ⟨⟨.ask 0 (.is false) (.is false), .ask 0 (.ask 1 (.is false) (.is false)) (.ask 2 (.is false) (.is false)), .ask 1 (.ask 2 (.is false) (.is false)) (.ask 2 (.is true) (.is false))⟩,
    .field 0 (.toss (.gives true) (.gives true)) (.toss (.gives true) (.gives true)),
    .toss (.field 0 (.gives true) (.gives true)) (.field 0 (.gives true) (.gives true)),
    [([], [x₂, x₃])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 1 (.is false) (.is true)), .ask 2 (.ask 1 (.is false) (.is false)) (.ask 1 (.is false) (.is false))⟩,
    .field 2 (.field 1 (.gives true) (.gives true)) (.field 1 (.gives true) (.gives true)),
    .field 1 (.field 2 (.gives true) (.gives true)) (.field 2 (.gives true) (.gives true)),
    [([x₁], [x₂])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is false) (.is false)), .ask 2 (.ask 1 (.is false) (.is true)) (.ask 1 (.is false) (.is true))⟩,
    .field 2 (.field 1 (.gives true) (.gives true)) (.field 1 (.gives true) (.gives true)),
    .field 1 (.field 2 (.gives true) (.gives true)) (.field 2 (.gives true) (.gives true)),
    [([x₁], [x₃])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is false) (.is false)), .ask 0 (.ask 2 (.is false) (.is true)) (.is true), .ask 2 (.ask 1 (.is false) (.is true)) (.ask 1 (.is false) (.is true))⟩,
    .field 2 (.field 1 (.gives true) (.gives true)) (.field 1 (.gives true) (.gives true)),
    .field 0 (.field 2 (.gives true) (.gives true)) (.field 2 (.gives true) (.gives true)),
    [([x₂], [x₃])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is false) (.is false)), .ask 1 (.ask 0 (.is false) (.is false)) (.ask 0 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is false)) (.ask 0 (.is false) (.is false))⟩,
    .field 0 (.toss (.gives false) (.gives false)) (.toss (.gives false) (.gives false)),
    .toss (.field 1 (.gives false) (.gives false)) (.field 1 (.gives false) (.gives false)),
    [([x₃], [x₂])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is false) (.is true)), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 0 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is true)) (.ask 0 (.is false) (.is true))⟩,
    .toss (.field 0 (.field 2 (.gives true) (.gives false)) (.field 2 (.gives false) (.gives false))) (.field 0 (.field 2 (.gives true) (.gives false)) (.field 2 (.gives false) (.gives false))),
    .field 2 (.toss (.gives true) (.gives true)) (.field 0 (.toss (.gives false) (.gives false)) (.toss (.gives false) (.gives false))),
    [([x₃], [x₁])]⟩]

theorem found_right : ∀ r ∈ found, r.Right false := all_right (by decide +kernel)

/-- With the order `y` left out of the 23, an order in question does find a pair: `(y, x₃)` and `y` alone differ. -/
def nearMiss : List Row := [
  ⟨⟨.ask 0 (.is false) (.is false), .ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is false) (.is false)), .ask 2 (.is false) (.ask 0 (.is false) (.is false))⟩,
    .field 2 (.toss (.gives false) (.gives false)) (.toss (.gives false) (.gives false)),
    .toss (.field 2 (.gives false) (.gives false)) (.field 2 (.gives false) (.gives false)),
    [([], []), ([], [x₃])]⟩]

theorem nearMiss_right : ∀ r ∈ nearMiss, r.Right false := all_right (by decide +kernel)

/-! ### REP27's two fields -/

/-- `if x₁ then (x₂; true) else (x₂; true)`, and the same with the fields in the other order. -/
def first : Tm [.shared Bits] Bit := thenDo REP27Env.x₁ (thenDo REP27Env.x₂ (.lit true))
def second : Tm [.shared Bits] Bit := thenDo REP27Env.x₂ (thenDo REP27Env.x₁ (.lit true))

/-- Of the eight orders for two fields, only these tell the two pieces apart. -/
def TwoFields (d : Tm [] Bits) (differ : List (List (Leaf Bits) × List (Leaf Bits))) : Prop :=
  ∀ o ∈ orders Bits, SameOn d first second (order o.1 o.2) ↔ o ∉ differ

theorem two_fields {d : Tm [] Bits} {differ : List (List (Leaf Bits) × List (Leaf Bits))}
    (h : ((orders Bits).all fun o => sameWhole d first second o.1 o.2 == !decide (o ∈ differ)) = true) :
    TwoFields d differ := fun o ho => by
  have h := eq_of_beq (List.all_eq_true.mp h o ho)
  rw [← sameWhole_iff, h, Bool.not_eq_true', decide_eq_false_iff_not]

/-- **With two fields the result and then one field is needed**, for either field. With three fields these are the
orders in question. -/
theorem two_first : TwoFields (withCoins false (.pair (FieldData.ask 0 (.is false) (.is true)).tm
    (FieldData.ask 1 (.is false) (.ask 0 (.is false) (.is false))).tm)) [([], [.fst .bit])] :=
  two_fields (by decide +kernel)

theorem two_second : TwoFields (withCoins false (.pair (FieldData.ask 0 (.is false) (.is false)).tm
    (FieldData.ask 1 (.is false) (.is true)).tm)) [([], [.snd .bit])] :=
  two_fields (by decide +kernel)

/-! ## Pairs from random environments -/

def sampled : List Row := [
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 2 (.is false) (.is true)), .ask 2 (.ask 0 (.is false) (.is true)) (.is false), .ask 2 (.ask 0 (.is false) (.is true)) (.is true)⟩,
    .field 0 (.gives false) (.gives false),
    .field 0 (.field 1 (.gives false) (.gives false)) (.gives false),
    [([], []), ([], [x₁]), ([x₁], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 2 (.is false) (.is true)), .ask 2 (.ask 0 (.is false) (.is true)) (.is false), .ask 2 (.ask 0 (.is false) (.is true)) (.is true)⟩,
    .gives false,
    .field 1 (.field 0 (.gives false) (.gives false)) (.gives false),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₂]), ([x₁], []), ([x₂], []), ([x₂], [x₃]), ([x₃], []), ([x₃], [x₂]), ([x₂, x₃], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 2 (.is false) (.is true)), .ask 2 (.ask 0 (.is false) (.is true)) (.is false), .ask 2 (.ask 0 (.is false) (.is true)) (.is true)⟩,
    .field 0 (.toss (.gives false) (.gives false)) (.toss (.gives false) (.gives false)),
    .toss (.gives false) (.field 1 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₂], []), ([x₂], [x₁]), ([x₂], [x₃]), ([x₃], []), ([x₃], [x₁]), ([x₃], [x₂]), ([x₂, x₃], []), ([x₂, x₃], [x₁])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is true) (.is true)), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 2 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is true)) (.ask 1 (.is true) (.is true))⟩,
    .field 2 (.gives false) (.gives false),
    .field 2 (.gives false) (.field 1 (.gives false) (.gives false)),
    [([], []), ([], [x₃]), ([x₃], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is true) (.is true)), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 2 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is true)) (.ask 1 (.is true) (.is true))⟩,
    .field 2 (.toss (.gives false) (.gives false)) (.toss (.gives false) (.gives true)),
    .toss (.field 2 (.gives false) (.gives false)) (.field 2 (.gives false) (.gives true)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₁]), ([x₂], [x₃]), ([x₁, x₂], [x₃])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is true) (.is true)), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 2 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is true)) (.ask 1 (.is true) (.is true))⟩,
    .field 0 (.toss (.gives false) (.gives true)) (.toss (.gives false) (.gives true)),
    .field 2 (.toss (.gives false) (.gives true)) (.toss (.gives false) (.gives true)),
    [([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₁]), ([x₂], [x₃]), ([x₁, x₂], []), ([x₁, x₂], [x₃]), ([x₃], []), ([x₃], [x₁]), ([x₃], [x₂]), ([x₂, x₃], []), ([x₂, x₃], [x₁])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is false) (.is false)), .ask 0 (.ask 2 (.is false) (.is true)) (.ask 2 (.is false) (.is true)), .ask 1 (.ask 2 (.is false) (.is false)) (.ask 0 (.is true) (.is true))⟩,
    .field 1 (.gives false) (.gives false),
    .field 1 (.gives false) (.field 0 (.gives false) (.gives false)),
    [([], []), ([], [x₂]), ([x₂], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is false) (.is false)), .ask 0 (.ask 2 (.is false) (.is true)) (.ask 2 (.is false) (.is true)), .ask 1 (.ask 2 (.is false) (.is false)) (.ask 0 (.is true) (.is true))⟩,
    .field 2 (.toss (.gives false) (.gives false)) (.toss (.gives false) (.gives false)),
    .toss (.gives false) (.field 0 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₂], []), ([x₂], [x₃]), ([x₃], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is false) (.is false)), .ask 0 (.ask 2 (.is false) (.is true)) (.ask 2 (.is false) (.is true)), .ask 1 (.ask 2 (.is false) (.is false)) (.ask 0 (.is true) (.is true))⟩,
    .toss (.gives false) (.gives false),
    .field 2 (.toss (.gives false) (.gives false)) (.field 1 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₂], []), ([x₂], [x₁]), ([x₂], [x₃]), ([x₁, x₂], []), ([x₁, x₂], [x₃]), ([x₃], [x₂]), ([x₁, x₃], [x₂]), ([x₂, x₃], []), ([x₂, x₃], [x₁]), ([x₁, x₂, x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is true), .ask 0 (.is false) (.is true), .ask 1 (.ask 2 (.is false) (.is false)) (.ask 0 (.is true) (.is false))⟩,
    .gives false,
    .field 0 (.gives false) (.gives false),
    [([], []), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is true), .ask 0 (.is false) (.is true), .ask 1 (.ask 2 (.is false) (.is false)) (.ask 0 (.is true) (.is false))⟩,
    .gives false,
    .field 2 (.field 0 (.gives false) (.gives false)) (.gives false),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([x₁], []), ([x₁], [x₂]), ([x₂], []), ([x₂], [x₁]), ([x₁, x₂], []), ([x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is true), .ask 0 (.is false) (.is true), .ask 1 (.ask 2 (.is false) (.is false)) (.ask 0 (.is true) (.is false))⟩,
    .toss (.gives false) (.gives false),
    .field 2 (.toss (.gives false) (.gives false)) (.toss (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₁]), ([x₂], [x₃]), ([x₁, x₂], []), ([x₁, x₂], [x₃])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is true)) (.ask 2 (.is false) (.is true)), .ask 0 (.ask 2 (.is false) (.is true)) (.ask 1 (.is true) (.is false)), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is true) (.is true))⟩,
    .field 0 (.field 2 (.gives false) (.gives false)) (.field 1 (.gives false) (.gives false)),
    .field 2 (.gives false) (.field 0 (.gives false) (.gives false)),
    [([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃, x₁]), ([], [x₃, x₂])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is true)) (.ask 2 (.is false) (.is true)), .ask 0 (.ask 2 (.is false) (.is true)) (.ask 1 (.is true) (.is false)), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is true) (.is true))⟩,
    .field 0 (.gives false) (.gives false),
    .field 1 (.gives false) (.field 0 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₃]), ([x₂], []), ([x₃], []), ([x₃], [x₁]), ([x₁, x₃], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is true)) (.ask 2 (.is false) (.is true)), .ask 0 (.ask 2 (.is false) (.is true)) (.ask 1 (.is true) (.is false)), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is true) (.is true))⟩,
    .field 1 (.toss (.gives false) (.gives false)) (.toss (.gives false) (.gives false)),
    .toss (.gives false) (.field 0 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₃]), ([x₃], []), ([x₃], [x₁]), ([x₃], [x₂]), ([x₁, x₃], []), ([x₁, x₃], [x₂]), ([x₂, x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is false) (.is true)), .ask 1 (.ask 0 (.is false) (.is false)) (.ask 2 (.is false) (.is true)), .ask 2 (.ask 1 (.is false) (.is true)) (.ask 0 (.is true) (.is true))⟩,
    .field 0 (.field 1 (.gives false) (.gives false)) (.field 1 (.gives false) (.gives false)),
    .field 1 (.field 0 (.gives false) (.gives false)) (.field 0 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is false) (.is true)), .ask 1 (.ask 0 (.is false) (.is false)) (.ask 2 (.is false) (.is true)), .ask 2 (.ask 1 (.is false) (.is true)) (.ask 0 (.is true) (.is true))⟩,
    .field 1 (.toss (.gives false) (.gives true)) (.toss (.gives true) (.gives false)),
    .toss (.field 1 (.gives false) (.gives true)) (.field 1 (.gives true) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₃], []), ([x₃], [x₁]), ([x₃], [x₂]), ([x₁, x₃], [x₂])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is false) (.is true)), .ask 1 (.ask 0 (.is false) (.is false)) (.ask 2 (.is false) (.is true)), .ask 2 (.ask 1 (.is false) (.is true)) (.ask 0 (.is true) (.is true))⟩,
    .field 2 (.gives false) (.gives false),
    .field 0 (.field 1 (.gives false) (.gives false)) (.gives false),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₁]), ([x₂], [x₃]), ([x₁, x₂], []), ([x₃], []), ([x₃], [x₁]), ([x₃], [x₂]), ([x₁, x₃], []), ([x₂, x₃], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is true)) (.is true), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 1 (.is false) (.is true)), .ask 2 (.ask 1 (.is false) (.is true)) (.ask 0 (.is true) (.is true))⟩,
    .field 0 (.field 2 (.gives false) (.gives false)) (.field 2 (.gives false) (.gives false)),
    .field 2 (.field 0 (.gives false) (.gives false)) (.field 0 (.gives false) (.gives false)),
    [([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is true)) (.is true), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 1 (.is false) (.is true)), .ask 2 (.ask 1 (.is false) (.is true)) (.ask 0 (.is true) (.is true))⟩,
    .field 0 (.field 2 (.gives false) (.gives true)) (.field 2 (.gives false) (.gives true)),
    .field 2 (.gives false) (.field 1 (.gives true) (.gives true)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₃]), ([x₃], []), ([x₃], [x₁]), ([x₁, x₃], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is true)) (.is true), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 1 (.is false) (.is true)), .ask 2 (.ask 1 (.is false) (.is true)) (.ask 0 (.is true) (.is true))⟩,
    .field 2 (.gives false) (.gives false),
    .toss (.field 1 (.gives false) (.gives false)) (.gives false),
    [([], []), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], [x₃]), ([x₂], [x₃]), ([x₁, x₂], [x₃]), ([x₃], []), ([x₃], [x₁]), ([x₃], [x₂]), ([x₁, x₃], []), ([x₁, x₃], [x₂]), ([x₂, x₃], []), ([x₂, x₃], [x₁]), ([x₁, x₂, x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is false)) (.ask 0 (.is true) (.is false))⟩,
    .gives false,
    .field 0 (.gives false) (.gives false),
    [([], []), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is false)) (.ask 0 (.is true) (.is false))⟩,
    .field 1 (.gives false) (.gives false),
    .field 2 (.gives false) (.gives false),
    [([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₁]), ([x₁, x₂], []), ([x₃], []), ([x₃], [x₁]), ([x₁, x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is false)) (.ask 0 (.is true) (.is false))⟩,
    .field 1 (.gives false) (.gives false),
    .toss (.gives false) (.gives false),
    [([], []), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], [x₂]), ([x₂], []), ([x₂], [x₁]), ([x₂], [x₃]), ([x₁, x₂], []), ([x₁, x₂], [x₃]), ([x₃], [x₂]), ([x₁, x₃], [x₂]), ([x₂, x₃], []), ([x₂, x₃], [x₁]), ([x₁, x₂, x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is true) (.is true)), .ask 1 (.ask 0 (.is false) (.is false)) (.ask 0 (.is true) (.is false)), .ask 2 (.ask 0 (.is false) (.is false)) (.ask 1 (.is true) (.is true))⟩,
    .gives false,
    .field 0 (.gives false) (.gives false),
    [([], []), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is true) (.is true)), .ask 1 (.ask 0 (.is false) (.is false)) (.ask 0 (.is true) (.is false)), .ask 2 (.ask 0 (.is false) (.is false)) (.ask 1 (.is true) (.is true))⟩,
    .field 0 (.field 2 (.gives false) (.gives false)) (.gives false),
    .field 2 (.field 0 (.gives false) (.gives false)) (.gives false),
    [([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₂], []), ([x₂], [x₁]), ([x₁, x₂], []), ([x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is true) (.is true)), .ask 1 (.ask 0 (.is false) (.is false)) (.ask 0 (.is true) (.is false)), .ask 2 (.ask 0 (.is false) (.is false)) (.ask 1 (.is true) (.is true))⟩,
    .field 2 (.gives false) (.gives false),
    .toss (.field 0 (.gives false) (.gives false)) (.gives false),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₃]), ([x₂], [x₃]), ([x₁, x₂], [x₃]), ([x₃], []), ([x₃], [x₁]), ([x₃], [x₂]), ([x₁, x₃], []), ([x₁, x₃], [x₂]), ([x₂, x₃], []), ([x₂, x₃], [x₁]), ([x₁, x₂, x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is false) (.is false)), .ask 2 (.ask 1 (.is false) (.is true)) (.ask 0 (.is true) (.is false))⟩,
    .field 1 (.gives false) (.gives false),
    .field 1 (.gives false) (.field 2 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₂]), ([], [x₂, x₁]), ([x₁], []), ([x₁], [x₂]), ([x₂], []), ([x₂], [x₁]), ([x₁, x₂], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is false) (.is false)), .ask 2 (.ask 1 (.is false) (.is true)) (.ask 0 (.is true) (.is false))⟩,
    .field 2 (.gives false) (.field 0 (.gives false) (.gives false)),
    .field 2 (.gives false) (.field 1 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₃]), ([x₃], []), ([x₃], [x₁]), ([x₃], [x₂]), ([x₁, x₃], []), ([x₂, x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is false) (.is false)), .ask 2 (.ask 1 (.is false) (.is true)) (.ask 0 (.is true) (.is false))⟩,
    .field 1 (.gives false) (.field 2 (.gives false) (.gives false)),
    .field 2 (.gives false) (.field 0 (.gives false) (.gives false)),
    [([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₁]), ([x₂], [x₃]), ([x₁, x₂], []), ([x₃], []), ([x₃], [x₁]), ([x₃], [x₂]), ([x₁, x₃], []), ([x₂, x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 1 (.is false) (.is false), .ask 2 (.is false) (.is false)⟩,
    .gives false,
    .field 2 (.gives false) (.gives false),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₂]), ([], [x₂, x₁]), ([x₁], []), ([x₁], [x₂]), ([x₂], []), ([x₂], [x₁]), ([x₁, x₂], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 1 (.is false) (.is false), .ask 2 (.is false) (.is false)⟩,
    .gives false,
    .field 0 (.field 1 (.gives false) (.gives false)) (.field 1 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₃]), ([x₃], []), ([x₃], [x₁]), ([x₃], [x₂]), ([x₁, x₃], []), ([x₂, x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 1 (.is false) (.is false), .ask 2 (.is false) (.is false)⟩,
    .field 0 (.field 1 (.gives false) (.gives false)) (.field 1 (.gives false) (.gives false)),
    .toss (.field 0 (.gives false) (.gives false)) (.field 2 (.gives false) (.gives false)),
    [([], [x₁]), ([], [x₁, x₂]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₂], []), ([x₂], [x₁]), ([x₂], [x₃]), ([x₁, x₂], []), ([x₁, x₂], [x₃]), ([x₃], []), ([x₃], [x₂]), ([x₁, x₃], [x₂]), ([x₂, x₃], []), ([x₂, x₃], [x₁]), ([x₁, x₂, x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 1 (.is false) (.is true), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 1 (.is false) (.is true))⟩,
    .field 0 (.gives false) (.gives false),
    .field 2 (.gives false) (.gives false),
    [([], []), ([], [x₁]), ([x₁], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 1 (.is false) (.is true), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 1 (.is false) (.is true))⟩,
    .field 1 (.gives false) (.gives true),
    .field 2 (.gives false) (.gives true),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₂], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.is false), .ask 1 (.is false) (.is true), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 1 (.is false) (.is true))⟩,
    .toss (.gives false) (.gives true),
    .field 2 (.toss (.gives false) (.gives true)) (.toss (.gives false) (.gives true)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₁]), ([x₂], [x₃])]⟩]

theorem sampled_right : ∀ r ∈ sampled, r.Right false := all_right (by decide +kernel)

/-- The same with a place for each coin of the environment. -/
def sampledPlaces : List Row := [
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.is false), .ask 0 (.ask 1 (.is false) (.is false)) (.is false), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 2 (.is true) (.is true))⟩,
    .gives false,
    .field 0 (.gives false) (.gives false),
    [([], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.is false), .ask 0 (.ask 1 (.is false) (.is false)) (.is false), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 2 (.is true) (.is true))⟩,
    .gives false,
    .field 2 (.gives false) (.gives false),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₂]), ([], [x₂, x₁]), ([x₁], []), ([x₁], [x₂]), ([x₂], []), ([x₂], [x₁]), ([x₁, x₂], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.is false), .ask 0 (.ask 1 (.is false) (.is false)) (.is false), .ask 0 (.ask 1 (.is false) (.is true)) (.ask 2 (.is true) (.is true))⟩,
    .toss (.gives false) (.gives false),
    .field 2 (.toss (.gives false) (.gives false)) (.toss (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₁]), ([x₂], [x₃]), ([x₁, x₂], []), ([x₁, x₂], [x₃])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is false) (.is true)), .ask 0 (.ask 1 (.is false) (.is false)) (.ask 2 (.is false) (.is true)), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is false) (.is true))⟩,
    .field 0 (.gives false) (.gives false),
    .field 0 (.gives false) (.field 1 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([x₁], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is false) (.is true)), .ask 0 (.ask 1 (.is false) (.is false)) (.ask 2 (.is false) (.is true)), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is false) (.is true))⟩,
    .field 1 (.field 2 (.gives false) (.gives false)) (.gives false),
    .field 2 (.gives false) (.field 1 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₂], []), ([x₃], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.ask 1 (.is false) (.is true)), .ask 0 (.ask 1 (.is false) (.is false)) (.ask 2 (.is false) (.is true)), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is false) (.is true))⟩,
    .gives false,
    .field 1 (.field 2 (.gives false) (.gives false)) (.gives false),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₁]), ([x₁, x₂], []), ([x₃], []), ([x₃], [x₁]), ([x₁, x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is false) (.is false)), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is false)) (.ask 1 (.is false) (.is true))⟩,
    .field 2 (.gives false) (.gives false),
    .field 2 (.field 0 (.gives false) (.gives false)) (.gives false),
    [([], []), ([], [x₃]), ([x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is false) (.is false)), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is false)) (.ask 1 (.is false) (.is true))⟩,
    .field 1 (.gives false) (.gives false),
    .field 2 (.field 1 (.gives false) (.gives false)) (.gives false),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₁]), ([x₁, x₂], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is false) (.is false)), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is false)) (.ask 1 (.is false) (.is true))⟩,
    .field 0 (.gives false) (.gives false),
    .field 1 (.gives false) (.gives false),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₃]), ([x₃], []), ([x₃], [x₁]), ([x₃], [x₂]), ([x₁, x₃], []), ([x₂, x₃], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.is true), .ask 0 (.ask 1 (.is false) (.is true)) (.is true), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is true) (.is false))⟩,
    .gives false,
    .field 0 (.gives false) (.gives false),
    [([], []), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₃], [])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.is true), .ask 0 (.ask 1 (.is false) (.is true)) (.is true), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is true) (.is false))⟩,
    .toss (.gives false) (.gives false),
    .field 0 (.toss (.gives false) (.gives false)) (.toss (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₃], []), ([x₃], [x₁]), ([x₃], [x₂])]⟩,
  ⟨⟨.ask 0 (.ask 1 (.is false) (.is false)) (.is true), .ask 0 (.ask 1 (.is false) (.is true)) (.is true), .ask 1 (.ask 0 (.is false) (.is true)) (.ask 2 (.is true) (.is false))⟩,
    .field 0 (.gives false) (.gives false),
    .field 2 (.gives false) (.gives false),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₂], []), ([x₂], [x₁]), ([x₁, x₂], []), ([x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is false) (.is false)), .ask 1 (.is false) (.ask 2 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is false)) (.is true)⟩,
    .field 1 (.gives false) (.gives false),
    .field 1 (.gives false) (.field 2 (.gives false) (.gives false)),
    [([], []), ([], [x₂]), ([x₂], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is false) (.is false)), .ask 1 (.is false) (.ask 2 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is false)) (.is true)⟩,
    .field 2 (.gives false) (.gives false),
    .field 1 (.field 2 (.gives false) (.gives false)) (.field 2 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₃], []), ([x₃], [x₁]), ([x₁, x₃], [])]⟩,
  ⟨⟨.ask 0 (.is false) (.ask 1 (.is false) (.is false)), .ask 1 (.is false) (.ask 2 (.is true) (.is true)), .ask 2 (.ask 0 (.is false) (.is false)) (.is true)⟩,
    .field 1 (.gives false) (.field 0 (.gives false) (.gives false)),
    .field 2 (.field 1 (.gives false) (.gives false)) (.field 1 (.gives false) (.gives false)),
    [([], []), ([], [x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂]), ([], [x₂, x₁]), ([], [x₂, x₃]), ([], [x₃]), ([], [x₃, x₁]), ([], [x₃, x₂]), ([x₁], []), ([x₁], [x₂]), ([x₁], [x₃]), ([x₂], []), ([x₂], [x₁]), ([x₂], [x₃]), ([x₁, x₂], []), ([x₃], []), ([x₃], [x₂]), ([x₂, x₃], [])]⟩]

theorem sampledPlaces_right : ∀ r ∈ sampledPlaces, r.Right true := all_right (by decide +kernel)

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP33Separate.found_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms found_right
/-- info: 'Cleap.Tests.REP33Separate.nearMiss_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nearMiss_right
/-- info: 'Cleap.Tests.REP33Separate.two_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_first
/-- info: 'Cleap.Tests.REP33Separate.two_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_second
/-- info: 'Cleap.Tests.REP33Separate.sampled_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sampled_right
/-- info: 'Cleap.Tests.REP33Separate.sampledPlaces_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sampledPlaces_right

end Cleap.Tests.REP33Separate
