-- (no import of Cleap)

/-!
# S3: import-only compatibility (TASK-3y)

Ordinary Lean: definitions, a structure, an inductive type, a mutual block, `where` clauses,
`let rec`, attributes such as `@[simp]` and `@[inline]`, `instance`, `theorem`, `<|>` and
identifiers named `logic`. `CleapCompat/With.lean` and `CleapCompat/Without.lean` are identical
below their imports (checked by `scripts/check-compat.sh`), and both pin the same `#print`
output, so the declarations elaborate identically with and without `import Cleap`.
-/

namespace Compat

def logic : Nat := 1

structure Pt where
  x : Nat
  y : Nat
  deriving Repr, DecidableEq

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  deriving Repr

@[inline] def area : Shape → Nat
  | .circle r => 3 * r * r
  | .rect w h => w * h

@[simp] theorem area_rect (w h : Nat) : area (.rect w h) = w * h := rfl

mutual
  def ev : Nat → Bool
    | 0 => true
    | n + 1 => od n
  def od : Nat → Bool
    | 0 => false
    | n + 1 => ev n
end

def sumTo (n : Nat) : Nat := go n 0
where
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + k + 1)

def countdown (n : Nat) : List Nat :=
  let rec loop : Nat → List Nat
    | 0 => [0]
    | k + 1 => (k + 1) :: loop k
  loop n

instance : Inhabited Pt := ⟨⟨0, 0⟩⟩

def firstSome (a b : Option Nat) : Option Nat := a <|> b

def useLogic (logic : Nat) : Nat := logic + Compat.logic

attribute [simp] ev

example : sumTo 3 = 6 := by decide
example : area (.rect 2 3) = 6 := by simp
example : ev 4 = true := by simp [od]

end Compat

/--
info: def Compat.area : Compat.Shape → Nat :=
fun x =>
  match x with
  | Compat.Shape.circle r => 3 * r * r
  | Compat.Shape.rect w h => w * h
-/
#guard_msgs in #print Compat.area

/--
info: def Compat.sumTo : Nat → Nat :=
fun n => Compat.sumTo.go n 0
-/
#guard_msgs in #print Compat.sumTo

/--
info: def Compat.countdown : Nat → List Nat :=
fun n => Compat.countdown.loop n
-/
#guard_msgs in #print Compat.countdown

/--
info: def Compat.firstSome : Option Nat → Option Nat → Option Nat :=
fun a b => a <|> b
-/
#guard_msgs in #print Compat.firstSome

/--
info: def Compat.useLogic : Nat → Nat :=
fun logic => logic + Compat.logic
-/
#guard_msgs in #print Compat.useLogic

/--
info: structure Compat.Pt : Type
number of parameters: 0
fields:
  Compat.Pt.x : Nat
  Compat.Pt.y : Nat
constructor:
  Compat.Pt.mk (x y : Nat) : Compat.Pt
-/
#guard_msgs in #print Compat.Pt

/-- info: Compat.area_rect (w h : Nat) : Compat.area (Compat.Shape.rect w h) = w * h -/
#guard_msgs in #check Compat.area_rect

/-- info: 'Compat.ev' does not depend on any axioms -/
#guard_msgs in #print axioms Compat.ev

/-- info: { x := 1, y := 2 } -/
#guard_msgs in #eval (⟨1, 2⟩ : Compat.Pt)
