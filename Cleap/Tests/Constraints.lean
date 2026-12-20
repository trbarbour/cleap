import Cleap.Tests.Basic
import Cleap.Std.Add
open Cleap.Std (N)

/-!
# Cleap.Tests.Constraints: `=:=`, `&>` and queries (TASK-3i I2)

Inside a logic definition, `a =:= b` lifts to `KicsLean.unify` at a fresh site and `b &> x` to
`KicsLean.ensure.L`; the generated `Bool.L` crosses to the reference `KicsLean.Bool.L` through
the connection (J1). A query is a `@[logic] def` with no parameters; its lift is a
`KicsLean.Program`.

* Q1: the milestone query `(add x y =:= two) &> x` lifts, is a `Program`, and the real search
  reports `0`, `1`, `2`.
* Q2: the generated query is the hand-composed one (`q.L` unfolds to `ensure.L`/`unify`).
* Q3: parsing and precedence (`=:=` at `=`, `&>` looser and right-associative).
* Q4: `=:=` at a type that isn't connected is rejected with a message.
* Q5: `=:=` on Booleans, and nested guards.
* Q6: outside logic declarations the operators are not tokens.
-/

namespace Cleap.Tests.Constraints

open Cleap.Tests

-- `Cleap.Std.add`: `Cleap.Std.Add` (step E3.1; `Cleap.Tests.Constraints.add`, this namespace, until step E11.3).

/-! ## Q1: the milestone query -/

@[logic] def q : N :=
  let x : N := free
  let y : N := free
  (Cleap.Std.add x y =:= .succ (.succ .zero)) &> x

/-- The lift of a query is a `Program`. -/
example : KicsLean.Program N.L := q.L

/-- The values of the answers, as user values (ground answers only). -/
def values (r : KicsLean.Result N.L) : List (Option N) :=
  r.answers.map fun a => (KicsLean.N.L.toNat? (N.L.toRef a.value)).map N.L.ofVal

#guard values (KicsLean.searchAt q.L 8) = [some (n 0), some (n 1), some (n 2)]
#guard !(KicsLean.searchAt q.L 8).flags.narrowingCut

/-- The kernel computes the same search result. -/
theorem q_search8 :
    values (KicsLean.searchAt q.L 8) = [some (n 0), some (n 1), some (n 2)] := by decide +kernel

/-! ## Q2: the generated query is the hand-composed one -/

/-- `q.L` is `ensure.L n (unify s₂ (add.L n x y) 2) x` over two fresh holes; the Boolean
crossing `toRef (ofRef b)` cancels by the generated round trip. -/
theorem q_eq (lvl : Nat) (s : KicsLean.Supply) :
    q.L lvl s = KicsLean.ensure.L lvl
      (KicsLean.unify (Cleap.Supply.site 2 s)
        (Cleap.Std.add.L lvl (.hole (Cleap.Supply.idAt 0 s)) (.hole (Cleap.Supply.idAt 1 s)))
        (.succ (.succ .zero)))
      (.hole (Cleap.Supply.idAt 0 s)) := by
  simp only [q.L, _root_.Bool.L.toRef_ofRef]; rfl

/-! ## Q3: parsing and precedence -/

/-- `a =:= b &> a` reads `(a =:= b) &> a`. -/
@[logic] def same (a b : N) : N := a =:= b &> a

/-- `c₁ &> c₂ &> x` reads `c₁ &> (c₂ &> x)`, with `add x y =:= z` reading `(add x y) =:= z`. -/
@[logic] def double2 : N :=
  let x : N := free
  Cleap.Std.add x x =:= .succ (.succ .zero) &> x =:= .succ .zero &> x

#guard values (KicsLean.searchAt (fun lvl s => same.L lvl s (N.L.succ N.L.zero) (N.L.succ N.L.zero)) 2)
  = [some (n 1)]
#guard values (KicsLean.searchAt (fun lvl s => same.L lvl s (N.L.succ N.L.zero) N.L.zero) 2) = []
#guard values (KicsLean.searchAt double2.L 6) = [some (n 1)]

/-! ## Q6: the operators exist only inside `@[logic]` declarations

Outside, `=:=` and `&>` are not tokens: they don't parse, and other syntax that writes `=`
then `:=` adjacently keeps its meaning. Collisions with another library's operators are in
`Cleap/Tests/Operators.lean`. -/

open Lean Elab Command in
/-- A term fails to parse in the current environment. -/
def noParse (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `term src with
  | .ok stx => throwError "parsed outside a logic definition: {stx}"
  | .error _ => pure ()

#eval noParse "N.zero =:= N.zero"
#eval noParse "true &> N.zero"

/-- A user's syntax with the atoms `=` and `:=`, written adjacently. Under global tokens,
`=:=` lexed as one token and this failed. -/
syntax (name := eqq) "eqq " term:51 "=" ":=" term:51 : term
macro_rules | `(eqq $a = := $b) => `($a = $b)

example : eqq 1 =:= 1 := rfl

-- The scope ends with the logic declaration: the next declaration is plain again.
@[logic] def sameN (a b : N) : N := a =:= b &> a
#eval noParse "N.zero =:= N.zero"

/-! ## Q4: `=:=` needs a connected type -/

/-- error: logic: `=:=` at type `List N` needs a type connected to the runtime (Peano or two-constant shape, TASK-3i J1) -/
#guard_msgs in
@[logic] def sameList (a b : List N) : List N := a =:= b &> a

/-! ## Q5: Booleans -/

@[logic] def isTrue : Bool :=
  let b : Bool := free
  b =:= true &> b

/-- The values of Boolean answers. -/
def bvalues (r : KicsLean.Result _root_.Bool.L) : List (Option Bool) :=
  r.answers.map fun a => match _root_.Bool.L.toRef a.value with
    | .false => some false
    | .true => some true
    | _ => none

#guard bvalues (KicsLean.searchAt isTrue.L 2) = [some true]

end Cleap.Tests.Constraints
