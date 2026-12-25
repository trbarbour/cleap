import Cleap.Bridge.REP15Cond
import Cleap.Meta.Body
library_module bridge

/-!
# Cleap.Bridge.REP15Name: which generated function a claim about a conditional names (step REP15)

doc/TASK-LEAN-PARALLEL-478.md, REP15.4; doc/DESIGN.md D29, Q22. `Conditional P m e` holds by computation, and the kernel
may compute as far as it likes: two functions that the generator wrote for two programs have the same body, so the claim
with one in the place of the other passes too. Whether the function is the one that stands in the lift is a question
about the written expressions, and is answered here **without any reduction**: by the constants and their arguments.

* `condUse env q`: the one conditional that stands in `q.L`, or why there isn't exactly one of the supported form.
* `checkConditional env q thm`: the theorem `thm` states `Conditional q.L q.Mk.L e` for the function that `condUse` finds.

No command is added here. A command would call the second after it has proved the theorem.
-/

namespace Cleap.Bridge.REP15Name

open Lean

/-- Whether `c` is a function that the generator wrote for a `match` of `q`: `q.M1.L`, `q.M2.L`, … -/
def isMatcherOf (q : Name) : Name → Bool
  | .str (.str p m) "L" => p == q && m.startsWith "M" && (m.drop 1).toString.isNat
  | _ => false

/-- Every occurrence of a `match` function of `q`, with the arguments that are written there. -/
def uses (q : Name) : Expr → List Expr → List (Name × List Expr)
  | .app f x, args => uses q f (x :: args) ++ uses q x []
  | .lam _ t b _, _ => uses q t [] ++ uses q b []
  | .forallE _ t b _, _ => uses q t [] ++ uses q b []
  | .letE _ t v b _, _ => uses q t [] ++ uses q v [] ++ uses q b []
  | .mdata _ e, args => uses q e args
  | .proj _ _ e, _ => uses q e []
  | .const c _, args => if isMatcherOf q c then [(c, args)] else []
  | _, _ => []

/-- An arm of a `match` on a bit: a function of the unit value, written out. -/
def isArm : Expr → Bool
  | .lam _ t _ _ => t.isConstOf ``Unit
  | _ => false

/-- **The one conditional in `q.L`**, by the text of its value: one occurrence of one function `q.Mk.L`, applied to the
lift's own level, two arms and the condition, and declared where `q.L` is. -/
def condUse (env : Environment) (q : Name) : Except String Name := do
  let lift := q ++ `L
  let value ← match Cleap.Meta.bodyOf env lift with
    | .value v => pure v
    | _ => throw s!"`{lift}` has no definition to read"
  let .lam _ _ (.lam _ _ body _) _ := value | throw s!"`{lift}` isn't written as a function of a level and a supply"
  let level := mkFVar ⟨`level⟩
  match uses q (body.instantiate #[mkFVar ⟨`supply⟩, level]) [] with
  | [] => throw s!"`{lift}` has no `match`"
  | [(fn, [n, no, yes, _])] =>
    unless n == level do throw s!"`{fn}` isn't applied to the level of `{lift}`"
    unless isArm no && isArm yes do throw s!"`{fn}` isn't applied to two written arms"
    unless env.getModuleIdxFor? fn == env.getModuleIdxFor? lift do
      throw s!"`{fn}` isn't declared in the module of `{lift}`"
    return fn
  | [(fn, args)] => throw s!"`{fn}` has {args.length} arguments, and a conditional has 4"
  | more => throw s!"`{lift}` uses {more.length} `match` functions; one is taken"

/-- **The theorem speaks of that function, and of this lift**, by name: its statement is `Conditional q.L q.Mk.L e` as it
stands, with nothing unfolded. -/
def checkConditional (env : Environment) (q thm : Name) : Except String Unit := do
  let fn ← condUse env q
  let some (.thmInfo t) := env.find? thm | throw s!"`{thm}` isn't a theorem"
  unless t.type.isAppOfArity ``Cleap.Trace.Cond.Conditional 4 do
    throw s!"`{thm}` doesn't state `Conditional`"
  let args := t.type.getAppArgs
  unless args[1]!.isConstOf (q ++ `L) do throw s!"`{thm}` isn't about `{q ++ `L}`"
  unless args[2]!.isConstOf fn do
    throw s!"`{thm}` doesn't name `{fn}`, the function that stands in `{q ++ `L}`"

end Cleap.Bridge.REP15Name
