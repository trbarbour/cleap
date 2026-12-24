import Lean
import Cleap.Category
library_module generator

/-!
# Cleap.Meta.LetNames: a variable that a `let` or an applied function gives another name (steps A11, A12)

Metaprogram module (exempt from the text check by name).

A `let` over a variable shares nothing, so its name is the variable. So is the binder of a `fun` that is
applied to a variable where it stands, which is what Lean leaves of `n |> fun k => b`. Two readers ask what
the structural argument of a recursive call is: the lifter, when it plans nested patterns
(`Cleap.Meta.Plan`), and the reader of the source term (`Cleap.Bridge.Extract`). Both ask it of the term that
`resolveCalls` gives, so that no name is resolved in two ways (doc/TASK-A11.md L2).
-/

open Lean

namespace Cleap.Meta

/-- `e`, read under `k` more binders. -/
def underBinders (k : Nat) (e : Expr) : Expr := e.liftLooseBVars 0 k

#guard underBinders 2 (.bvar 0) == .bvar 2
#guard underBinders 1 (.app (.bvar 3) (.lam `x (.sort 0) (.app (.bvar 0) (.bvar 1)) .default))
  == .app (.bvar 4) (.lam `x (.sort 0) (.app (.bvar 0) (.bvar 2)) .default)
#guard underBinders 5 (.fvar ⟨`x⟩) == .fvar ⟨`x⟩

/-- **Whether `e` is a `fun` applied to variables alone**, no more of them than it has binders: it gives them
other names, and does nothing else (step A12). -/
def onlyRenames (e : Expr) : Bool := go e.getAppNumArgs e.getAppFn && e.getAppArgs.all isVariable
where
  isVariable (a : Expr) : Bool := a.consumeMData.isFVar || a.consumeMData.isBVar
  go : Nat → Expr → Bool
    | 0, _ => true
    | n, .mdata _ b => go n b
    | n + 1, .lam _ _ b _ => go n b
    | _, _ => false

#guard onlyRenames (.app (.lam `x (.sort 0) (.bvar 0) .default) (.bvar 3))
#guard !onlyRenames (.app (.lam `x (.sort 0) (.bvar 0) .default) (.const `c []))
#guard !onlyRenames (mkAppN (.lam `x (.sort 0) (.bvar 0) .default) #[.bvar 3, .bvar 4])
#guard !onlyRenames (.app (.bvar 1) (.bvar 3))

/-- **`e` without a name for a variable that nothing uses**: `(fun _ => b) x …` is `b …`. That is what
`resolveCalls` leaves where only the recursive call used the name; `x` is a variable, so no choice goes. -/
def dropUnusedName? (e : Expr) : Option Expr := do
  let .lam _ _ b _ := e.getAppFn | none
  let args := e.getAppArgs
  let x ← args[0]?
  guard (x.consumeMData.isFVar && !b.hasLooseBVar 0)
  return mkAppN (b.lowerLooseBVars 1 1) args[1:]

#guard dropUnusedName? (mkAppN (.lam `k (.sort 0) (.bvar 1) .default) #[.fvar ⟨`x⟩, .bvar 2])
  == some (.app (.bvar 0) (.bvar 2))
#guard dropUnusedName? (.app (.lam `k (.sort 0) (.bvar 0) .default) (.fvar ⟨`x⟩)) == none
#guard dropUnusedName? (.app (.lam `k (.sort 0) (.bvar 1) .default) (.const `coin [])) == none

/-- `resolveCalls`, with the function that takes a term under binders. Only a test gives another: a wrong one
has to be noticed (doc/TASK-A12.md T5). -/
def resolveCallsWith (under : Nat → Expr → Expr) (structural? : Name → Option Nat) (e : Expr) : Expr :=
  go [] [] e
where
  /-- The variable that a term is a name for: itself, unless its binder is known to name another.
  `names`: that variable for each binder around the term, innermost first, as read outside the binder. -/
  variable? (names : List (Option Expr)) : Expr → Option Expr
    | .mdata _ b => variable? names b
    | .bvar i => some <| match names[i]?.join with
      | some x => under (i + 1) x
      | none => .bvar i
    | e@(.fvar _) => some e
    | _ => none
  /-- `args`: what `e` is applied to, if it is a variable; only a `fun` takes them (A12 L1). -/
  go (names args : List (Option Expr)) (e : Expr) : Expr :=
    match e with
    | .app f a =>
      let a := go names [] a
      let x? := variable? names a
      let structural := match f.getAppFn with
        | .const c _ => structural? c == some f.getAppNumArgs
        | _ => false
      .app (go names (x? :: args) f) (if structural then x?.getD a else a)
    | .lam n t b bi =>
      -- The other arguments are read under this binder too.
      let rest := if b.consumeMData.isLambda then args.tail.map (·.map (under 1)) else []
      .lam n t (go (args.head?.join :: names) rest b) bi
    | .letE n t v b nd =>
      let b' := go (variable? names v :: names) [] b
      if b.hasLooseBVar 0 && !b'.hasLooseBVar 0 then b'.lowerLooseBVars 1 1
      else .letE n t (go names [] v) b' nd
    | .mdata d b => .mdata d (go names args b)
    | _ => e

/-- **The recursive calls of `e` with the variable they are about in their structural argument** (steps A11
and A12): a name bound directly to a variable, by a `let` or by a `fun` applied to it where it stands, is
replaced there by the variable, through any number of such names. A `let` whose name isn't used after that
goes; an applied `fun` stays, since its other arguments may be choices (A12 L5). Nothing else is unfolded: a
name for anything but a variable is sharing (L6).
`structural? c`: the place of the structural argument, if `c` is a function of the recursion. -/
def resolveCalls (structural? : Name → Option Nat) (e : Expr) : Expr :=
  resolveCallsWith underBinders structural? e

end Cleap.Meta
