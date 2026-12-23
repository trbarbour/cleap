import Lean
import Cleap.Category
library_module generator

/-!
# Cleap.Meta.LetNames: the variable that a `let` gives another name (step A11)

Metaprogram module (exempt from the text check by name).

A `let` over a variable shares nothing, so its name is the variable. Two readers ask what the structural
argument of a recursive call is: the lifter, when it plans nested patterns (`Cleap.Meta.Plan`), and the
reader of the source term (`Cleap.Bridge.Extract`). Both ask it of the term that `resolveCalls` gives, so
that no name is resolved in two ways (doc/TASK-A11.md L2).
-/

open Lean

namespace Cleap.Meta

/-- **The recursive calls of `e` with the variable they are about in their structural argument** (step A11,
L1 and L2): a name bound by `let` directly to a local, through any number of such names, is replaced there
by the local. A `let` whose name isn't used after that goes, so the result is the term with the local
written in the call (L3). Nothing else is unfolded: a `let` over anything but a variable is sharing (L6).
`structural? c`: the place of the structural argument, if `c` is a function of the recursion. -/
def resolveCalls (structural? : Name → Option Nat) (e : Expr) : Expr :=
  go [] e
where
  /-- The local that a term is another name for. `scope`: the same for the bound variables. -/
  localOf? (scope : List (Option Expr)) : Expr → Option Expr
    | .mdata _ b => localOf? scope b
    | .bvar i => scope[i]?.join
    | e@(.fvar _) => some e
    | _ => none
  go (scope : List (Option Expr)) (e : Expr) : Expr :=
    match e with
    | .app f a =>
      let a := go scope a
      let structural := match f.getAppFn with
        | .const c _ => structural? c == some f.getAppNumArgs
        | _ => false
      .app (go scope f) (if structural then (localOf? scope a).getD a else a)
    | .lam n t b bi => .lam n t (go (none :: scope) b) bi
    | .letE n t v b nd =>
      let b' := go (localOf? scope v :: scope) b
      if b.hasLooseBVar 0 && !b'.hasLooseBVar 0 then b'.lowerLooseBVars 1 1
      else .letE n t (go scope v) b' nd
    | .mdata d b => .mdata d (go scope b)
    | _ => e

end Cleap.Meta
