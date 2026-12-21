import Lean
import Cleap.Prelude
import Cleap.Category
library_module generator

/-!
# Cleap.Meta.Shape: the one place that names the extra constructors

Metaprogram module. The type generator (`LiftType`) and the function generator (`LiftFun`)
take every mention of `choice`, `fail`, `hole`, `guard` and `cut` from here, so the node shape
can change in one place (TASK-3x, "Prelude"; REPORT-3x finding 13). Generated code builds extra nodes only through
`KicsLean.NonDet` and expands holes only through `T.L.narrow`; the one thing it cannot do through
the class is *match* on an extra node, which is what the alternatives below do.
-/

open Lean Elab Command

namespace Cleap.Meta.Shape

/-- The names of the extra constructors (D2), in declaration order. -/
def extraNames : List Name := [`choice, `fail, `hole, `guard, `cut]

/-- The extra constructors of the lifted type `self` (D2; n-ary choice per TASK-2c G1). -/
def extraCtors {m : Type → Type} [Monad m] [MonadQuotation m] (self : Term) : m (Array (TSyntax ``Parser.Command.ctor)) := do
  return #[
    ← `(Parser.Command.ctor| | $(mkIdent `choice):ident ($(mkIdent `i) : KicsLean.ID)
          ($(mkIdent `ars) : List Nat) ($(mkIdent `alts) : Nat → $self)),
    ← `(Parser.Command.ctor| | $(mkIdent `fail):ident),
    ← `(Parser.Command.ctor| | $(mkIdent `hole):ident ($(mkIdent `i) : KicsLean.ID)),
    ← `(Parser.Command.ctor| | $(mkIdent `guard):ident ($(mkIdent `g) : KicsLean.ID)
          ($(mkIdent `c) : KicsLean.Constraint) ($(mkIdent `x) : $self)),
    ← `(Parser.Command.ctor| | $(mkIdent `cut):ident)]

/-- The `NonDet` instance value for a lifted type named `lifted`. -/
def nonDetValue {m : Type → Type} [Monad m] [MonadQuotation m] (lifted : Name) : m Term := do
  let c (n : Name) : Ident := mkCIdent (lifted ++ n)
  `(⟨$(c `choice), $(c `fail), $(c `hole), $(c `guard), $(c `cut)⟩)

/-- The alternatives of a lifted `match` for the extra constructors of the scrutinee type
`lifted` (D1 pull-tabbing, D3):

* `choice i ars alts`: the same choice over the function applied to each alternative;
* `fail`, `cut`: propagate;
* `hole i`: `narrow i k`, where `k` is the next fuel level;
* `guard g c x`: keep the guard, continue on `x`.

`recur t` is the recursive call of the current function on `t`. -/
def extraAlts {m : Type → Type} [Monad m] [MonadQuotation m] (lifted : Name)
    (recur : Term → m Term) (narrowK : Term → m Term) :
    m (Array (TSyntax ``Parser.Term.matchAlt)) := do
  let c (n : Name) : Ident := mkCIdent (lifted ++ n)
  -- Hygienic names: they cannot capture or be captured by user names.
  let i : Ident ← `(i)
  let ars : Ident ← `(ars)
  let alts : Ident ← `(alts)
  let j : Ident ← `(j)
  let g : Ident ← `(g)
  let cc : Ident ← `(c)
  let x : Ident ← `(x)
  return #[
    ← `(Parser.Term.matchAltExpr| | $(c `choice) $i $ars $alts =>
          KicsLean.NonDet.choice $i $ars (fun $j => $(← recur (← `($alts $j))))),
    ← `(Parser.Term.matchAltExpr| | $(c `fail) => KicsLean.NonDet.fail),
    ← `(Parser.Term.matchAltExpr| | $(c `hole) $i => $(← narrowK i)),
    ← `(Parser.Term.matchAltExpr| | $(c `guard) $g $cc $x =>
          KicsLean.NonDet.guard $g $cc $(← recur x)),
    ← `(Parser.Term.matchAltExpr| | $(c `cut) => KicsLean.NonDet.cut)]

end Cleap.Meta.Shape
