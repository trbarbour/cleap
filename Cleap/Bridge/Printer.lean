import Cleap.Bridge.Extract
library_module bridge

/-!
# Cleap.Bridge.Printer: source terms with the names of the skeleton (step U1.2)

doc/TASK-U1.md V2. `source% q` is a de Bruijn term (`.var (.there .here)`). This module prints it
with the binder names of the skeleton `LogicSkel.q`, the plain definition the reader reads, so that a
reader sees `let p := free; atom!(p.1 ≤ p.2) &> p` rather than the constructors.

**It is a printer.** No theorem mentions its output, and nothing in the library reads it back. The
printed term is the reader's term: the printer walks `source% q` and takes from the skeleton only the
names of binders, by walking the skeleton beside it as the reader walked it (a `let`, an applied
`fun`, a `match` on a number or a pair, a call of a non-recursive `@[logic]` declaration). Where the
two walks part (a recursion read as `recNat`, a shape the walk doesn't follow), the rest of that
subterm is printed with names by type (`n` for a number, `b` for a bit, `p` for a pair, `r` for a
recursive result). The structure printed is always the term's.

**The suffix rule** (V2). A binder whose name is visible already (the name of an enclosing binder, or
of a field of an enclosing pair `match`) is printed as `x_k`, for the least `k ≥ 1` such that `x_k` is
not visible. So shadowing never makes a printed variable refer to the wrong binder, and the names
depend only on the term and the skeleton: the same on every run.

**Notation.** `let x := e; b`, `a <|> b`, `failed`, constructors of a bit by their skeleton names
(`zero`, `one` without a skeleton), `(a, b)`, `e.1`, `e.2`, numerals and `e + k` for successors,
`match s with | 0 => z | n + 1 => f`, `match s with | (a, b) => body` for a pair `match` (the reader's
`let_ s body`, with its fields named), `free`, `a =:= b`, `c &> e`, `atom!(lhs ≤ rhs)` and
`atom!(lhs = rhs)` with the coefficients moved to the side where they are positive, a field operand of
an atom as `p.1` (the reader's `let_ (fst (var p))` around the atom), `recNat s z (fun n r => f)`, and
`checked (x - y)`.

**The full term** stays available: with `set_option cleap.print.full true`, `#logic_print q` shows
`source% q` itself.
-/

namespace Cleap.Bridge.Printer

open Lean Meta Elab Command

register_option cleap.print.full : Bool := {
  defValue := false
  descr := "#logic_print shows the full de Bruijn source term instead of the term with names"
}

/-- A binder in scope, as printed: its name, and for the binder of a pair `match` the names of its
two fields. -/
structure Bound where
  name : String
  fields : Option (String × String) := none

/-- The printed scope, innermost first. -/
abbrev Names := List Bound

/-- The names visible in a scope: every binder's, and the fields of a pair `match`. -/
def visible (sc : Names) : List String :=
  sc.foldr (fun b acc => match b.fields with
    | some (x, y) => b.name :: x :: y :: acc
    | none => b.name :: acc) []

/-- **The suffix rule**: `base` when it is not visible, else `base_k` for the least `k ≥ 1` that is
not visible. -/
def fresh (base : String) (sc : Names) : String := Id.run do
  let vis := visible sc
  if !vis.contains base then return base
  let mut k := 1
  for _ in [0:vis.length + 1] do
    let c := base ++ "_" ++ toString k
    if !vis.contains c then return c
    k := k + 1
  return base ++ "_" ++ toString k

/-- The default name of a binder of source type `ty` (an `Expr` of type `Cleap.Source.Ty`). -/
def nameByType (ty : Expr) : MetaM String := do
  match (← whnf ty).getAppFn.constName? with
  | some ``Cleap.Source.Ty.nat => return "n"
  | some ``Cleap.Source.Ty.bit => return "b"
  | some ``Cleap.Source.Ty.pair => return "p"
  | _ => return "x"

/-- The printed base of a skeleton binder name: the user's name, or the name by type when the
binder is anonymous or inaccessible. -/
def baseOf (n : Name) (ty : Expr) : MetaM String := do
  let n' := n.eraseMacroScopes
  if n.hasMacroScopes || n'.isAnonymous || n' == `_ || n'.isInternal then nameByType ty
  else return n'.toString

/-- An integer literal as the reader leaves it (`Int.ofNat k`, `Int.negSucc k`, or a numeral). -/
def intOfF : Nat → Expr → MetaM Int
  | 0, e => throwError "#logic_print: an integer literal too deep to read{indentExpr e}"
  | n + 1, e => do
    let e ← instantiateMVars e
    if let some n ← evalNat e |>.run then return n
    if e.isAppOfArity ``Int.ofNat 1 then
      if let some n ← evalNat e.appArg! |>.run then return n
    if e.isAppOfArity ``Int.negSucc 1 then
      if let some n ← evalNat e.appArg! |>.run then return -((n : Int) + 1)
    if e.isAppOfArity ``Neg.neg 3 then return -(← intOfF n e.appArg!)
    if e.isAppOfArity ``OfNat.ofNat 3 then
      if let some n ← evalNat e.appArg!.appFn!.appArg! |>.run then return n
    let e' ← whnf e
    if e' != e then return ← intOfF n e'
    throwError "#logic_print: not an integer literal{indentExpr e}"

/-- `intOfF` with enough fuel for any term the reader builds. -/
def intOf (e : Expr) : MetaM Int := intOfF 64 e

/-- The de Bruijn index of a `Var` term. -/
def varIndexF : Nat → Expr → MetaM Nat
  | 0, v => throwError "#logic_print: a variable too deep to read{indentExpr v}"
  | n + 1, v => do
    let v ← instantiateMVars v
    match v.getAppFn.constName? with
    | some ``Cleap.Source.Var.here => return 0
    | some ``Cleap.Source.Var.there => return (← varIndexF n v.appArg!) + 1
    | _ =>
      let v' ← whnf v
      if v' != v then varIndexF n v' else throwError "#logic_print: not a variable{indentExpr v}"

/-- `varIndexF` with enough fuel for any term the reader builds. -/
def varIndex (v : Expr) : MetaM Nat := varIndexF 100000 v

/-- The elements of a list literal. -/
def listElemsF : Nat → Expr → MetaM (List Expr)
  | 0, l => throwError "#logic_print: a list too long to read{indentExpr l}"
  | n + 1, l => do
    let l ← instantiateMVars l
    if l.isAppOfArity ``List.nil 1 then return []
    if l.isAppOfArity ``List.cons 3 then return l.appFn!.appArg! :: (← listElemsF n l.appArg!)
    let l' ← whnf l
    if l' != l then listElemsF n l' else throwError "#logic_print: not a list literal{indentExpr l}"

/-- `listElemsF` with enough fuel for any term the reader builds. -/
def listElems (l : Expr) : MetaM (List Expr) := listElemsF 100000 l

/-- How a variable is printed: its binder's name, or the pair `(a, b)` of a pair `match`. -/
def varText (sc : Names) (i : Nat) : String :=
  match sc[i]? with
  | some { name := _, fields := some (a, b) } => s!"({a}, {b})"
  | some b => b.name
  | none => s!"#{i}"

/-- A sum of variables with natural coefficients and a constant, as printed. -/
def sumText (ts : List (Nat × String)) (k : Nat) : String :=
  let parts := ts.map fun (c, x) => if c == 1 then x else s!"{c} * {x}"
  let parts := if k == 0 && !parts.isEmpty then parts else parts ++ [toString k]
  " + ".intercalate parts

/-- An atom `Σ cᵢ·xᵢ + k rel 0`, printed with each coefficient on the side where it is positive. -/
def atomText (sc : Names) (rel : Expr) (ts : Expr) (k : Expr) : MetaM String := do
  let rel := if (← whnf rel).isConstOf ``Cleap.Source.Rel.eq then "=" else "≤"
  let mut lhs : List (Nat × String) := []
  let mut rhs : List (Nat × String) := []
  for t in ← listElems ts do
    let t ← whnf t
    unless t.isAppOfArity ``Prod.mk 4 do throwError "#logic_print: not a term of an atom{indentExpr t}"
    let c ← intOf (t.getArg! 2)
    let x := varText sc (← varIndex (t.getArg! 3))
    if c ≥ 0 then lhs := lhs ++ [(c.toNat, x)] else rhs := rhs ++ [((-c).toNat, x)]
  let k ← intOf k
  let (kl, kr) := if k ≥ 0 then (k.toNat, 0) else (0, (-k).toNat)
  return s!"atom!({sumText lhs kl} {rel} {sumText rhs kr})"

/-- Parentheses around a printed term that is not atomic. -/
def paren (atomic : Bool) (s : String) : String := if atomic then s else s!"({s})"

/-- The skeleton as the reader sees it: an applied `fun` is a `let` of its first argument. -/
def normSkel (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e.getAppFn with
  | .lam n t b _ =>
    if e.getAppNumArgs == 0 then return e
    let args := e.getAppArgs
    return .letE n t args[0]! (mkAppN b (args.extract 1 args.size)) true
  | _ => return e

/-- The call `c a₁ … aₙ` of a non-recursive declaration as the reader reads it: the `let` chain of
its arguments over the callee's body (`Cleap.Bridge.Extract.callOf`), for the names only. -/
def callSkel? (e : Expr) : MetaM (Option Expr) := do
  let .const c ls := e.getAppFn | return none
  let env ← getEnv
  if (Structural.eqnInfoExt.find? env c).isSome || (WF.eqnInfoExt.find? env c).isSome then
    return none
  unless (Cleap.Meta.findIn Cleap.Meta.liftedFunExt env c).isSome do return none
  let some ci := env.find? c | return none
  let some v := ci.value? | return none
  let v := v.instantiateLevelParams ci.levelParams ls
  let rec chain : Expr → List Expr → Option Expr
    | b, [] => some b
    | .lam n t b _, a :: as => (chain b as).map fun b' => .letE n t a b' true
    | _, _ :: _ => none
  return chain v e.getAppArgs.toList

/-- A printed term and whether it needs no parentheses as an operand. -/
abbrev Out := String × Bool

/-- **The printer.** `t` is a source term (an `Expr` of type `Tm Γ a`), `sc` the printed names of
`Γ`, and `sk` the skeleton subterm the reader read `t` from, when the two walks agree, under a local
context in which the skeleton's binders are free variables. -/
def pr : Nat → Names → Option Expr → Expr → MetaM Out
  | 0, _, _, t => throwError "#logic_print: a term too deep to print{indentExpr t}"
  | n + 1, sc, sk, t => do
    let t ← instantiateMVars t
    let sk ← sk.mapM normSkel
    let some c := t.getAppFn.constName? | do
      let t' ← whnf t
      if t' != t then return ← pr n sc sk t' else throwError "#logic_print: not a source term{indentExpr t}"
    let a := t.getAppArgs
    let skArg (head : Name) (n i : Nat) : Option Expr := sk.bind fun s =>
      if s.isAppOfArity head n then some (s.getArg! i) else none
    match c with
    | ``Cleap.Source.Tm.var => return (varText sc (← varIndex a[2]!), true)
    | ``Cleap.Source.Tm.let_ => prLet (pr n) sc sk a[1]! a[3]! a[4]!
    | ``Cleap.Source.Tm.choice =>
      let r := skArg ``Logic.choice 4 3 |>.bind fun b => if b.isLambda then some b.bindingBody! else none
      let (x, ax) ← pr n sc (skArg ``Logic.choice 4 2) a[2]!
      let (y, ay) ← pr n sc r a[3]!
      return (s!"{paren ax x} <|> {paren ay y}", false)
    | ``Cleap.Source.Tm.failed => return ("failed", true)
    | ``Cleap.Source.Tm.zero | ``Cleap.Source.Tm.one =>
      let dflt := if c == ``Cleap.Source.Tm.zero then "zero" else "one"
      match sk with
      | some (.const k _) => return (k.eraseMacroScopes.getString!, true)
      | _ => return (dflt, true)
    | ``Cleap.Source.Tm.pair =>
      let (x, _) ← pr n sc (skArg ``Prod.mk 4 2) a[3]!
      let (y, _) ← pr n sc (skArg ``Prod.mk 4 3) a[4]!
      return (s!"({x}, {y})", true)
    | ``Cleap.Source.Tm.fst | ``Cleap.Source.Tm.snd =>
      let first := c == ``Cleap.Source.Tm.fst
      -- A field of the binder of a pair `match`: its pattern name.
      let e := a[3]!
      if e.isAppOf ``Cleap.Source.Tm.var then
        let i ← varIndex e.appArg!
        if let some { fields := some (x, y), .. } := sc[i]? then
          return (if first then x else y, true)
      let (x, ax) ← pr n sc (skArg (if first then ``Prod.fst else ``Prod.snd) 3 2) e
      return (s!"{paren ax x}.{if first then 1 else 2}", true)
    | ``Cleap.Source.Tm.caseBit =>
      let (s, _) ← pr n sc none a[2]!
      let (tz, to) ← bitAlts sk
      let (x, _) ← pr n sc tz a[3]!
      let (y, _) ← pr n sc to a[4]!
      return (s!"match {s} with | zero => {x} | one => {y}", false)
    | ``Cleap.Source.Tm.nzero => return ("0", true)
    | ``Cleap.Source.Tm.succ =>
      -- A chain of successors: a numeral on zero, else `e + k`.
      let mut e := t
      let mut k := 0
      while e.isAppOfArity ``Cleap.Source.Tm.succ 2 do
        e := e.appArg!
        k := k + 1
      if e.isAppOf ``Cleap.Source.Tm.nzero then return (toString k, true)
      let (x, ax) ← pr n sc none e
      return (s!"{paren ax x} + {k}", false)
    | ``Cleap.Source.Tm.caseNat => prCaseNat (pr n) sc sk a[2]! a[3]! a[4]!
    | ``Cleap.Source.Tm.free => return ("free", true)
    | ``Cleap.Source.Tm.eq =>
      let (x, ax) ← pr n sc (skArg ``Logic.unify 3 1) a[2]!
      let (y, ay) ← pr n sc (skArg ``Logic.unify 3 2) a[3]!
      return (s!"{paren ax x} =:= {paren ay y}", false)
    | ``Cleap.Source.Tm.guard =>
      let (x, ax) ← pr n sc (skArg ``Logic.ensure 3 1) a[2]!
      let (y, ay) ← pr n sc (skArg ``Logic.ensure 3 2) a[3]!
      return (s!"{paren ax x} &> {paren ay y}", false)
    | ``Cleap.Source.Tm.atom => return (← atomText sc a[1]! a[2]! a[3]!, true)
    | ``Cleap.Source.Tm.recNat =>
      let (s, _) ← pr n sc none a[2]!
      let (z, _) ← pr n sc none a[3]!
      let m := fresh "n" sc
      let sc' := { name := m } :: sc
      let r := fresh "r" sc'
      let (f, _) ← pr n ({ name := r } :: sc') none a[4]!
      return (s!"recNat {s} ({z}) (fun {m} {r} => {f})", false)
    | ``Cleap.Source.Tm.rec2 =>
      let (s, _) ← pr n sc none a[2]!
      let (z, _) ← pr n sc none a[3]!
      let (o, _) ← pr n sc none a[4]!
      let m := fresh "n" sc
      let sc' := { name := m } :: sc
      let r := fresh "r" sc'
      let (f, _) ← pr n ({ name := r } :: sc') none a[5]!
      return (s!"rec2 {s} ({z}) ({o}) (fun {m} {r} => {f})", false)
    | ``Cleap.Source.Tm.checked =>
      let x := varText sc (← varIndex a[2]!)
      let y := varText sc (← varIndex a[3]!)
      return (s!"checked ({x} - {y})", true)
    | _ =>
      let t' ← whnf t
      if t' != t then pr n sc sk t' else throwError "#logic_print: not a source term{indentExpr t}"
where
  /-- `let_ e b`, with the binder of type `ty`. -/
  prLet (rec : Names → Option Expr → Expr → MetaM Out) (sc : Names) (sk : Option Expr) (ty e b : Expr) : MetaM Out := do
    -- The reader's wrapping of an atom with field operands: `let_ (fst (var p)) … atom`.
    if let some s ← atomChain? sc e b then return (s, true)
    -- A call of a non-recursive declaration whose body is a `let`: the callee's parameters name the
    -- bindings (unfolded a bounded number of times).
    let mut sk := sk
    for _ in [0:16] do
      let some s := sk | break
      if s.isLet then break
      if let some m ← matchMatcherApp? s then
        if m.discrs.size == 1 && m.alts.size == 1 && m.altNumParams[0]! == 2 then break
      let some s' ← callSkel? s | break
      unless s'.isLet do break
      sk := some s'
    match sk with
    | some (.letE n sty v body _) =>
      let x := fresh (← baseOf n ty) sc
      let (ev, _) ← rec sc (some v) e
      let (eb, _) ← withLocalDeclD n sty fun fv =>
        rec ({ name := x } :: sc) (some (body.instantiate1 fv)) b
      return (s!"let {x} := {ev}; {eb}", false)
    | some s =>
      -- A pair `match`: the reader's `let_ s body`, with `body` reading the fields.
      if let some m ← matchMatcherApp? s then
        if m.discrs.size == 1 && m.alts.size == 1 && m.altNumParams[0]! == 2 then
          let (ev, _) ← rec sc (some m.discrs[0]!) e
          return ← lambdaBoundedTelescope m.alts[0]! 2 fun xs body => do
            if xs.size != 2 then fallback rec sc ty e b
            else
              let n₁ ← xs[0]!.fvarId!.getUserName
              let n₂ ← xs[1]!.fvarId!.getUserName
              let fa := fresh (← baseOf n₁ (mkConst ``Cleap.Source.Ty.nat)) sc
              let fb := fresh (← baseOf n₂ (mkConst ``Cleap.Source.Ty.nat))
                ({ name := fa } :: sc)
              let p := fresh "p" ({ name := fa } :: { name := fb } :: sc)
              let (eb, _) ← rec ({ name := p, fields := some (fa, fb) } :: sc) (some body) b
              return (s!"match {ev} with | ({fa}, {fb}) => {eb}", false)
      fallback rec sc ty e b
    | none => fallback rec sc ty e b
  /-- A `let_` whose names come from the type alone (the walks parted). -/
  fallback (rec : Names → Option Expr → Expr → MetaM Out) (sc : Names) (ty e b : Expr) : MetaM Out := do
    let x := fresh (← nameByType ty) sc
    let (ev, _) ← rec sc none e
    let (eb, _) ← rec ({ name := x } :: sc) none b
    return (s!"let {x} := {ev}; {eb}", false)
  /-- `let_ (fst (var p)) (let_ … (atom …))`: the atom, with each field operand printed as `p.1`. -/
  atomChain? (sc : Names) (e b : Expr) : MetaM (Option String) := do
    let field? (sc : Names) (e : Expr) : MetaM (Option String) := do
      let e ← instantiateMVars e
      let first := e.isAppOfArity ``Cleap.Source.Tm.fst 4
      unless first || e.isAppOfArity ``Cleap.Source.Tm.snd 4 do return none
      let v := e.appArg!
      unless v.isAppOfArity ``Cleap.Source.Tm.var 3 do return none
      let i ← varIndex v.appArg!
      match sc[i]? with
      | some { fields := some (x, y), .. } => return some (if first then x else y)
      | some bd => return some s!"{bd.name}.{if first then 1 else 2}"
      | none => return none
    let some f ← field? sc e | return none
    let mut sc' : Names := { name := f } :: sc
    let mut b ← instantiateMVars b
    for _ in [0:64] do
      if b.isAppOfArity ``Cleap.Source.Tm.atom 4 then
        return some (← atomText sc' (b.getArg! 1) (b.getArg! 2) (b.getArg! 3))
      unless b.isAppOfArity ``Cleap.Source.Tm.let_ 5 do return none
      let some f ← field? sc' (b.getArg! 3) | return none
      sc' := { name := f } :: sc'
      b ← instantiateMVars (b.getArg! 4)
    return none
  /-- The two alternatives of a `match` on a bit in the skeleton, zero's first. -/
  bitAlts (sk : Option Expr) : MetaM (Option Expr × Option Expr) := do
    let some s := sk | return (none, none)
    let some m ← matchMatcherApp? s | return (none, none)
    unless m.discrs.size == 1 && m.alts.size == 2 do return (none, none)
    let some (c₀, c₁) ← Cleap.Bridge.Extract.bitCtors? (← inferType m.discrs[0]!) | return (none, none)
    let body (k : Nat) : Option Expr :=
      let alt := m.alts[k]!
      if alt.isLambda && !alt.bindingBody!.hasLooseBVars then some alt.bindingBody! else none
    return (body (← Cleap.Bridge.Extract.altFor m c₀), body (← Cleap.Bridge.Extract.altFor m c₁))
  /-- `caseNat s z f`, with the predecessor named by the skeleton's successor alternative. -/
  prCaseNat (rec : Names → Option Expr → Expr → MetaM Out) (sc : Names) (sk : Option Expr) (s z f : Expr) : MetaM Out := do
    let nat := mkConst ``Cleap.Source.Ty.nat
    let m? ← sk.bindM fun s => matchMatcherApp? s
    let m? := m?.filter fun m => m.discrs.size == 1 && m.alts.size == 2
    let (ps, _) ← rec sc (m?.map (·.discrs[0]!)) s
    -- A match that inspects the predecessor (step A7) lends no names: the source has two cases.
    let m? ← m?.filterM fun m => do
      let some (_, cs) ← Cleap.Bridge.Extract.natCtors? (← inferType m.discrs[0]!) | return true
      withLocalDeclD `p (← inferType m.discrs[0]!) fun p => do
        let r? ← Cleap.Bridge.Extract.altWith m #[mkApp (mkConst cs) p]
        return r?.any (·.2 == #[p])
    let some m := m? | do
      let x := fresh "n" sc
      let (ez, _) ← rec sc none z
      let (es, _) ← rec ({ name := x } :: sc) none f
      return (s!"match {ps} with | 0 => {ez} | {x} + 1 => {es}", false)
    let some (cz, cs) ← Cleap.Bridge.Extract.natCtors? (← inferType m.discrs[0]!) | do
      let x := fresh "n" sc
      let (ez, _) ← rec sc none z
      let (es, _) ← rec ({ name := x } :: sc) none f
      return (s!"match {ps} with | 0 => {ez} | {x} + 1 => {es}", false)
    let az := m.alts[← Cleap.Bridge.Extract.altFor m cz]!
    let as := m.alts[← Cleap.Bridge.Extract.altFor m cs]!
    let skz := if az.isLambda && !az.bindingBody!.hasLooseBVars then some az.bindingBody! else none
    let (ez, _) ← rec sc skz z
    lambdaBoundedTelescope as 1 fun xs body => do
      if xs.size == 1 then
        let x := fresh (← baseOf (← xs[0]!.fvarId!.getUserName) nat) sc
        let (es, _) ← rec ({ name := x } :: sc) (some body) f
        return (s!"match {ps} with | 0 => {ez} | {x} + 1 => {es}", false)
      else
        let x := fresh "n" sc
        let (es, _) ← rec ({ name := x } :: sc) none f
        return (s!"match {ps} with | 0 => {ez} | {x} + 1 => {es}", false)

/-- **The printed source term of the query `q`**, closed or open in its parameters (named by the
skeleton's binders), with the names of the skeleton. -/
def printQuery (q : Name) : MetaM String := do
  let skel := `LogicSkel ++ q
  let some ci := (← getEnv).find? skel
    | throwError "#logic_print: `{q}` has no skeleton `{skel}` (is it a `@[logic]` definition?)"
  let some v := ci.value? | throwError "#logic_print: `{skel}` has no value"
  let (t, _) ← Cleap.Bridge.Extract.ofDeclOpenWith q
  let arity ← forallTelescopeReducing ci.type fun ps _ => return ps.size
  lambdaBoundedTelescope v arity fun xs body => do
    let mut sc : Names := []
    let mut params : Array String := #[]
    for x in xs do
      let ty ← Cleap.Bridge.Extract.tyOf (← inferType x)
      let n := fresh (← baseOf (← x.fvarId!.getUserName) ty) sc
      sc := { name := n } :: sc
      params := params.push n
    let (s, _) ← pr 100000 sc (some body) t
    return if params.isEmpty then s else s!"fun {" ".intercalate params.toList} => {s}"

syntax (name := logicPrint) "#logic_print " ident : command

/-- `#logic_print q`: the source term of `q` with the skeleton's names (V2), or with
`set_option cleap.print.full true` the full term `source% q`. -/
@[command_elab logicPrint] def elabLogicPrint : CommandElab := fun stx => do
  liftTermElabM do
    let id : Ident := ⟨stx[1]⟩
    let lifted := mkIdentFrom id (id.getId ++ `L)
    let n ← try realizeGlobalConstNoOverloadWithInfo lifted catch _ =>
      throwErrorAt id "#logic_print: `{id.getId}` is not a `@[logic]` definition (no `{id.getId}.L`)"
    let q := n.getPrefix
    if cleap.print.full.get (← getOptions) then
      let (t, _) ← Cleap.Bridge.Extract.ofDeclOpenWith q
      let f ← withOptions (fun o => o.setBool `pp.fieldNotation false) (ppExpr t)
      logInfo m!"{id.getId} (full source term):{indentD f}"
    else
      logInfo m!"{id.getId} := {← printQuery q}"

end Cleap.Bridge.Printer
