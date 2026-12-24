import Lean
import Cleap.Bridge.PairGenRules
import Cleap.Bridge.A7Case
import Cleap.Bridge.A7Rules
import Cleap.Bridge.A8RecTwo
import Cleap.Bridge.Extract
import Cleap.Bridge.RecLSLift
import Cleap.Bridge.Regions
import Cleap.Meta.CaseTree
import Cleap.Source.CaseRefine
library_module bridge

/-!
# Cleap.Meta.PairTarget: the target side of a generated pairing (step V4)

Metaprogram module (exempt from the text check by name). doc/TASK-V4.md; Fable's architecture
ruling for V4 (option (a)).

The generator relates a number query `q`'s source term `e` (the reader's `source% q`) to its runs
`fun n => (q.L n root).toRef`. This module computes the runs' *form*; `Cleap.Meta.PairGen` builds
the proofs.

* **The translation** `tgt` (one pass over the source term): the reference family each source
  construct is predicted to produce, with a metavariable for every root (an unknown's, a
  choice's) and every atom's supply. A `let` substitutes its bound term's target into its body's
  environment (`B k (A k)`, beta-reduced); a recursion is `recL`, a case `caseL`, a guard over an
  atom `ensure.L (linAtom …)`, an unknown `.hole (.prog ?p)`, a choice `choice2 (.prog ?c) …`.
* **The normal form**: one `simp only` over `(q.L n root).toRef`, unfolding `q.L` and its
  non-recursive callees and rewriting with a generated reference form per recursive callee
  (`f.toRef_rec`, by `IsRecP.toRef` with every field `rfl`) and per matcher (`M.toRef_case`, by
  `IsCaseL.toRef`; for a match on the predecessor, step A7, `IsSkip.toRef` and `IsThree.toRef`).
* **One unification** of the prediction against the normal form assigns the roots. The predicted
  family, instantiated, is emitted as `q.T`, and `q.toRef_eq : ∀ n, (q.L n root).toRef = q.T n`
  is the simp proof (its right side is `q.T n` up to definitional unfolding).
* **Refinement** (step A6). A program with a case on a variable that a branch reads is predicted
  from its refined term (`predictedOf`, `Cleap.Source.refineAll`), as the lifter reads the scrutinee
  there; every other one from its source term. `Predicted` keeps both, and maps a position of the
  refined term back to the source term's.
* **The differ**: when the unification fails, the prediction is made again with a mark at each term
  for the position it was predicted for (`markPos`), and the first structural mismatch is reported
  with the source subterm at that position, or the enclosing one, marked approximate (step A6.3).

The roots are allocated before the translation, outside every binder, so the prediction under a
binder never needs a metavariable that depends on it; the same table serves the proof emitters,
which recompute targets under the environments the rules give them.
-/

namespace Cleap.Meta.PairGen

open Lean Meta

/-- A refusal of the generator, naming what it does not cover. -/
def refuse {α : Type} (msg : MessageData) : MetaM α :=
  throwError m!"#logic_pairing: {msg}"

/-! ## Source terms -/

/-- A source term in weak head normal form, a recursion that steps by two (`Tm.rec2`, step A8) kept
whole: it is the one defined term with a rule of its own, which speaks of the direct recursion. -/
def whnfTm (e : Expr) : MetaM Expr :=
  whnfHeadPred e fun t => return !t.isAppOf ``Cleap.Source.Tm.rec2

/-- The head constructor of a source term and its arguments (implicits included). The term is
put in weak head normal form first, so an abbreviation such as `Tm.add` is read through (`whnfTm`). -/
def viewTm (e : Expr) : MetaM (Name × Array Expr) := do
  let e ← whnfTm e
  match e.getAppFn.constName? with
  | some c =>
    if c.getPrefix == ``Cleap.Source.Tm then return (c, e.getAppArgs)
    else refuse m!"a source term that is not a constructor application:{indentExpr e}"
  | none => refuse m!"a source term that is not a constructor application:{indentExpr e}"

/-- The de Bruijn index of a source variable. -/
partial def varIdx (x : Expr) : MetaM Nat := do
  let x ← whnf x
  match x.getAppFn.constName? with
  | some ``Cleap.Source.Var.here => return 0
  | some ``Cleap.Source.Var.there => return (← varIdx x.appArg!) + 1
  | _ => refuse m!"a variable that is not a de Bruijn index:{indentExpr x}"

/-- The elements of a list literal. -/
partial def listElems (l : Expr) : MetaM (List Expr) := do
  let l ← whnf l
  match l.getAppFn.constName? with
  | some ``List.nil => return []
  | some ``List.cons => return l.appFn!.appArg! :: (← listElems l.appArg!)
  | _ => refuse m!"an atom whose operand list is not a literal:{indentExpr l}"

/-- The operands of a source atom: coefficient and variable index. -/
def atomOps (ts : Expr) : MetaM (List (Expr × Nat)) := do
  (← listElems ts).mapM fun p => do
    let p ← whnf p
    unless p.isAppOfArity ``Prod.mk 4 do
      refuse m!"an atom operand that is not a pair:{indentExpr p}"
    return (p.appFn!.appArg!, ← varIdx p.appArg!)

/-- A path in a source term: child positions, innermost first. -/
abbrev Path := List Nat

/-! ### The refined term and its positions (step A6, Z1, Z3, Z5)

The prediction of a program whose case branch reads its scrutinee is made from the refined term
(`Cleap.Source.refineAll`), as the lifter reads the scrutinee there; every other program is predicted
from its source term, unchanged. The refined term never appears in a statement: the assemblers carry
each half back by `Cleap.Bridge.A6Refine`, and a message names the original's position. -/

/-- A variable written as a de Bruijn index in constructors. -/
partial def normVar (x : Expr) : MetaM Expr := do
  let x ← whnf x
  match x.getAppFn.constName? with
  | some ``Cleap.Source.Var.here => return x
  | some ``Cleap.Source.Var.there => return mkApp x.appFn! (← normVar x.appArg!)
  | _ => refuse m!"a variable that is not a de Bruijn index:{indentExpr x}"

/-- The first component of a pair, read through projections; a coefficient is kept as it was
written. -/
partial def normFst (e : Expr) : MetaM Expr := do
  let e := e.headBeta
  if e.isAppOfArity ``Prod.fst 3 then
    let p ← whnf e.appArg!
    if p.isAppOfArity ``Prod.mk 4 then return ← normFst p.appFn!.appArg!
  if let .proj ``Prod 0 b := e then
    let p ← whnf b
    if p.isAppOfArity ``Prod.mk 4 then return ← normFst p.appFn!.appArg!
  return e

/-- A source term written in constructors throughout: what `refineAll e` computes to. -/
partial def normTm (e : Expr) : MetaM Expr := do
  let (c, args) ← viewTm e
  let mut out := args
  for i in [0:args.size] do
    let a := args[i]!
    let ty ← whnf (← inferType a)
    if ty.isAppOf ``Cleap.Source.Tm then out := out.set! i (← normTm a)
    else if ty.isAppOf ``Cleap.Source.Var then out := out.set! i (← normVar a)
  if c == ``Cleap.Source.Tm.atom then
    let ops ← (← listElems args[2]!).mapM fun p => do
      let p ← whnf p
      unless p.isAppOfArity ``Prod.mk 4 do
        refuse m!"an atom operand that is not a pair:{indentExpr p}"
      return mkApp (mkApp p.appFn!.appFn! (← normFst p.appFn!.appArg!)) (← normVar p.appArg!)
    let ty ← whnf (← inferType args[2]!)
    out := out.set! 2 (← mkListLit ty.appArg! ops)
  return mkAppN (← whnfTm e).getAppFn out

/-- **The recursion that steps by two, recognised in constructors** (step A8). A term written in
constructors throughout (a refined one, or a graph's open term) has `Tm.rec2` unfolded; here it is
folded back, wherever its iteration on pairs is `pStep f` for a step `f`. The result is the same term
by definition, which the kernel checks where the two are used. -/
partial def foldRecTwo (e : Expr) : MetaM Expr := do
  let (c, args) ← viewTm e
  if c == ``Cleap.Source.Tm.fst then
    if let some (s, z, o, f) ← recTwo? args.back! then
      return ← mkAppM ``Cleap.Source.Tm.rec2
        #[← foldRecTwo s, ← foldRecTwo z, ← foldRecTwo o, ← foldRecTwo f]
  let mut out := args
  for i in [0:args.size] do
    if (← whnfR (← inferType args[i]!)).isAppOf ``Cleap.Source.Tm then
      out := out.set! i (← foldRecTwo args[i]!)
  return mkAppN (← whnfTm e).getAppFn out
where
  /-- The number, the alternatives at zero and one, and the step, of `recNat s (pair z o) (pStep f)`. -/
  recTwo? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
    let (c, r) ← viewTm e
    unless c == ``Cleap.Source.Tm.recNat do return none
    let (cb, b) ← viewTm r[3]!
    let (cg, g) ← viewTm r[4]!
    unless cb == ``Cleap.Source.Tm.pair && cg == ``Cleap.Source.Tm.pair do return none
    let (cl, l) ← viewTm g.back!
    unless cl == ``Cleap.Source.Tm.let_ do return none
    let n := b.size
    let ty ← whnfR (← inferType b[n - 1]!)
    let back := mkAppN (mkConst ``Cleap.Source.unTwo) ty.getAppArgs
    let f ← normTm (← mkAppM ``Cleap.Source.Tm.subst #[back, l.back!])
    unless ← withTransparency .all (isDefEq (← mkAppM ``Cleap.Source.pStep #[f]) r[4]!) do return none
    return some (r[2]!, b[n - 2]!, b[n - 1]!, f)

/-- The place of each part of a `Tm.rec2` in its definition by constructors, outermost first. -/
def recTwoParts : List (List Nat) := [[0, 0], [0, 1, 0], [0, 1, 1], [0, 2, 1, 1]]

/-- A list of numerals read off a term, by reduction. -/
partial def readNatList (e : Expr) : MetaM (Option (List Nat)) := do
  let e ← withTransparency .all (whnf e)
  if e.isAppOfArity ``List.nil 1 then return some []
  unless e.isAppOfArity ``List.cons 3 do return none
  let some n ← (evalNat (← withTransparency .all (whnf e.appFn!.appArg!))).run | return none
  let some ns ← readNatList e.appArg! | return none
  return some (n :: ns)

/-- Whether the source term has a case on a variable that a branch reads (`findLimit`, decided by
reduction): the programs whose prediction is made from the refined term (Z3). -/
def needsRefining (src : Expr) : MetaM Bool := do
  let e ← mkAppM ``Cleap.Source.findLimit #[src, ← mkListLit (mkConst ``Nat) []]
  let r ← withTransparency .all (whnf e)
  if r.isAppOfArity ``Option.none 1 then return false
  if r.isAppOfArity ``Option.some 2 then return true
  refuse m!"internal: the pairing limit of the source term does not reduce"

/-- The term a prediction is made from, with the source term it stands for. -/
structure Predicted where
  /-- The source term: what every statement and message is about. -/
  orig : Expr
  /-- The term predicted from: `orig` itself, or `refineAll orig` in constructors. -/
  term : Expr
  /-- Whether `term` is the refined one. -/
  refined : Bool

/-- **The term a prediction is made from** (Z1, Z3). -/
def predictedOf (src : Expr) : MetaM Predicted := do
  unless ← needsRefining src do return { orig := src, term := src, refined := false }
  return { orig := src, term := ← foldRecTwo (← normTm (← mkAppM ``Cleap.Source.refineAll #[src])), refined := true }

/-- The subterms of a source construct that positions number, from its head and arguments. -/
def tmKids (c : Name) (args : Array Expr) : Array Expr :=
  match c with
  | ``Cleap.Source.Tm.let_ => #[args[3]!, args[4]!]
  | ``Cleap.Source.Tm.choice | ``Cleap.Source.Tm.guard => #[args[2]!, args[3]!]
  | ``Cleap.Source.Tm.succ => #[args[1]!]
  | ``Cleap.Source.Tm.recNat | ``Cleap.Source.Tm.caseNat => #[args[2]!, args[3]!, args[4]!]
  | ``Cleap.Source.Tm.rec2 => #[args[2]!, args[3]!, args[4]!, args[5]!]
  | _ => #[]

/-- A position of a term, as the position in its constructors: each part of a `Tm.rec2` is where its
definition puts it (`recTwoParts`). Outermost first in, innermost first out. -/
partial def unfoldPath (e : Expr) : List Nat → MetaM Path
  | [] => return []
  | i :: p => do
    let (c, args) ← viewTm e
    let some k := (tmKids c args)[i]? | return (i :: p).reverse
    let here := if c == ``Cleap.Source.Tm.rec2 then (recTwoParts[i]?).getD [i] else [i]
    return (← unfoldPath k p) ++ here.reverse

/-- The converse of `unfoldPath`. A position inside a `Tm.rec2` that is none of its parts is the
recursion's own. -/
partial def foldPath (e : Expr) (p : List Nat) : MetaM Path := do
  let i :: rest := p | return []
  let (c, args) ← viewTm e
  if c == ``Cleap.Source.Tm.rec2 then
    let some i := recTwoParts.findIdx? (·.isPrefixOf p) | return []
    return (← foldPath (tmKids c args)[i]! (p.drop recTwoParts[i]!.length)) ++ [i]
  let some k := (tmKids c args)[i]? | return p.reverse
  return (← foldPath k rest) ++ [i]

/-- **A position of the predicted term, as a position of the source term** (Z5), by
`Cleap.Source.originOf` (law: `originOf_head`). -/
def Predicted.originOf (pr : Predicted) (path : Path) : MetaM Cleap.Source.Origin := do
  unless pr.refined do return .at path
  let path ← unfoldPath pr.term path.reverse
  let r ← withTransparency .all (whnf (← mkAppM ``Cleap.Source.originOf #[pr.orig, toExpr path]))
  unless r.isAppOfArity ``Option.some 2 do
    refuse m!"internal: no position {toString path} in the refined term"
  let o ← withTransparency .all (whnf r.appArg!)
  let some q ← readNatList o.appArg! | refuse m!"internal: a position does not reduce"
  let q ← foldPath pr.orig q.reverse
  return if o.isAppOf ``Cleap.Source.Origin.introduced then .introduced q else .at q

/-- The subterm of `src` at a path (innermost position first). -/
def subtermAt (src : Expr) (path : Path) : MetaM (Option Expr) := do
  let mut e := src
  for i in path.reverse do
    let (c, args) ← viewTm e
    match (tmKids c args)[i]? with
    | some k => e := k
    | none => return none
  return some e

/-- A position, for a message: the source term's path. -/
def Predicted.at_ (pr : Predicted) (path : Path) : MetaM MessageData := do
  match ← pr.originOf path with
  | .at q => return m!"{toString q}"
  | .introduced q => return m!"{toString q} (a binding introduced by refining the case there)"

/-- A position with its subterm, for a message: the source term's. -/
def Predicted.show (pr : Predicted) (path : Path) : MetaM MessageData := do
  match ← pr.originOf path with
  | .at q => match ← subtermAt pr.orig q with
    | some e => return m!"{toString q}:{indentExpr e}"
    | none => return m!"{toString q}"
  | .introduced _ => return ← pr.at_ path

/-- What the unification with the program fixes in a prediction, by source position: the
metavariables of the roots and supplies, and which nested cases the program reads in one match. -/
structure Roots where
  /-- The root of an unknown or a choice, the supply of an atom. -/
  map : Lean.PersistentHashMap Path Expr := {}
  /-- **The matches of three alternatives** (step A7, Z3): the position of a case the lifter merged
  with the case on its predecessor, and the position of that one. The source has two cases either
  way; the program has one matcher of three continuations, or two matchers. -/
  three : List (Path × Path) := []
  deriving Inhabited

namespace Roots
/-- The metavariable at a position. -/
def get? (r : Roots) (p : Path) : Option Expr := r.map.find? p
/-- With the metavariable `e` at `p`. -/
def insert (r : Roots) (p : Path) (e : Expr) : Roots := { r with map := r.map.insert p e }
/-- The positions and their metavariables. -/
def toList (r : Roots) : List (Path × Expr) := r.map.toList
/-- Whether the case at `p` is read with the case on its predecessor, as one match. -/
def isThree (r : Roots) (p : Path) : Bool := r.three.any (·.1 == p)
/-- Whether the case at `p` is the inner one of a match of three alternatives: its scrutinee is
then a known constructor. -/
def isInner (r : Roots) (p : Path) : Bool := r.three.any (·.2 == p)
end Roots

/-- Allocates the metavariables of `e`'s unknowns and choices (`List Nat`) and atoms (`Supply`),
outside every binder. -/
partial def allocRoots (path : Path) (e : Expr) (acc : Roots) : MetaM Roots := do
  let (c, args) ← viewTm e
  let kids : List (Nat × Expr) ← match c with
    | ``Cleap.Source.Tm.let_ => pure [(0, args[3]!), (1, args[4]!)]
    | ``Cleap.Source.Tm.choice => pure [(0, args[2]!), (1, args[3]!)]
    | ``Cleap.Source.Tm.succ => pure [(0, args[1]!)]
    | ``Cleap.Source.Tm.guard => pure [(1, args[3]!)]
    | ``Cleap.Source.Tm.recNat => pure [(0, args[2]!), (1, args[3]!), (2, args[4]!)]
    | ``Cleap.Source.Tm.rec2 => pure [(0, args[2]!), (1, args[3]!), (2, args[4]!), (3, args[5]!)]
    | ``Cleap.Source.Tm.caseNat => pure [(0, args[2]!), (1, args[3]!), (2, args[4]!)]
    | _ => pure []
  let mut acc := acc
  match c with
  | ``Cleap.Source.Tm.free | ``Cleap.Source.Tm.choice =>
    acc := acc.insert path (← mkFreshExprMVar (some (mkApp (mkConst ``List [0]) (mkConst ``Nat))))
  | ``Cleap.Source.Tm.guard =>
    acc := acc.insert path (← mkFreshExprMVar (some (mkConst ``KicsLean.Supply)))
  | _ => pure ()
  for (i, k) in kids do
    acc ← allocRoots (i :: path) k acc
  return acc

/-- Whether a source term uses a recursion. -/
partial def hasRec (e : Expr) : MetaM Bool := do
  let (c, args) ← viewTm e
  if c == ``Cleap.Source.Tm.recNat || c == ``Cleap.Source.Tm.rec2 then return true
  for a in args do
    if (← inferType a).isAppOf ``Cleap.Source.Tm then
      if ← hasRec a then return true
  return false

/-- Whether a source term is `nzero` (the one body `Demandless` is proved for). -/
def isNZero (e : Expr) : MetaM Bool := do
  return (← viewTm e).1 == ``Cleap.Source.Tm.nzero

/-- Whether a term under a binder needs the variable it binds (step A8, `Cleap.Bridge.A7Rules.needs`). -/
def needsVar (f : Expr) : MetaM Bool := do
  let r ← withTransparency .all (whnf (← mkAppM ``Cleap.Bridge.A7Rules.needs #[f, mkNatLit 0]))
  return !r.isConstOf ``false

/-- **Whether the `let` at `path` binds what nothing reads** (step A8, Z2): `e₂` does not need the
variable, and something is allocated for `e₁` (an unknown, a choice, an atom), whose root the program
then fixes nowhere. The bound term is dropped, as for a body `nzero`. A bound term that allocates
nothing is translated and paired as before. -/
def bindsUnread (roots : Roots) (path : Path) (e₂ : Expr) : MetaM Bool := do
  unless roots.toList.any (fun (p, _) => (0 :: path).isSuffixOf p) do return false
  return !(← needsVar e₂)

/-! ## Reference terms -/

/-- `KicsLean.N.L`. -/
def refTy : Expr := mkConst ``KicsLean.N.L

/-- `.hole (.prog p)`. -/
def mkHoleProg (p : Expr) : Expr :=
  mkApp (mkConst ``KicsLean.N.L.hole) (mkApp (mkConst ``KicsLean.ID.prog) p)

/-- `choice2 (.prog c) (fun _ => a) (fun _ => b)` at the reference type. -/
def mkChoice2 (c a b : Expr) : MetaM Expr := do
  let ka := mkLambda `_u .default (mkConst ``Unit) a
  let kb := mkLambda `_u .default (mkConst ``Unit) b
  mkAppOptM ``Cleap.choice2 #[some refTy, none, some (mkApp (mkConst ``KicsLean.ID.prog) c),
    some ka, some kb]

/-- The runtime relation of a source relation. -/
def relOfExpr (rel : Expr) : MetaM Expr := do
  match (← whnf rel).constName? with
  | some ``Cleap.Source.Rel.le => return mkConst ``KicsLean.LinRel.le
  | some ``Cleap.Source.Rel.eq => return mkConst ``KicsLean.LinRel.eq
  | _ => refuse m!"an atom relation that is not a constructor:{indentExpr rel}"

/-- The key of a position mark in a marked prediction. -/
def posKey : Name := `cleap.path

/-- Marks a predicted term with the position it was predicted for (step A6.3, Z7). A mark is
metadata, so it changes no meaning; the emitted target carries none. -/
def markPos (path : Path) (t : Expr) : Expr :=
  .mdata (KVMap.empty.insert posKey (.ofName (path.foldr (fun n m => .num m n) .anonymous))) t

/-- The position a mark holds (`markPos`). -/
def markedPos? (d : MData) : Option Path :=
  match d.find posKey with
  | some (.ofName n) => some (go n)
  | _ => none
where
  go : Name → Path
    | .num m n => n :: go m
    | _ => []

/-- **The scrutinee of the inner case of a match of three alternatives** (step A7): the variable's
target, which is `zero` or `succ w` there. -/
def knownAt (path : Path) (s : Expr) (τ : List Expr) : MetaM (Option Expr) := do
  let (c, args) ← viewTm s
  unless c == ``Cleap.Source.Tm.var do refuse m!"internal: the case at {toString path} is not on a variable"
  let some t := τ[← varIdx args[2]!]? | refuse m!"internal: a variable outside the environment at {toString path}"
  let t ← whnfR (← instantiateMVars t).consumeMData
  match t.getAppFn.constName? with
  | some ``KicsLean.N.L.zero => return none
  | some ``KicsLean.N.L.succ => return some t.appArg!
  | _ => refuse m!"internal: the predecessor inspected at {toString path} is not a known constructor:{indentExpr t}"

/-- **The translation.** The predicted reference term of the source term `e` at fuel `n`, under
the environment `τ` (the bound terms, innermost first). With `marks`, every predicted term carries
the position it was predicted for (`markPos`), a variable's occurrence outside its bound term's:
for the diagnosis of a mismatch only. -/
partial def tgt (roots : Roots) (marks : Bool) (path : Path) (e : Expr) (τ : List Expr)
    (n : Expr) : MetaM Expr := do
  let (c, args) ← viewTm e
  let root : MetaM Expr := match roots.get? path with
    | some m => pure m
    | none => refuse m!"internal: no root allocated at {toString path}"
  let t ← match c with
    | ``Cleap.Source.Tm.var => do
      let i ← varIdx args[2]!
      match τ[i]? with
      | some t => pure t
      | none => refuse m!"a variable outside the environment: #{i}"
    | ``Cleap.Source.Tm.nzero => pure (mkConst ``KicsLean.N.L.zero)
    | ``Cleap.Source.Tm.failed => pure (mkConst ``KicsLean.N.L.fail)
    | ``Cleap.Source.Tm.succ =>
      pure <| mkApp (mkConst ``KicsLean.N.L.succ) (← tgt roots marks (0 :: path) args[1]! τ n)
    | ``Cleap.Source.Tm.free => pure (mkHoleProg (← root))
    | ``Cleap.Source.Tm.choice =>
      mkChoice2 (← root) (← tgt roots marks (0 :: path) args[2]! τ n)
        (← tgt roots marks (1 :: path) args[3]! τ n)
    | ``Cleap.Source.Tm.guard => do
      let (cc, cargs) ← viewTm args[2]!
      if cc == ``Cleap.Source.Tm.eq then
        refuse m!"a guard on strict equality `=:=` (a unification) at {toString path}: the generated \
          pairing has no rule for unification (t6's route stays by hand)"
      unless cc == ``Cleap.Source.Tm.atom do
        refuse m!"a guard whose condition is not an atom (`{cc}`) at {toString path}: not in V4's table"
      let ops ← (← atomOps cargs[2]!).mapM fun (k, i) => do
        match τ[i]? with
        | some t => mkAppM ``Prod.mk #[k, t]
        | none => refuse m!"an atom operand outside the environment: #{i}"
      let opsE ← mkListLit (← mkAppM ``Prod #[mkConst ``Int, refTy]) ops
      let b ← mkAppM ``KicsLean.linAtom #[← root, ← relOfExpr cargs[1]!, opsE, cargs[3]!]
      mkAppM ``KicsLean.ensure.L #[n, b, ← tgt roots marks (1 :: path) args[3]! τ n]
    | ``Cleap.Source.Tm.let_ => do
      -- A body that never demands its variable (`Demandless.nzero`): the bound term is not
      -- translated, so it imposes nothing (`CmpF.letDrop`, `Snd.letDrop`).
      if ← isNZero args[4]! then return (if marks then markPos path else id) (mkConst ``KicsLean.N.L.zero)
      if ← bindsUnread roots path args[4]! then
        return ← tgt roots marks (1 :: path) args[4]! (mkConst ``KicsLean.N.L.cut :: τ) n
      let t₁ ← tgt roots marks (0 :: path) args[3]! τ n
      tgt roots marks (1 :: path) args[4]! (t₁ :: τ) n
    | ``Cleap.Source.Tm.recNat => do
      let ts ← tgt roots marks (0 :: path) args[2]! τ n
      let tz ← withLocalDeclD `j (mkConst ``Nat) fun j => do
        mkLambdaFVars #[j] (← tgt roots marks (1 :: path) args[3]! τ j)
      let st ← withLocalDeclD `j (mkConst ``Nat) fun j =>
        withLocalDeclD `p refTy fun p => withLocalDeclD `q refTy fun q => do
          mkLambdaFVars #[j, p, q] (← tgt roots marks (2 :: path) args[4]! (q :: p :: τ) j)
      pure (mkAppN (mkConst ``Cleap.Bridge.PairRec.recL) #[tz, st, n, ts])
    | ``Cleap.Source.Tm.rec2 => do
      let ts ← tgt roots marks (0 :: path) args[2]! τ n
      let (tz, to, st) ← withLocalDeclD `j (mkConst ``Nat) fun j => do
        let tz ← mkLambdaFVars #[j] (← tgt roots marks (1 :: path) args[3]! τ j)
        let to ← mkLambdaFVars #[j] (← tgt roots marks (2 :: path) args[4]! τ j)
        let st ← withLocalDeclD `p refTy fun p => withLocalDeclD `q refTy fun q => do
          mkLambdaFVars #[j, p, q] (← tgt roots marks (3 :: path) args[5]! (q :: p :: τ) j)
        pure (tz, to, st)
      pure (mkAppN (mkConst ``Cleap.Bridge.A8RecTwo.rec2L) #[tz, to, st, n, mkConst ``false, ts])
    | ``Cleap.Source.Tm.caseNat => do
      if roots.isInner path then
        -- The predecessor is known: the branch it selects (`knownZero`, `knownSucc`).
        let t ← match ← knownAt path args[2]! τ with
          | none => tgt roots marks (1 :: path) args[3]! τ n
          | some w => tgt roots marks (2 :: path) args[4]! (w :: τ) n
        return if marks then markPos path t else t
      let ts ← tgt roots marks (0 :: path) args[2]! τ n
      let tz ← tgt roots marks (1 :: path) args[3]! τ n
      if roots.isThree path then
        -- The successor branch at the two known predecessors (`Snd.caseThree`, `Cmp.caseThree`).
        let zero := mkConst ``KicsLean.N.L.zero
        let succ := mkConst ``KicsLean.N.L.succ
        let ta ← tgt roots marks (2 :: path) args[4]! (zero :: τ) n
        let tb ← withLocalDeclD `w refTy fun w => do
          mkLambdaFVars #[w] (← tgt roots marks (2 :: path) args[4]! (mkApp succ w :: τ) n)
        let F ← withLocalDeclD `m (mkConst ``Nat) fun m => do
          mkLambdaFVars #[m] (mkAppN (mkConst ``Cleap.Bridge.PVal.caseL) #[m, ta, tb])
        let t := mkAppN (mkConst ``Cleap.Bridge.A7Case.caseV) #[n, tz, F, ts]
        return if marks then markPos path t else t
      let tf ← withLocalDeclD `p refTy fun p => do
        mkLambdaFVars #[p] (← tgt roots marks (2 :: path) args[4]! (p :: τ) n)
      pure (mkAppN (mkConst ``Cleap.Bridge.PVal.caseL) #[n, tz, tf, ts])
    | ``Cleap.Source.Tm.eq =>
      refuse m!"strict equality `=:=` (a unification) at {toString path}: the generated pairing has no \
        rule for it (t6's route stays by hand)"
    | ``Cleap.Source.Tm.checked =>
      refuse m!"a checked conditional at {toString path}: the generated pairing has no rule for it"
    | _ => refuse m!"the source construct `{c}` at {toString path}: not a number construct of V4's table"
  return if marks then markPos path t else t

/-! ## Generated reference forms of callees -/

/-- `Cleap.Std.N.L`, the lifted numbers. -/
def liftedTy : Expr := mkConst ``Cleap.Std.N.L

/-- Proves a structure of equations whose every field is `rfl`: `ctor` applied to its
parameters; each field is checked by `isDefEq` first. -/
def rflFields (ctor : Expr) (what : MessageData) : MetaM Expr := do
  let ty ← inferType ctor
  forallTelescopeReducing ty fun fs _ => do
    let mut args : Array Expr := #[]
    for f in fs do
      let fty ← instantiateForall (← inferType f) #[]
      let pf ← forallTelescopeReducing fty fun xs eq => do
        let some (_, l, r) := eq.eq? | refuse m!"{what}: a field that is not an equation"
        unless ← isDefEq l r do
          refuse m!"{what}: the field{indentExpr eq}\nis not `rfl`"
        mkLambdaFVars xs (← mkEqRefl l)
      args := args.push pf
    return mkAppN ctor args

/-- The declaration a matcher belongs to: trailing `match_<n>` components stripped (as Lean names a
matcher `f.match_1` after the declaration `f` being elaborated). -/
def matcherParent : Name → Name
  | .str p s => if s.startsWith "match_" && (s.drop 6).all Char.isDigit then matcherParent p
      else .str p s
  | n => n

/-- **No orphan auxiliary in a generated term** (W7 of doc/TASK-E9.md; F4 of REPORT-G3). Pattern
matching syntax in a generated term (`let ⟨..⟩ := ..`, `match`) makes Lean add a matcher while the
term is elaborated, and a generator elaborates its terms outside any declaration, so the matcher
belongs to no declaration and no record holds it. The emitted type and value may use a matcher of
this module only when it belongs to a declaration (a user's definition, a recorded generated one);
otherwise the emission is refused, naming the matcher. Imported matchers are their own modules'. -/
def checkNoOrphanMatcher (n : Name) (ty val : Expr) : MetaM Unit := do
  let env ← getEnv
  let orphans := ((ty.getUsedConstants ++ val.getUsedConstants).filter fun c =>
    (env.getModuleIdxFor? c).isNone && Lean.Meta.isMatcherCore env c &&
      !env.contains (matcherParent ((privateToUserName? c).getD c))).toList.eraseDups
  unless orphans.isEmpty do
    throwError m!"internal: the generated term of `{n}` uses the matcher(s) {orphans}, which \
      belong to no declaration: a generated term avoids pattern-matching syntax (`let ⟨..⟩ := ..`, \
      `match`), or its generator records the auxiliary (W7 of doc/TASK-E9.md)"

/-- Adds a generated theorem and records it for the audit (rule P). -/
def addGenTheorem (n : Name) (ty val : Expr) : MetaM Unit := do
  let ty ← instantiateMVars ty
  let val ← instantiateMVars val
  if ty.hasMVar || val.hasMVar then
    refuse m!"internal: `{n}` is not fully determined"
  checkNoOrphanMatcher n ty val
  Meta.check val
  unless ← isDefEq (← inferType val) ty do
    refuse m!"internal: `{n}`'s proof does not have its statement"
  addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := val })
  if ← Cleap.Meta.Atomic.recordable n then Cleap.Meta.recordGeneratedProofs #[n]
  -- Test hook (doc/TASK-E9.md W2): an injected failure after a declaration.
  Cleap.Meta.Atomic.checkpoint "decl"

/-- `toRef` of a lifted term whose free variables are lifted numbers, pushed through the number
constructors; `sub` gives the reference variable of each substituted variable. Anything else is
kept under `toRef` when it mentions no substituted variable. -/
partial def pushRef (sub : Array (Expr × Expr)) (e : Expr) : MetaM Expr := do
  if let some (_, r) := sub.find? (·.1 == e) then return r
  let e ← whnfR e
  match e.getAppFn.constName? with
  | some ``Cleap.Std.N.L.succ => return mkApp (mkConst ``KicsLean.N.L.succ) (← pushRef sub e.appArg!)
  | some ``Cleap.Std.N.L.zero => return mkConst ``KicsLean.N.L.zero
  | _ =>
    if sub.any (fun (v, _) => e.containsFVar v.fvarId!) then
      refuse m!"a recursion step that is not built from number constructors:{indentExpr e}"
    mkAppM ``Cleap.Std.N.L.toRef #[e]

/-- The equation of `G` (one level of a generated recursion) at the constructor `ctor`. -/
def eqnAt (G : Name) (ctor : Name) : MetaM Name := do
  let some eqs ← getEqnsFor? G | refuse m!"`{G}` has no equation lemmas"
  for eq in eqs do
    let ty ← inferType (mkConst eq)
    let hit ← forallTelescopeReducing ty fun _ b => do
      let some (_, l, _) := b.eq? | return false
      return l.getAppNumArgs > 0 && l.appArg!.getAppFn.constName? == some ctor
    if hit then return eq
  refuse m!"`{G}` has no equation at `{ctor}`"

/-- **`f.toRef_rec` for a plain unary recursion** (step V7.3, W7): `(f.L n x).toRef = recL z' st' n
x.toRef`, by `PairRecGen.IsRecL.toRef` with every field `rfl`. The source term and the rules treat
a recursion with no fixed parameter and one with one alike: the fixed parameter is a variable of
the environment `τ`, and the reference form is `recL` in both. Only the recognition of the lifted
recursion differs, by the arity of `f.G`. -/
def recToRefUnary (L : Name) (thm : Name) : MetaM Name := do
  let f := L.getPrefix
  let G := f ++ `G
  let Gc := mkConst G
  let eqZ ← eqnAt G ``Cleap.Std.N.L.zero
  let eqS ← eqnAt G ``Cleap.Std.N.L.succ
  let z ← forallTelescopeReducing (← inferType (mkConst eqZ)) fun xs b => do
    let some (_, _, r) := b.eq? | refuse m!"`{eqZ}` is not an equation"
    if r.containsFVar xs[0]!.fvarId! then refuse m!"`{G}`'s zero branch uses its continuation"
    mkLambdaFVars #[xs[1]!] r
  let st ← forallTelescopeReducing (← inferType (mkConst eqS)) fun xs b => do
    let some (_, l, r) := b.eq? | refuse m!"`{eqS}` is not an equation"
    let rec_ := mkAppN Gc #[xs[0]!, xs[1]!, xs[2]!]
    let r' ← kabstract r rec_
    withLocalDeclD `r liftedTy fun rv => do
      let r'' := r'.instantiate1 rv
      if r''.containsFVar xs[0]!.fvarId! then
        refuse m!"`{G}`'s step uses its continuation beyond the recursive call:{indentExpr l}"
      mkLambdaFVars #[xs[1]!, xs[2]!, rv] r''
  let z' ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    mkLambdaFVars #[n] (← pushRef #[] (← whnfCore (mkApp z n)))
  let st' ← withLocalDeclD `n (mkConst ``Nat) fun n =>
    withLocalDeclD `p liftedTy fun p => withLocalDeclD `r liftedTy fun r =>
    withLocalDeclD `p' refTy fun p' => withLocalDeclD `q' refTy fun q' => do
      let body ← pushRef #[(p, p'), (r, q')] (← whnfCore (mkAppN st #[n, p, r]))
      mkLambdaFVars #[n, p', q'] body
  let hL ← rflFields (← mkAppOptM ``Cleap.Bridge.PairRecGen.IsRecL.mk
    #[some (mkConst L), some Gc]) m!"`{L}` (fuel levels)"
  let hG ← rflFields (← mkAppOptM ``Cleap.Bridge.PairRecGen.IsRecG.mk
    #[some Gc, some z, some st]) m!"`{G}` (one level)"
  let hz ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let l ← mkAppM ``Cleap.Std.N.L.toRef #[mkApp z n]
    unless ← isDefEq l (mkApp z' n) do refuse m!"`{G}`'s zero branch is not `rfl` in toRef"
    mkLambdaFVars #[n] (← mkEqRefl l)
  let hst ← withLocalDeclD `n (mkConst ``Nat) fun n =>
    withLocalDeclD `p liftedTy fun p => withLocalDeclD `r liftedTy fun r => do
      let l ← mkAppM ``Cleap.Std.N.L.toRef #[mkAppN st #[n, p, r]]
      let rr := mkAppN st' #[n, ← mkAppM ``Cleap.Std.N.L.toRef #[p],
        ← mkAppM ``Cleap.Std.N.L.toRef #[r]]
      unless ← isDefEq l rr do refuse m!"`{G}`'s step is not `rfl` in toRef"
      mkLambdaFVars #[n, p, r] (← mkEqRefl l)
  let val ← mkAppOptM ``Cleap.Bridge.PairRecGen.IsRecL.toRef
    #[some (mkConst L), some Gc, some z, some st, some hL, some hG, some z', some st',
      some hz, some hst]
  let ty ← Core.betaReduce (← instantiateMVars (← inferType val))
  addGenTheorem thm ty val
  return thm

/-- The level of a generated recursion below a successor, for a recursion whose match inspects the
predecessor (step A8): `G`'s equation at `succ` calls another generated level of the same function. -/
def belowSuccessor? (G : Name) : MetaM (Option Name) := do
  let some eqs ← getEqnsFor? G | return none
  for eq in eqs do
    let hit ← forallTelescopeReducing (← inferType (mkConst eq)) fun _ b => do
      let some (_, l, r) := b.eq? | return none
      unless l.getAppNumArgs > 0 && l.appArg!.getAppFn.isConstOf ``Cleap.Std.N.L.succ do return none
      let some A := r.getAppFn.constName? | return none
      return if A != G && G.getPrefix.isPrefixOf A && A.getString! == "G" then some A else none
    if hit.isSome then return hit
  return none

/-- **`f.toRef_rec` for a recursion with three alternatives** (step A8, H3): `(f.L n args).toRef =
rec2L z' o' st' n false x.toRef`, by `A8RecTwo.IsRec2P.toRef` with every field `rfl`. `G` is the level
on the number and `A` the one below a successor. With no fixed parameter, the parameter of the
evidence is `Unit`; with one, it is that number. -/
def recToRefTwo (L A : Name) (thm : Name) : MetaM Name := do
  let G := L.getPrefix ++ `G
  let M := A.getPrefix ++ `L
  let ar := (← inferType (mkConst G)).getForallArity
  unless ar == 4 || ar == 5 do
    refuse m!"`{L}` is a recursion with three alternatives and {ar - 4} fixed parameters: the table \
      reads one at most (step A8)"
  let par := ar == 5
  let P := if par then liftedTy else mkConst ``Unit
  let natTy := mkConst ``Nat
  -- The argument order of a fuel level, read off its equation at a successor level.
  let order (L G : Name) : MetaM (Nat × Nat) := do
    let some eqL := (← getEqnsFor? L).bind (·[1]?) | refuse m!"`{L}` is not a fuel recursion"
    forallTelescopeReducing (← inferType (mkConst eqL)) fun _ b => do
      let some (_, _, r) := b.eq? | refuse m!"`{eqL}` is not an equation"
      lambdaTelescope r fun xs body => do
        unless body.isAppOf G && body.getAppNumArgs == ar && xs.size == ar - 3 do
          refuse m!"`{L}` is not the fuel level of `{G}`"
        let gargs := body.getAppArgs
        let some ix := xs.idxOf? gargs[ar - 1]! | refuse m!"`{L}` does not recur on an argument"
        unless par do return (0, ix)
        let some ip := xs.idxOf? gargs[3]! | refuse m!"`{L}` changes its parameter in the recursive call"
        return (ip, ix)
  -- The adaptors put the parameter first, or ignore the `Unit` standing for none.
  let level (L G : Name) : MetaM Expr := do
    let (ip, ix) ← order L G
    withLocalDeclD `n natTy fun n => withLocalDeclD `b P fun b => withLocalDeclD `x liftedTy fun x => do
      let args := if !par then #[x] else if ip < ix then #[b, x] else #[x, b]
      mkLambdaFVars #[n, b, x] (mkAppN (mkConst L) (#[n] ++ args))
  let Lad ← level L G
  let Mad ← level M A
  let cont ← mkArrow P (← mkArrow liftedTy liftedTy)
  let one (G : Name) : MetaM Expr := do
    if par then return mkConst G
    withLocalDeclD `k cont fun k => withLocalDeclD `ka cont fun ka => withLocalDeclD `n natTy fun n =>
      withLocalDeclD `b P fun b => withLocalDeclD `x liftedTy fun x =>
        mkLambdaFVars #[k, ka, n, b, x] (mkAppN (mkConst G) #[mkApp k b, mkApp ka b, n, x])
  let Gad ← one G
  let Aad ← one A
  -- An alternative, from the equation at its constructor: a function of the fuel and the parameter.
  let base (G : Name) : MetaM Expr := do
    forallTelescopeReducing (← inferType (mkConst (← eqnAt G ``Cleap.Std.N.L.zero))) fun _ b => do
      let some (_, l, r) := b.eq? | refuse m!"internal: not an equation"
      let a := l.getAppArgs
      if r.containsFVar a[0]!.fvarId! || r.containsFVar a[1]!.fvarId! then
        refuse m!"`{G}`'s alternative at zero uses its continuation"
      withLocalDeclD `b P fun u => mkLambdaFVars #[a[2]!, if par then a[3]! else u] r
  let z ← base G
  let o ← base A
  let st ← forallTelescopeReducing (← inferType (mkConst (← eqnAt A ``Cleap.Std.N.L.succ))) fun _ b => do
    let some (_, l, r) := b.eq? | refuse m!"internal: not an equation"
    let a := l.getAppArgs
    let p := a[ar - 1]!.appArg!
    let r' ← kabstract r (mkAppN (mkConst G) (a.set! (ar - 1) p))
    withLocalDeclD `r liftedTy fun rv => do
      let r'' := r'.instantiate1 rv
      if r''.containsFVar a[0]!.fvarId! || r''.containsFVar a[1]!.fvarId! then
        refuse m!"`{A}`'s step uses its continuation beyond the recursive call:{indentExpr l}"
      withLocalDeclD `b P fun u => mkLambdaFVars #[a[2]!, if par then a[3]! else u, p, rv] r''
  -- Their reference forms, and that `toRef` takes one to the other by `rfl`.
  let toRef (e : Expr) := mkApp (mkConst ``Cleap.Std.N.L.toRef) e
  let nb (k : Expr → Expr → MetaM Expr) : MetaM Expr :=
    withLocalDeclD `n natTy fun n => withLocalDeclD `b P fun b => k n b
  let refBase (e : Expr) : MetaM Expr := nb fun n b => do
    mkLambdaFVars #[n, b] (← pushRef #[] (← whnfCore (mkApp2 e n b)))
  let z' ← refBase z
  let o' ← refBase o
  let st' ← nb fun n b => withLocalDeclD `p liftedTy fun p => withLocalDeclD `r liftedTy fun r =>
    withLocalDeclD `p' refTy fun p' => withLocalDeclD `q' refTy fun q' => do
      mkLambdaFVars #[n, b, p', q']
        (← pushRef #[(p, p'), (r, q')] (← whnfCore (mkAppN st #[n, b, p, r])))
  let rflAt (what : String) (l r : Expr) : MetaM Expr := do
    unless ← isDefEq l r do refuse m!"`{L}`'s {what} is not `rfl` in toRef"
    mkEqRefl l
  let hz ← nb fun n b => do
    mkLambdaFVars #[n, b] (← rflAt "alternative at zero" (toRef (mkApp2 z n b)) (mkApp2 z' n b))
  let ho ← nb fun n b => do
    mkLambdaFVars #[n, b] (← rflAt "alternative at one" (toRef (mkApp2 o n b)) (mkApp2 o' n b))
  let hst ← nb fun n b => withLocalDeclD `p liftedTy fun p => withLocalDeclD `r liftedTy fun r => do
    mkLambdaFVars #[n, b, p, r] (← rflAt "step" (toRef (mkAppN st #[n, b, p, r]))
      (mkAppN st' #[n, b, toRef p, toRef r]))
  let hL ← rflFields (← mkAppOptM ``Cleap.Bridge.A8RecTwo.IsRec2LP.mk
    #[some P, some Lad, some Mad, some Gad, some Aad]) m!"`{L}` (fuel levels)"
  let hG ← rflFields (← mkAppOptM ``Cleap.Bridge.A8RecTwo.IsRec2P.mk
    #[some P, some Gad, some Aad, some z, some o, some st]) m!"`{G}` (one level)"
  let core ← mkAppOptM ``Cleap.Bridge.A8RecTwo.IsRec2P.toRef
    #[some P, some Gad, some Aad, some z, some o, some st, some z', some o', some st', some Lad,
      some Mad, some hL, some hG, some hz, some ho, some hst]
  -- The statement in `f.L`'s own argument order, beta-reduced.
  let (ip, ix) ← order L G
  let decls := if par then #[(`a, liftedTy), (`b, liftedTy)] else #[(`x, liftedTy)]
  let (ty, val) ← withLocalDeclD `n natTy fun n => withLocalDeclsDND decls fun xs => do
    let pf := mkAppN core #[n, if par then xs[ip]! else mkConst ``Unit.unit, xs[ix]!]
    let ty ← Core.betaReduce (← instantiateMVars (← inferType pf))
    return (← mkForallFVars (#[n] ++ xs) ty, ← mkLambdaFVars (#[n] ++ xs) pf)
  addGenTheorem thm ty val
  return thm

/-- **`f.toRef_rec`**: the reference form of a generated recursion `f.L` with one fixed
parameter, `(f.L n args).toRef = recL z' st' n x.toRef`, by `IsRecP.toRef` with every field `rfl`.
Generated once per function. -/
def recToRef (L : Name) : MetaM Name := do
  let f := L.getPrefix
  let thm := f ++ `toRef_rec
  if (← getEnv).contains thm then return thm
  let G := f ++ `G
  -- W4/W8 (Q25): a recursion whose step allocates takes a supply; the table doesn't read it, and
  -- the refusal names the premise that has no generated proof for such a family.
  if ((← inferType (mkConst L)).find? (·.isConstOf ``KicsLean.Supply)).isSome then
    refuse m!"`{L}` takes a supply (its step allocates): the table doesn't read a recursion \
      that allocates (step V7 W8, Q25). The premise such a family would need, its support at \
      every fuel (`hts` of `CmpF.caseRec`, `hzs`/`hfs` of `CmpF.recNat`), isn't generated for it"
  -- Step A8: three alternatives, two mutually recursive levels.
  if let some A ← belowSuccessor? G then return ← recToRefTwo L A thm
  -- W7: plain unary recursion, `f.G : (N.L → N.L) → Nat → N.L → N.L`.
  if (← inferType (mkConst G)).getForallArity == 3 then
    return ← recToRefUnary L thm
  -- The successor level of `f.L` fixes the argument order of `f.G` (parameters, then scrutinee).
  let some eqsL ← getEqnsFor? L | refuse m!"`{L}` has no equation lemmas"
  let some eqL := eqsL[1]? | refuse m!"`{L}` is not a fuel recursion"
  let perm ← forallTelescopeReducing (← inferType (mkConst eqL)) fun _ b => do
    let some (_, _, r) := b.eq? | refuse m!"`{eqL}` is not an equation"
    lambdaTelescope r fun xs body => do
      unless body.isAppOf G && xs.size == 2 do
        refuse m!"`{L}` is not a generated recursion with at most one fixed parameter (two or \
          more are outside the table, step V7 W8), nor a match on one number whose alternatives are `0` and \
          `succ p`, or `0`, `succ 0` and `succ (succ w)`, with numbers as results"
      let gargs := body.getAppArgs
      unless gargs.size == 4 do refuse m!"`{G}` does not take one parameter and a scrutinee"
      let some ip := xs.idxOf? gargs[2]! |
        refuse m!"`{L}` changes its parameter in the recursive call (outside the table, step V7 W8)"
      let some ix := xs.idxOf? gargs[3]! | refuse m!"`{L}` does not recur on an argument"
      return (ip, ix)
  let (ip, ix) := perm
  -- The adaptor `fun n b x => f.L n …` puts the parameter before the scrutinee.
  let Lad ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `b liftedTy fun b =>
    withLocalDeclD `x liftedTy fun x => do
      let args := if ip < ix then #[b, x] else #[x, b]
      mkLambdaFVars #[n, b, x] (mkAppN (mkConst L) (#[n] ++ args))
  let Gc := mkConst G
  -- The zero branch and the step, from `f.G`'s equations.
  let eqZ ← eqnAt G ``Cleap.Std.N.L.zero
  let eqS ← eqnAt G ``Cleap.Std.N.L.succ
  let z ← forallTelescopeReducing (← inferType (mkConst eqZ)) fun xs b => do
    let some (_, _, r) := b.eq? | refuse m!"`{eqZ}` is not an equation"
    if r.containsFVar xs[0]!.fvarId! then refuse m!"`{G}`'s zero branch uses its continuation"
    mkLambdaFVars #[xs[1]!, xs[2]!] r
  let st ← forallTelescopeReducing (← inferType (mkConst eqS)) fun xs b => do
    let some (_, l, r) := b.eq? | refuse m!"`{eqS}` is not an equation"
    let rec_ := mkAppN Gc #[xs[0]!, xs[1]!, xs[2]!, xs[3]!]
    let r' ← kabstract r rec_
    withLocalDeclD `r liftedTy fun rv => do
      let r'' := r'.instantiate1 rv
      if r''.containsFVar xs[0]!.fvarId! then
        refuse m!"`{G}`'s step uses its continuation beyond the recursive call:{indentExpr l}"
      mkLambdaFVars #[xs[1]!, xs[2]!, xs[3]!, rv] r''
  -- The reference zero branch and step.
  let z' ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `b liftedTy fun b => do
    mkLambdaFVars #[n, b] (← pushRef #[] (← whnfCore (mkAppN z #[n, b])))
  let st' ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `b liftedTy fun b =>
    withLocalDeclD `p liftedTy fun p => withLocalDeclD `r liftedTy fun r =>
    withLocalDeclD `p' refTy fun p' => withLocalDeclD `q' refTy fun q' => do
      let body ← pushRef #[(p, p'), (r, q')] (← whnfCore (mkAppN st #[n, b, p, r]))
      mkLambdaFVars #[n, b, p', q'] body
  let hL ← rflFields (← mkAppOptM ``Cleap.Bridge.PairGenRules.IsRecLP.mk
    #[some liftedTy, some Lad, some Gc]) m!"`{L}` (fuel levels)"
  let hG ← rflFields (← mkAppOptM ``Cleap.Bridge.PairGenRules.IsRecP.mk
    #[some liftedTy, some Gc, some z, some st]) m!"`{G}` (one level)"
  let hz ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `b liftedTy fun b => do
    let l ← mkAppM ``Cleap.Std.N.L.toRef #[mkAppN z #[n, b]]
    unless ← isDefEq l (mkAppN z' #[n, b]) do refuse m!"`{G}`'s zero branch is not `rfl` in toRef"
    mkLambdaFVars #[n, b] (← mkEqRefl l)
  let hst ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `b liftedTy fun b =>
    withLocalDeclD `p liftedTy fun p => withLocalDeclD `r liftedTy fun r => do
      let l ← mkAppM ``Cleap.Std.N.L.toRef #[mkAppN st #[n, b, p, r]]
      let rr := mkAppN st' #[n, b, ← mkAppM ``Cleap.Std.N.L.toRef #[p],
        ← mkAppM ``Cleap.Std.N.L.toRef #[r]]
      unless ← isDefEq l rr do refuse m!"`{G}`'s step is not `rfl` in toRef"
      mkLambdaFVars #[n, b, p, r] (← mkEqRefl l)
  let core ← mkAppOptM ``Cleap.Bridge.PairGenRules.IsRecP.toRef
    #[some liftedTy, some Lad, some Gc, some z, some st, some hL, some hG, some z', some st',
      some hz, some hst]
  -- The statement in `f.L`'s own argument order, beta-reduced.
  let (ty, val) ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `a liftedTy fun a =>
    withLocalDeclD `b liftedTy fun b => do
      let xs := #[a, b]
      let pv := xs[ip]!
      let xv := xs[ix]!
      let pf := mkAppN core #[n, pv, xv]
      let ty ← Core.betaReduce (← instantiateMVars (← inferType pf))
      return (← mkForallFVars #[n, a, b] ty, ← mkLambdaFVars #[n, a, b] pf)
  addGenTheorem thm ty val
  return thm

/-- `toRef` of a step body over the lifted predecessor `p` and recursive result `q`, normalised by
`simp only` with `toRef` through a binary choice and the number constructors, and the two lifted
variables replaced by their reference counterparts `p'`, `q'`. Refuses a body whose `toRef` keeps
`p` or `q` under anything else. Returns the reference body and the simp proof of
`(body).toRef = result[p.toRef / p', q.toRef / q']`. -/
def stepRefS (G : Name) (body p q p' q' : Expr) : MetaM (Expr × Expr) := do
  let mut thms : SimpTheorems := {}
  for l in #[``Cleap.Bridge.AtomPairedGen.toRef_choice2, ``Cleap.Bridge.PairGenRules.toRef_succ,
      ``Cleap.Bridge.PairGenRules.toRef_zero] do
    thms ← thms.addConst l
  let ctx ← Simp.mkContext {} (simpTheorems := #[thms])
  let lhs ← mkAppM ``Cleap.Std.N.L.toRef #[body]
  let (r, _) ← simp lhs ctx
  let pf ← match r.proof? with
    | some pr => pure pr
    | none => mkEqRefl lhs
  let pr ← mkAppM ``Cleap.Std.N.L.toRef #[p]
  let qr ← mkAppM ``Cleap.Std.N.L.toRef #[q]
  let e₁ := (← kabstract r.expr qr).instantiate1 q'
  let e := (← kabstract e₁ pr).instantiate1 p'
  if e.containsFVar p.fvarId! || e.containsFVar q.fvarId! then
    refuse m!"`{G}`'s step is not built from number constructors and binary choices over its \
      recursive result:{indentExpr body}"
  return (e, pf)

/-- **Where a level takes its supply (step V24.1)**: the position among its binders, implicit and
instance binders counted. -/
inductive SupplyPlace where
  /-- The one binder whose type is written `Supply`. -/
  | at (i : Nat)
  /-- The level takes no supply: a rigid recursion. -/
  | none
  /-- Several binders are supplies: which of them a call's own is, isn't determined. -/
  | several (is : List Nat)
  /-- A binder may be a supply that this reader doesn't recognise. -/
  | unknown (why : String)
  deriving DecidableEq, Repr

/-- **The supply's place in level `G`, from its type (step V24.1, S1 to S3)**, never from the lifter's
record. `Supply` abbreviates `Path`, so a binder's type is read as it is written: reduced, no binder
would be a supply, and every level would look rigid. A binder that is a path only when reduced is
therefore not taken for "no supply". -/
def supplyPlace (G : Name) : MetaM SupplyPlace := do
  let ty := (← getConstInfo G).type
  let arity := ty.getForallBinderNames.length
  forallTelescopeReducing ty fun xs _ => do
    unless xs.size == arity do
      return .unknown s!"its type has {xs.size} parameters, and {arity} are written"
    let mut is := #[]
    for h : i in [:xs.size] do
      let t := (← inferType xs[i]).consumeMData
      if t.isConstOf ``KicsLean.Supply then is := is.push i
      else if ← withNewMCtxDepth <| isDefEq t (mkConst ``KicsLean.Path) then
        return .unknown s!"parameter {i} is a path that isn't written `Supply`"
    return match is.toList with
      | [] => .none
      | [i] => .at i
      | is => .several is

/-- The arguments at position `i` of the recursive calls of `G` in `e`, one per occurrence that has as many
arguments as `G` has binders, `arity`. -/
partial def recCallArgs (G : Name) (arity i : Nat) (e : Expr) (acc : Array Expr) : Array Expr :=
  match e with
  | .app .. =>
    let args := e.getAppArgs
    let acc := if e.getAppFn.isConstOf G && args.size ≥ arity then
        match args[i]? with
        | some a => acc.push a
        | none => acc
      else acc
    args.foldl (fun acc a => recCallArgs G arity i a acc) (recCallArgs G arity i e.getAppFn acc)
  | .lam _ t b _ | .forallE _ t b _ => recCallArgs G arity i b (recCallArgs G arity i t acc)
  | .letE _ t v b _ =>
    recCallArgs G arity i b (recCallArgs G arity i v (recCallArgs G arity i t acc))
  | .mdata _ b | .proj _ _ b => recCallArgs G arity i b acc
  | _ => acc

/-- **The supplies of the recursive calls of `G` in `e`**, one per occurrence, given where `G` takes its
supply. Refuses when that place isn't determined (S2). -/
def recCallSupplies (G : Name) (place : SupplyPlace) (e : Expr) : MetaM (Array Expr) := do
  match place with
  | .none => return #[]
  | .at i => return recCallArgs G (← getConstInfo G).type.getForallBinderNames.length i e #[]
  | .several is => refuse m!"`{G}` takes supplies at positions {is}: the supply of a recursive call \
      isn't determined, so two calls at one supply couldn't be told (step V24.1)"
  | .unknown why => refuse m!"where `{G}` takes its supply isn't understood ({why}): two recursive \
      calls at one supply couldn't be told (step V24.1)"

/-- Whether a callee calls a function argument at most once per path: a binary choice, a
`NonDet.choice`, a matcher (one arm), or a lifted type's registered narrowing. -/
def modelledConsumer (head : Expr) : MetaM Bool := do
  let .const n _ := head | return false
  if n == ``Cleap.choice2 || n == ``KicsLean.NonDet.choice then return true
  if ← isMatcher n then return true
  match Cleap.Meta.findIn Cleap.Meta.liftedTypeExt (← getEnv) n.getPrefix.getPrefix with
  | some info => return info.narrow == n
  | none => return false

/-- **Positions of the recursive calls (allowlist, step V13 G3).** `some` reason when a recursive
call of `G` occurs where one occurrence in `G.eq_def` may stand for several calls after inlining.
A call may occur (1) in a data position (an argument whose type, normalised, is not a function, and
not a call missing arguments), (2) inside a function handed to a modelled consumer (`modelledConsumer`: at most one
call of it per path), or (3) as the whole value of a `let`/`have` or beta-redex binding (a bound
*result*, shared). Anything else (a bound or passed closure, a call missing arguments, a compound
bound value containing a call) is refused. -/
partial def recCallFault (G : Name) (arity : Nat) (e : Expr) : MetaM (Option MessageData) :=
  go e
where
  hasG (v : Expr) : Bool := (v.find? (·.isConstOf G)).isSome
  oneCall (v : Expr) : Bool :=
    v.isAppOf G && v.getAppNumArgs == arity && v.getAppArgs.all (!hasG ·)
  boundBad (v : Expr) : Option MessageData :=
    if hasG v && !oneCall v then
      some m!"a binding whose value contains a recursive call without being one call's result"
    else none
  go (e : Expr) : MetaM (Option MessageData) := do
    match e with
    | .letE n t v b _ =>
      if let some m := boundBad v then return some m
      if let some m ← go t then return some m
      if let some m ← go v then return some m
      withLetDecl n t v fun x => go (b.instantiate1 x)
    | .app .. =>
      let head := e.getAppFn
      let args := e.getAppArgs
      if let .lam .. := head then
        if let some v := args[0]? then
          if let some m := boundBad v then return some m
      if head.isConstOf G && args.size < arity then
        return some m!"a recursive call missing arguments (a function value)"
      -- by type, not syntax: any function-valued argument containing a call (a lambda, or an
      -- application returning a closure) is a closure its callee may invoke more than once
      for a in args do
        if hasG a && (← whnf (← inferType a)).isForall then
          unless a.consumeMData.isLambda && (← modelledConsumer head) do
            return some m!"a function containing a recursive call handed to `{head}`, whose calls \
              of it are not modelled"
      if let some m ← go head then return some m
      for a in args do
        if let some m ← go a then return some m
      return none
    | .lam n t b bi | .forallE n t b bi =>
      if let some m ← go t then return some m
      withLocalDecl n bi t fun x => go (b.instantiate1 x)
    | .mdata _ x | .proj _ _ x => go x
    | _ => return none

/-! ### The exception to refusal G3 (steps V24.4 and V25)

**Who may lift the refusal.** The policy is an argument of every check (`G3Policy`). With the exception, the
checker is the two declarations of `g3CheckerNames` in module `g3CheckerModule`, looked up in the environment
that is being checked. No cell holds it, so nothing that was loaded or run before can matter.

**The checker proposes, and the validator decides.** The checker names a theorem. `evidenceFault?` accepts it
only if it is a registered generated proof of the obligation on the unit as it is now, by the allowed axioms.
The obligation's statement is above this module, so the checker gives it too (`G3Checker.obligation`). That
function is trusted: it has to read the unit again and state what refusal G3 protects. `G3Checker.propose`
isn't trusted: no answer of it can lift a refusal without such a theorem.

**One checked result (step V26.1).** The checker gives the statement together with the data that it is about:
the unit's term, its table of operations and its sites. The validator reads the sites itself, compares, and
returns all of it with the theorem as a `CheckedUnit`. Whoever needs the term or the table takes them from
there, and never out of the theorem's type.

**The arm, compared here (step V27.3).** Beside the term the checker gives a writer: what the level's arm is for a
term and a table. The validator applies it to the ones handed over, and compares the result with the arm in the
level's unfolding equation, before any reduction (`writtenArm`). So a term that leaves a call out, or says of
one that it never runs, is found whatever the checker's own decision made of it.

**And what the arm hands its calls to (step V28).** An arm may delay a call and hand it to a function of the unit,
such as a matcher. That function can run it twice and discard a result, and no value shows it. So the writer gives
the arms of these functions too, and the validator compares every one with the function's unfolding equation
(`functionFault?`). Which functions have to be there is the validator's own reading (`unwritten?`): every one that
is handed something that may run a call.

**And the rest of the unit (step V29).** The level's other arms and its fuel function are compared like that too.
The validator asks for both by the unit's name (`requiredFault?`), whatever the writer offers.

**What these comparisons rest on (steps V30 to V33).** Two texts that agree show nothing about their meaning if both
were elaborated in the scope of the module that asks: an instance, a macro or a coercion there changes both alike, and
can change which unit the obligation is about. So a checker has to make its statement and its text from templates that
were elaborated once, in a module of its own, and to name every instance. The checker in `g3CheckerModule` does. Its
own checks of the unit's types, instances and arms are kept beside the comparison. Still trusted are the templates,
the statement, Lean's unfolding equations and conversion, and the readers here and in the checker. -/

/-- **Whether the exception to refusal G3 is considered (step V25.1, H1).** The comparisons of steps V18, V20
and V22 are `ordinary`: they ask what the checks say by themselves, and the exception rests on their answers. -/
inductive G3Policy where
  | ordinary
  | withException
  deriving DecidableEq, Repr

/-- **A call's site as it is written in a level**, for a call that is given a supply of its own. -/
structure G3Site where
  /-- The number of the site below the level's supply; `none` where that isn't a literal. -/
  digit : Option Nat
  /-- Whether the call is the level's own, and not another function's. -/
  isRec : Bool
  deriving DecidableEq, Repr

/-- **An obligation with the data that it is about (step V26, K1, K2)**: the term, the table of operations, and
the sites of the calls in the term, in the order in which the step is written. As an expression this is how
`g3_obligation%` hands over all four. It means its statement. -/
def G3Stated.{u, v} {T : Type u} {O : Type v} (_term : T) (_table : O) (_sites : List (Nat × Bool))
    (statement : Prop) : Prop := statement

/-- What the checker reads of a level, and states about it. -/
structure G3Reading where
  /-- The step's occurrences before inlining, as the class writes them. -/
  term : Expr
  /-- The pure operations that the term names by number. -/
  table : Expr
  sites : List G3Site
  /-- What must be proved, about this term and this table. -/
  statement : Expr

/-- `g3_obligation% G`: what must be proved of level `G` for refusal G3 to be lifted, as a `G3Stated`. -/
syntax (name := g3Obligation) "g3_obligation% " ident : term

/-- **A function of a unit, as the checker writes it (step V28, U1)**: for each constructor of what the function
matches on, the arm: a closed function of the equation's variables and of the constructor's arguments. -/
structure G3Function where
  name : Name
  /-- Which of the equation's variables it matches on, counted from 0 (step V29). -/
  on : Nat
  arms : List (Name × Expr)
  deriving Inhabited

/-- What the checker writes for a unit. -/
structure G3Written where
  /-- The level's arm with calls at sites in it, from the term and the table: a closed function of the level's
  arguments and of what the arm binds. -/
  arm : Expr
  /-- The rest of the unit, from names and types: the level itself with its other arms, its fuel function, and the
  functions that a call is handed to. -/
  functions : List G3Function
  deriving Inhabited

/-- `G3Written` as an expression, which is how `g3_written%` hands it over: the level's arm, and the rest. -/
def G3Text.{u, v} {A : Sort u} {B : Sort v} (_arm : A) (_functions : B) : Unit := ()

/-- One arm of one function, and the rest; `()` is the end. The function and the constructor are constants, without
arguments, and `_on` is a literal. -/
def G3TextArm.{u, v, w, x} {F : Sort u} {C : Sort v} {A : Sort w} {B : Sort x} (_function : F) (_on : Nat)
    (_constructor : C) (_arm : A) (_rest : B) : Unit := ()

/-- What a checker writes, as an expression. -/
def G3Written.toText (w : G3Written) : MetaM Expr := do
  let rest ← (w.functions.flatMap fun f => f.arms.map (f, ·)).foldrM (init := mkConst ``Unit.unit)
    fun (f, c, arm) rest => do
      mkAppM ``G3TextArm #[← mkConstWithLevelParams f.name, mkRawNatLit f.on, ← mkConstWithLevelParams c, arm, rest]
  mkAppM ``G3Text #[w.arm, rest]

/-- The arms of a `G3TextArm`, each with its function and its constructor. -/
partial def G3Written.armsOf (e : Expr) (acc : Array ((Name × Nat) × Name × Expr) := #[]) :
    MetaM (Array ((Name × Nat) × Name × Expr)) := do
  if e.isConstOf ``Unit.unit then return acc
  let_expr G3TextArm _ _ _ _ f on c arm rest := e | throwError "what it writes for a function isn't given in its parts"
  let (some f, some c) := (f.constName?, c.constName?) | throwError "it writes an arm of no function"
  let some on := on.rawNatLit? | throwError "it doesn't say what a function matches on"
  armsOf rest (acc.push ((f, on), c, arm))

/-- The parts of a `G3Text`. -/
def G3Written.ofText (e : Expr) : MetaM G3Written := do
  let_expr G3Text _ _ arm rest := e | throwError "what it writes for the level isn't given in its parts"
  let arms := (← armsOf rest).toList
  return { arm, functions := (arms.map (·.1)).eraseDups.map fun f => {
    name := f.1, on := f.2, arms := arms.filterMap fun (g, c, arm) => if g == f then some (c, arm) else none } }

/-- `g3_written% G term table`: the arm of level `G` with calls in it, as the checker writes it from a term and a
table (step V27.3), with the rest of the unit (steps V28 and V29): a `G3Text`. -/
syntax (name := g3Written) "g3_written% " ident ppSpace term:max ppSpace term:max : term

/-- `g3_evidence% G`: the theorem that is to prove it. -/
syntax (name := g3Evidence) "g3_evidence% " ident : term

/-- **A checker of the exception (steps V25.3 and V27.3)**. Each function takes a level, and throws its reason
where it has nothing to give. -/
structure G3Checker where
  /-- **Trusted.** What must be proved of the level, with the unit's data as it is read now. -/
  obligation : Name → MetaM G3Reading
  /-- **Trusted.** The arm that a level has for a term and a table, from these alone, and the rest of the unit, from
  names and types. -/
  write : Name → (term table : Expr) → MetaM G3Written
  /-- Not trusted. The theorem that is to prove it. -/
  propose : Name → MetaM Name

/-- The module that holds the checker. -/
def g3CheckerModule : Name := `Cleap.Bridge.V24Checker

/-- The elaborators that are the checker: of `g3_obligation%`, of `g3_written%`, and of `g3_evidence%`. -/
def g3CheckerNames : Name × Name × Name :=
  (`Cleap.Bridge.V24Checker.obligation, `Cleap.Bridge.V24Checker.written, `Cleap.Bridge.V24Checker.evidence)

/-- The elaborator `decl` of syntax `kind` in the current environment, `none` where there isn't one. Another
elaborator of the same syntax is passed over, since a module mustn't have the authority by registering one. For
the same reason one of this name from any other module, the current file included, is an error. -/
def g3Elaborator? (kind decl : Name) : MetaM (Option Elab.Term.TermElab) := do
  let env ← getEnv
  let some entry := (Elab.Term.termElabAttribute.getEntries env kind).find? (·.declName == decl) | return none
  let home := (env.getModuleIdxFor? decl).bind (env.header.moduleNames[·]?)
  unless home == some g3CheckerModule do
    throwError "`{decl}` is not the one of module `{g3CheckerModule}`"
  return some entry.value

/-- The parts of a `G3Stated`. The sites have to be written out. -/
def G3Reading.ofStated (e : Expr) : MetaM G3Reading := do
  let_expr G3Stated _ _ term table sites statement := e | throwError "its obligation isn't given with its data"
  let some (_, sites) := sites.listLit? | throwError "its obligation's sites aren't written out"
  let sites ← sites.mapM fun e => do
    let_expr Prod.mk _ _ d b := e | throwError "its obligation's sites aren't written out"
    let some d := d.nat? | throwError "its obligation's sites aren't written out"
    return { digit := some d, isRec := b.isConstOf ``Bool.true : G3Site }
  return { term, table, sites, statement }

/-- **The checker of a policy (step V25.2, H2)**, from the current environment. `none` where the exception
isn't considered, and where there is no checker. Lean evaluates the declarations and checks their type, where it
keeps the elaborators of an environment. -/
def G3Policy.checker : G3Policy → MetaM (Option G3Checker)
  | .ordinary => return none
  | .withException => do
    let some obl ← g3Elaborator? ``g3Obligation g3CheckerNames.1 | return none
    let some wr ← g3Elaborator? ``g3Written g3CheckerNames.2.1 | return none
    let some evid ← g3Elaborator? ``g3Evidence g3CheckerNames.2.2 | return none
    return some {
      obligation := fun G => do G3Reading.ofStated (← (obl (← `(g3_obligation% $(mkIdent G))) none).run')
      write := fun G term table => (do
        let term ← Elab.Term.exprToSyntax term
        let table ← Elab.Term.exprToSyntax table
        G3Written.ofText (← instantiateMVars (← wr (← `(g3_written% $(mkIdent G) $term $table)) none)) :
          Elab.TermElabM G3Written).run'
      propose := fun G => do
        let e ← (evid (← `(g3_evidence% $(mkIdent G))) none).run'
        let some thm := e.constName? | throwError "its evidence is not a theorem's name"
        return thm }

/-- **Whether theorem `thm` is evidence of type `ty`**: it is a registered generated proof, its type is `ty`,
not merely its name the expected one, and its axioms are allowed. The reason when it is not. -/
def evidenceFault? (thm : Name) (ty : Expr) : MetaM (Option String) := do
  let some ci := (← getEnv).find? thm | return some s!"there is no `{thm}`"
  unless ci matches .thmInfo _ do return some s!"`{thm}` is not a theorem"
  unless (Cleap.Meta.generatedProofExt.getState (← getEnv)).contains thm do
    return some s!"`{thm}` is not a registered generated proof"
  unless ci.type == ty do return some s!"`{thm}` has another type than this unit's"
  let extra := (← collectAxioms thm).toList.filter (!Cleap.Meta.proofAxioms.contains ·)
  unless extra.isEmpty do return some s!"`{thm}` rests on {extra}"
  return none

/-- **Runs a function of the checker apart.** It leaves no trace: the state is put back, whatever it did, and
so is the count of heartbeats, of which it gets the usual number for itself. Its failure is a reason like any
other, running out of heartbeats included. -/
def runApart {α : Type} (x : MetaM α) : MetaM (Except String α) := do
  let start ← IO.getNumHeartbeats
  let r ← withoutModifyingState <| withCurrHeartbeats <|
    tryCatchRuntimeEx (.ok <$> x) fun e => return .error (← (← addMessageContextFull e.toMessageData).toString)
  IO.setNumHeartbeats start
  return r

/-- **The calls of `e` that are given a site of a supply**, in the order in which they are written. `G` is the
level, `place` where it takes its supply, and `s` its own supply. A site of another supply has no digit. -/
partial def sitesIn (G : Name) (place : SupplyPlace) (s : Expr) (e : Expr) (acc : Array G3Site := #[]) :
    MetaM (Array G3Site) :=
  match e with
  | .app .. => do
    let head := e.getAppFn
    let args := e.getAppArgs
    let mut acc ← sitesIn G place s head acc
    for h : i in [:args.size] do
      let a := args[i]
      if a.isAppOfArity ``Cleap.Supply.site 2 then
        let j := a.appFn!.appArg!
        let digit ← if j.hasLooseBVars || a.appArg! != s then pure none
          else pure (← whnf j).rawNatLit?
        acc := acc.push { digit, isRec := head.isConstOf G && place == .at i }
      acc ← sitesIn G place s a acc
    return acc
  | .lam _ t b _ | .forallE _ t b _ => do sitesIn G place s b (← sitesIn G place s t acc)
  | .letE _ t v b _ => do sitesIn G place s b (← sitesIn G place s v (← sitesIn G place s t acc))
  | .mdata _ b | .proj _ _ b => sitesIn G place s b acc
  | _ => return acc

/-- **The sites of level `G`, read here (step V26, K2)**: from its unfolding equation, where a bound call is one
occurrence. The reader knows no class, and shares nothing with the checker's. -/
def sitesOf (G : Name) : MetaM (List G3Site) := do
  let some eqDef ← getUnfoldEqnFor? G (nonRec := true) | throwError "`{G}` has no unfolding equation"
  let place ← supplyPlace G
  let .at i := place | throwError "`{G}` has no one supply"
  forallTelescopeReducing (← inferType (mkConst eqDef)) fun _ b => do
    let some (_, l, r) := b.eq? | throwError "`{eqDef}` is not an equation"
    let some s := l.getAppArgs[i]? | throwError "`{eqDef}` is not an equation of `{G}`"
    return (← sitesIn G place s (zetaSupplies r)).toList

/-- An expression without metadata, and without the mark that Lean puts on a `let` whose value its body doesn't
need (`have`). Nothing in it is reduced, and no binding is dropped. -/
def asWritten : Expr → Expr
  | .mdata _ e => asWritten e
  | .app f a => .app (asWritten f) (asWritten a)
  | .lam n t b i => .lam n (asWritten t) (asWritten b) i
  | .forallE n t b i => .forallE n (asWritten t) (asWritten b) i
  | .letE n t v b _ => .letE n (asWritten t) (asWritten v) (asWritten b) false
  | .proj s i e => .proj s i (asWritten e)
  | e => e

/-- **The arm of level `G` that makes the calls, read here (step V27.3)**: in its unfolding equation, the one
alternative of its match with a site in it. `k` gets the equation's variables, those that the alternative binds,
and the arm. A site in two alternatives, or outside them, is a reason to withhold: one arm is compared. -/
def writtenArm {β : Type} (G : Name) (k : Array Expr → Array Expr → Expr → MetaM β) : MetaM β := do
  let some eqDef ← getUnfoldEqnFor? G (nonRec := true) | throwError "`{G}` has no unfolding equation"
  forallTelescope (← inferType (mkConst eqDef)) fun xs b => do
    let some (_, _, r) := b.eq? | throwError "`{eqDef}` is not an equation"
    let some m ← matchMatcherApp? r.consumeMData | throwError "`{G}` is not written as one match"
    let sited (e : Expr) : Bool := (e.find? (·.isConstOf ``Cleap.Supply.site)).isSome
    let [alt] := (m.alts.filter sited).toList | throwError "`{G}` doesn't have one arm with calls"
    if sited m.motive || (m.params ++ m.discrs ++ m.remaining).any sited then
      throwError "`{G}` makes a call outside its arms"
    lambdaTelescope alt fun ys arm => k xs ys (asWritten arm)

/-- **Whether level `G`'s arm is the one that was written for it (step V27.3)**: the two as expressions, up to
the names of bound variables and what `asWritten` leaves out. The reason when it isn't. -/
def armFault? (G : Name) (written : Expr) : MetaM (Option String) :=
  writtenArm G fun xs ys arm => do
    let w := asWritten (written.beta (xs ++ ys))
    if w == arm then return none
    let text (e : Expr) : MetaM String := do (← addMessageContextFull m!"{e}").toString
    return some s!"the arm written from its term is not the one in `{G}`.\n\
      Written: {← text w}\nIn the level: {← text arm}"

/-- **The arms of function `F`, read here (step V28, U3)**: its unfolding equation is one match on one of its
variables, and nothing outside it. For each alternative, `k` gets the equation's variables, the alternative's
constructor and that one's arguments, and the arm. An alternative that isn't for one constructor with any
arguments is a reason to withhold. The number says which variable the match is on. -/
def functionArms {β : Type} (F : Name) (k : Array Expr → Name → Array Expr → Expr → MetaM β) :
    MetaM (Nat × Array β) := do
  let some eqDef ← getUnfoldEqnFor? F (nonRec := true) | throwError "`{F}` has no unfolding equation"
  forallTelescope (← inferType (← mkConstWithLevelParams eqDef)) fun xs b => do
    let some (_, l, r) := b.eq? | throwError "`{eqDef}` is not an equation"
    unless l.getAppFn.isConstOf F && l.getAppArgs == xs do
      throwError "`{eqDef}` is not the equation of `{F}` on its variables"
    let some m ← matchMatcherApp? r.consumeMData | throwError "`{F}` is not written as one match"
    let (true, #[some on]) := (m.remaining.isEmpty, m.discrs.map xs.idxOf?) |
      throwError "`{F}` is not one match on one of its variables, and nothing else"
    unless ← m.params.allM fun p => return xs.contains p || (← isType p) do
      throwError "`{F}` computes something outside its arms"
    -- the motive as a variable: an alternative's type is then the motive at its pattern
    let head := mkAppN (mkConst m.matcherName m.matcherLevels.toList) m.params
    forallBoundedTelescope (← inferType head) (some 1) fun motive ty => do
      let mut alts ← instantiateForall ty m.discrs
      let mut found := #[]
      for alt in m.alts do
        let .forallE _ altTy rest _ := alts | throwError "`{F}` has an alternative of no type"
        alts := rest
        found := found.push (← forallTelescope altTy fun ys res => do
          let #[pat] := res.getAppArgs | throwError "`{F}` has an alternative without a pattern"
          unless motive.contains res.getAppFn do throwError "`{F}` has an alternative without a pattern"
          let some (c, args) ← constructorApp'? pat | throwError "`{F}` has an alternative for no constructor: {pat}"
          let fields := args.extract c.numParams args.size
          -- an alternative that binds nothing takes a unit
          unless fields.all ys.contains && fields.toList.eraseDups.length == fields.size &&
              (ys.size == fields.size || (fields.isEmpty && ys.size == 1)) do
            throwError "`{F}` has an alternative for some of a constructor's values: {pat}"
          k xs c.name fields (asWritten (alt.beta ys)))
      return (on, found)

/-- **Whether function `f` is the one that was written for it (step V28, U2 and U3)**: it matches on the same
variable, every arm is the written one, as in `armFault?`, and there is none missing and none too many. The reason
when it isn't. -/
def functionFault? (f : G3Function) : MetaM (Option String) := do
  let text (e : Expr) : MetaM String := do (← addMessageContextFull m!"{e}").toString
  let (on, read) ← functionArms f.name fun xs c ys arm => do
    let [written] := f.arms.filter (·.1 == c) |
      return (c, some s!"`{f.name}` has an arm for `{c}`, and {(f.arms.filter (·.1 == c)).length} are written")
    let w := asWritten (written.2.beta (xs ++ ys))
    if w == arm then return (c, none)
    return (c, some s!"the arm written for `{c}` is not the one in `{f.name}`.\n\
      Written: {← text w}\nIn the function: {← text arm}")
  unless on == f.on do return some s!"`{f.name}` matches on its variable {on}, and {f.on} is written"
  if let some why := read.findSome? (·.2) then return some why
  for (c, _) in f.arms do
    unless (read.filter (·.1 == c)).size == 1 do
      return some s!"an arm is written for `{c}`, and `{f.name}` has {(read.filter (·.1 == c)).size}"
  return none

/-- **What `e` hands something to that may run a call (step V28)**: the head of each application with a function
for an argument that mentions a site, or a variable that is a function. The heads that `known` holds, and those
whose calls of what they are handed are modelled (`modelledConsumer`), are left out.

Where the head is a variable, it stands for what the function's caller gave it, and so do the other variables that
the function is given: a level hands its predicate to the level below (step V29). The caller is compared too. So an
argument counts there only if it mentions a site, or a function that `e` binds by a `let` (`bound`). -/
partial def handedTo (known : Expr → Bool) (e : Expr) (acc : Array Expr := #[]) (bound : Array FVarId := #[]) :
    MetaM (Array Expr) := do
  let isFn (x : Expr) : MetaM Bool := return (← whnf (← inferType x)).isForall
  match e with
  | .app .. => do
    let head := e.getAppFn
    let args := e.getAppArgs
    let delayed ← args.anyM fun a => do
      unless ← isFn a do return false
      if (a.find? (·.isConstOf ``Cleap.Supply.site)).isSome then return true
      (collectFVars {} a).fvarIds.anyM fun x =>
        return (!head.isFVar || bound.contains x) && (← isFn (.fvar x))
    let acc := if delayed && !known head && !(← modelledConsumer head) then acc.push head else acc
    args.foldlM (init := ← handedTo known head acc bound) fun acc a => handedTo known a acc bound
  | .lam n t b i => withLocalDecl n i t fun x => handedTo known (b.instantiate1 x) acc bound
  | .letE n t v b _ => do
    let acc ← handedTo known v acc bound
    withLocalDeclD n t fun x => handedTo known (b.instantiate1 x) acc (bound.push x.fvarId!)
  | .mdata _ b | .proj _ _ b => handedTo known b acc bound
  | _ => return acc

/-- **A function that would have to be written and isn't (step V28)**: one that the level's arm, or an arm of a
written function, hands something that may run a call. The reason when there is one. -/
def unwritten? (G : Name) (w : G3Written) : MetaM (Option String) := do
  let known (e : Expr) : Bool := e.isConstOf G || w.functions.any (e.isConstOf ·.name)
  for (what, arm) in (G, w.arm) :: w.functions.flatMap fun f => f.arms.map fun (_, arm) => (f.name, arm) do
    if let some head := (← handedTo known arm)[0]? then
      return some s!"`{what}` hands a function that may run a call to `{← ppExpr head}`, which is not written"
  return none

/-- The fuel function of the unit whose level is `G`. -/
def fuelOf (G : Name) : MetaM Name := do
  let .str u "G" := G | throwError "`{G}` is not a unit's level"
  return .str u "L"

/-- **Whether the unit itself is written (step V29)**: its level and its fuel function, by the unit's name, and no
function in two versions. The reason when it isn't. -/
def requiredFault? (G : Name) (w : G3Written) : MetaM (Option String) := do
  let names := w.functions.map (·.name)
  for f in [G, ← fuelOf G] do
    unless names.contains f do return some s!"`{f}` is part of the unit, and is not written"
  if let some f := names.find? fun f => names.count f != 1 then return some s!"`{f}` is written twice"
  return none

/-- **The level as a function with all its arms (step V29)**: those written from names and types, and the one written
from the term, for the constructor whose arm in the level has a site. -/
def withCallArm (w : G3Written) (f : G3Function) : MetaM G3Function := do
  let (_, cs) ← functionArms f.name fun _ c _ arm =>
    return if (arm.find? (·.isConstOf ``Cleap.Supply.site)).isSome then some c else none
  let #[c] := cs.filterMap id | throwError "`{f.name}` doesn't have one arm with calls"
  return { f with arms := f.arms ++ [(c, w.arm)] }

/-- **Whether the unit of level `G`, and every function that it hands a call to, is what was written.** The reason
when one isn't. -/
def writtenFault? (G : Name) (w : G3Written) : MetaM (Option String) := do
  if let some why ← armFault? G w.arm then return some why
  if let some why ← unwritten? G w then return some why
  if let some why ← requiredFault? G w then return some why
  w.functions.findSomeM? fun f => do functionFault? (← if f.name == G then withCallArm w f else pure f)

/-- Sites as text: the digit, with `r` for a call of the level itself. -/
def G3Site.line (l : List G3Site) : String :=
  " ".intercalate (l.map fun x => (x.digit.map toString).getD "?" ++ if x.isRec then "r" else "")

/-- Whether statement `e` mentions data `x`: as it stands, or as the definition of a constant. -/
def mentionsData (env : Environment) (e x : Expr) : Bool :=
  (e.find? (· == x)).isSome || e.getUsedConstants.any fun n => match env.find? n with
    | some (.defnInfo ci) => ci.value == x
    | _ => false

/-- **A unit that validation has accepted (step V26, K1)**: what was read of it, what was stated on that, and
the theorem that proves it. The constructor is private, so a value of this type was made by `g3Exception`.

It is good for the environment that it was made in (K3), and nothing in it can show that another one is the
same: the names could stand for something else there. A rule that emits asks again, where it emits. -/
structure CheckedUnit where
  private mk ::
  /-- The unit's level. -/
  level : Name
  /-- The step's occurrences before inlining, as the class writes them. -/
  term : Expr
  /-- The pure operations that the term names by number. -/
  table : Expr
  /-- The sites of the step's calls as they are written, read by the validator. -/
  sites : List G3Site
  /-- What was proved, of this term and this table. -/
  statement : Expr
  /-- The theorem of that type. -/
  thm : Name

/-- What the exception comes to for a level that refusal G3 would refuse. -/
inductive G3Exception where
  /-- No exception is considered, or no checker is in scope. -/
  | none
  /-- There is a checker, and the refusal stands. -/
  | withheld (why : String)
  /-- The unit, with the theorem that lifts the refusal. -/
  | proved (unit : CheckedUnit)

/-- What a refusal adds; `none` when it is lifted. Without a checker it adds nothing. -/
def G3Exception.withheld? : G3Exception → Option String
  | .none => some ""
  | .withheld why => some s!"\nThe exception to this refusal is withheld: {why}"
  | .proved _ => Option.none

/-- **The trusted step (step V25.3)**: whether a checker's proposal lifts refusal G3 for level `G`. The theorem
is examined in the environment as it was before the checker ran.

Four slips of the trusted `obligation` are caught here (steps V26 and V27): a statement that says nothing about the
level; one about other data than was handed over with it; data without one of the level's sites, or with
another; and a term that isn't the level's arm, by the arm that `write` gives for it. And so is a function under the
arm that runs what it is handed otherwise than `write` says, or that `write` leaves out (step V28), and so is any
other arm of the level, and its fuel function (step V29). -/
def g3Exception (checker? : MetaM (Option G3Checker)) (G : Name) : MetaM G3Exception := do
  match ← runApart checker? with
  | .error why => return .withheld why
  | .ok Option.none => return .none
  | .ok (some c) =>
    let r ← match ← runApart (c.obligation G) with
      | .error why => return .withheld why
      | .ok r => pure r
    let ty := r.statement
    unless ty.getUsedConstants.contains G do return .withheld s!"its obligation says nothing about `{G}`"
    match ← runApart (fuelOf G) with
      | .error why => return .withheld why
      | .ok L => unless ty.getUsedConstants.contains L do return .withheld s!"its obligation says nothing about `{L}`"
    let env ← getEnv
    unless mentionsData env ty r.term do return .withheld s!"its obligation says nothing about its term"
    unless mentionsData env ty r.table do return .withheld s!"its obligation says nothing about its table"
    let sites ← match ← runApart (sitesOf G) with
      | .error why => return .withheld why
      | .ok sites => pure sites
    unless sites == r.sites do
      return .withheld s!"its obligation is about the sites {G3Site.line r.sites}, and `{G}` is written with \
        {G3Site.line sites}"
    match ← runApart (do writtenFault? G (← c.write G r.term r.table)) with
      | .error why => return .withheld why
      | .ok (some why) => return .withheld why
      | .ok Option.none => pure ()
    match ← runApart (c.propose G) with
    | .error why => return .withheld why
    | .ok thm =>
      match ← evidenceFault? thm ty with
      | some why => return .withheld why
      | Option.none => return .proved { r with level := G, sites, thm }

/-- Two recursive calls at one supply: the supply as printed, and why there is no exception. -/
structure SharedSite where
  site : String
  withheld : String

/-- **Step V13 G3: identity before inlining.** The supply of the first two recursive calls `G … (site
j s) …` that are two occurrences in `G`'s unfolding equation `G.eq_def`, the body before the
equation lemmas inline a `let`/`have`: there a call bound once is one occurrence however often its
result is read, and two occurrences are two independent calls (two identities). `none` when no two
identities share a supply; else the shared supply, printed. Supply aliases are substituted first
(`zetaSupplies`). Calls at the level's own supply (the `choice` and `guard` arms) are the same
invocation and are not counted. A call whose digit or base is bound inside the body (a digit
alias such as `let j := 0`) is refused: the comparison needs every site's position as a literal.
So is a recursive call outside the positions `recCallFault` allows (a data position, a function
handed to a modelled consumer, or the whole value of a binding).

**The exception (steps V24.4 and V25).** Both answers of G3 (a call in a position that isn't allowed, two
calls at one site) are withdrawn for a level whose obligation is proved (`g3Exception`). Nothing else is: the
sites have to be literal all the same. The checker is `checker?`, looked up at most once, and only for a level
that G3 would refuse. Production's checks take it from a policy (`sharedRecSupply`); tests may give another.

`place` is where `G` takes its supply. It is `G`'s own (`supplyPlace`) except in tests, which try a
wrong one (step V24.1, T2). -/
def sharedRecSupplyAt (checker? : MetaM (Option G3Checker)) (place : SupplyPlace) (G : Name) :
    MetaM (Option SharedSite) := do
  let some eqDef ← getUnfoldEqnFor? G (nonRec := true) | refuse m!"`{G}` has no unfolding equation"
  forallTelescopeReducing (← inferType (mkConst eqDef)) fun _ b => do
    let some (_, _, r) := b.eq? | refuse m!"`{eqDef}` is not an equation"
    let arity := (← getConstInfo G).type.getForallBinderNames.length
    -- what the exception came to, once it has been asked for
    let mut asked? : Option G3Exception := none
    if let some why ← recCallFault G arity (zetaSupplies r) then
      let e ← g3Exception checker? G
      asked? := some e
      if let some withheld := e.withheld? then
        refuse m!"`{G}` has {why}: inlining may copy it, so one occurrence in `{G}.eq_def` would \
          stand for several calls; refused (step V13 G3){withheld}"
    let sups := (← recCallSupplies G place (zetaSupplies r)).filter (·.isAppOfArity ``Cleap.Supply.site 2)
    let mut seen : Array (Nat × Expr) := #[]
    for e in sups do
      let j := e.appFn!.appArg!
      let base := e.appArg!
      -- a digit or base supply bound inside the body (`let j := 0; … site j s`) would be inlined by
      -- the equation lemmas: its position is not determined here, so the call is refused
      let d? ← if j.hasLooseBVars || base.hasLooseBVars then pure none
        else do pure (← whnf j).rawNatLit?
      let some d := d? | refuse m!"`{G}` makes a recursive call at a supply whose digit or base is \
        not a literal site of the level's supply in `{G}.eq_def`: its identity cannot be determined \
        before inlining, so the call is refused (step V13 G3)"
      if seen.contains (d, base) then
        let e ← match asked? with
          | some e => pure e
          | none => g3Exception checker? G
        asked? := some e
        if let some withheld := e.withheld? then return some { site := s!"site {d} s", withheld }
      seen := seen.push (d, base)
    return none

/-- **The exception for level `G` in the current environment**, for a rule that needs the unit's data. It is
worked out anew at each call (step V26, K3). -/
def checkedUnit (G : Name) : MetaM G3Exception := g3Exception G3Policy.withException.checker G

/-- The check with the supply's place read from the level's type (step V24.1), under a policy (step V25.1). -/
def sharedRecSupply (policy : G3Policy) (G : Name) : MetaM (Option SharedSite) := do
  sharedRecSupplyAt policy.checker (← supplyPlace G) G

/-! ## The record-guided validator, beside the production checks (step V18, doc/TASK-V18.md)

**V18.1.** The lifter records each sub-supply use where it allocates the site (step V16.3,
`Cleap.Meta.LiftSummary`). The validator reads the body of a unit before inlining (`D.eq_def`,
`readOccs`) and matches each occurrence once against that record, scope by scope
(`Cleap.Bridge.Regions.validate`, proved sound: E1, `validate_sound`): its literal digit at its
base (the unit's supply, or a lifted lambda's own), its receiver, the enclosing unit or lambda, and
whether the context that consumes it may run it more than once (R1). A closure handed to a callee
whose calls of it are not modelled is such a context, as for `recCallFault`; a closure handed to a
Lean matcher, a choice, a registered narrowing or a unit the record names as a one-per-path consumer
(`LiftSummary.consumers`) is not.

**V18.2.** On every supported lift (`recToRefS`, beside `sharedRecSupply` and `recCallFault`) both
run; a disagreement is reported with both verdicts and production's verdict stands (R2).

**V18.3.** A record is found by the declaration it describes (`findRecord`, `recordKeyExt`), and on
consumption the hash of the current declaration is compared with the one recorded (R5). An absent
record means only that the provenance this route needs is unavailable (R4).

**Scope of the reader.** Like the walker (`V10Tests.summaryOf`), the reader is a metaprogram over the
bodies the lifter generates; it is the trusted half of the validator. It refuses, naming the limit:
a site or allocation whose digit is not a closed literal (a digit alias), or whose supply is not
built from a scope's by sites; a sub-supply not handed to a receiver; a supply with an undetermined
path handed to a callee; a supply handed to a local function value or another unknown receiver; a
supply bound by `let` that survives alias substitution (`zetaSupplies`). -/

section RecordValidate

open Cleap.Bridge.Regions

/-- A refusal of `#logic_summary`. -/
def refuseSum {α : Type} (msg : MessageData) : MetaM α :=
  throwError m!"#logic_summary: {msg}"

/-- The callee name the walker gives a constant: its full name. -/
def calleeName (n : Name) : String := n.toString

/-- **Why the validator has no record for a body (step V19.1, doc/TASK-V19.md J1)**: the third
outcome, beside validated and failed, which says nothing about the program. `noKey`: the lifter
wrote no record for the declaration (a hand-written level, R4). `unknownReceiver`: a site is
handed to a function value that neither the lifter nor the reader can name from the body (J5,
the conservative route), named by its binder when it is a local. `arityUnverified`: the lifter's
lambda group of a callee disagrees with the callee's definition, or cannot be read from it.
`returnNotLambda`: a use is handed past a callee's group, and the callee's body does not return a
syntactic lambda, nor a parameter, there (J4: no summary is guessed). `tooManyAlternatives`: more choice
assignments than the validator enumerates (J3). `unknownSupplyOwner`: a supply handed to a
chosen function value that is built neither from a scope's supply nor from nothing (a projection
of a parameter, say), named by the first local it mentions (step V20.0, W2). `returnChainLimit`:
the chain of returned functions `retCheck` follows is longer than its depth budget, at the callee
where the budget ran out (an analysis limit, like `tooManyAlternatives`; not a finding that the
callee returns no lambda; step V20.3, W10). -/
inductive NoRecordCause where
  | noKey
  | unknownReceiver (binder : Option Name)
  | arityUnverified (callee : Name)
  | returnNotLambda (callee : Name)
  | tooManyAlternatives (count : Nat)
  | unknownSupplyOwner (binder : Option Name)
  | returnChainLimit (callee : Name) (depth : Nat)
  deriving Inhabited, BEq, Repr

/-- A cause, as one short line (the records pin family, step V19.1). -/
def NoRecordCause.text : NoRecordCause → String
  | .noKey => "no key"
  | .unknownReceiver none => "unknown receiver"
  | .unknownReceiver (some x) => s!"unknown receiver `{x}`"
  | .arityUnverified c => s!"lambda group of `{c}` unverified"
  | .returnNotLambda c => s!"`{c}` returns no syntactic lambda"
  | .tooManyAlternatives n => s!"{n} choice assignments"
  | .unknownSupplyOwner none => "a supply whose owner is unknown"
  | .unknownSupplyOwner (some x) => s!"a supply whose owner is unknown, from `{x}`"
  | .returnChainLimit c d => s!"a chain of returned functions longer than {d} links, at `{c}` (an analysis limit)"

/-- A verdict of the validator or of the production checks. Step V19.1 (J1): three outcomes,
validated (`accept`), failed validation (`refuse`), and no record (`noRecord`, with its typed
cause), which says nothing about the program. -/
inductive Verdict where
  | accept
  | refuse (why : String)
  | noRecord (cause : NoRecordCause)
  deriving Inhabited, BEq, Repr

/-- Whether two verdicts disagree: one accepts and the other refuses. -/
def Verdict.disagrees : Verdict → Verdict → Bool
  | .accept, .refuse _ | .refuse _, .accept => true
  | _, _ => false

/-- **The record of a body declaration, by key (V18.3, R5).** The keys `recordKeyExt` holds for `D`:
none, provenance unavailable (R4, no more said); two or more, from any modules, refused (no record
is chosen by import order, T4); one, whose recorded hash must be the current declaration's (a
stale record is refused, T3), and whose lift's record must exist. -/
def findRecordIn (D : Name) (keys : Array Cleap.Meta.RecordKey) :
    MetaM (Except Verdict (Cleap.Meta.RecordKey × Cleap.Meta.LiftSummary)) := do
  match keys with
  | #[] => return .error (.noRecord .noKey)
  | #[k] =>
    let some ci := (← getEnv).find? D | return .error (.refuse s!"the record's declaration `{D}` does not exist")
    let some v := ci.value? | return .error (.refuse s!"the record's declaration `{D}` has no body")
    if v.hash != k.hash then
      return .error (.refuse s!"the record of `{D}` (written by `{k.module}`) is stale: it was made for \
        a body with hash {k.hash}, and the declaration's body now has hash {v.hash}")
    let some rec := Cleap.Meta.findIn Cleap.Meta.liftSummaryExt (← getEnv) k.lift |
      return .error (.refuse s!"the key of `{D}` names the lift `{k.lift}`, which has no record")
    return .ok (k, rec)
  | ks =>
    let mods := (ks.toList.map (·.module)).mergeSort (·.toString ≤ ·.toString)
    return .error (.refuse s!"`{D}` has {ks.size} records, written by {mods}: no record is chosen by \
      import order, so all are refused")

/-- `findRecordIn` with the keys the environment holds for `D`. -/
def findRecord (D : Name) : MetaM (Except Verdict (Cleap.Meta.RecordKey × Cleap.Meta.LiftSummary)) := do
  findRecordIn D (((Cleap.Meta.recordKeyExt.getState (← getEnv)).find? D).getD #[])

/-- The body declaration of unit `u`: its level `u.G` if it has one, else `u.L`. -/
def bodyDeclOf (env : Environment) (u : Name) : Name :=
  if env.contains (u ++ `G) then u ++ `G else u ++ `L

/-- The record's function value as the bridge's (step V19.2): a total, structural map. The bridge names
a returned function by its callee; the call is compared beside it (`callFault`, step P22.1). -/
def fnBaseOf : Cleap.Meta.FnBaseRec → FnBase
  | .lam i => .lam i
  | .ret l _ | .fwd l _ _ => .ret (calleeName l)
  | .param k => .param k
  | .contract x => .contract x
  | .choice n a b => .choice n (fnBaseOf a) (fnBaseOf b)

/-- The record's reference as the bridge's (step V19.2). -/
def fnRefOf (r : Cleap.Meta.FnRefRec) : FnRef := { base := fnBaseOf r.base, arrow := r.arrow }

/-- **One form for a delegation to a function value (review of PR 275)**: a parameter's first
arrow is a delegation to the parameter by name (step V16.3), whether the lifter or the reader
reaches it directly or through an alias (`let h := f`); every other reference is a value. -/
def valueCallee (r : Cleap.Meta.FnRefRec) : Callee :=
  match r with
  | { base := .param k, arrow := 0 } => .param k
  | r => .value (fnRefOf r)

/-- The summary entry of one record of unit `unit` (in lambda `lam?`), with identity `[i]`. A call
of the unit itself from its own body is a delegation to the level (`self`); from a lambda's body it
is a call of the unit by name (Fable's ruling: `instUse` renames `self` to the callee). -/
def useOfRec (unit : Name) (lam? : Option Nat) (i : Nat) (r : Cleap.Meta.SiteRec) :
    Except NoRecordCause Use := do
  let path : List Nat := match r.digit with
    | some d => [d]
    | none => []
  let kind : UseKind ← match r.kind with
    | .alloc => pure .alloc
    | .callUnit u =>
      pure (if u == unit && lam?.isNone then .delegate .self else .delegate (.fn (calleeName (u ++ `G))))
    | .callLift l => pure (.delegate (.fn (calleeName l)))
    | .prim f => pure (.delegate (.fn (calleeName f)))
    | .applyParam k => pure (.delegate (.param k))
    | .aux u => pure (.delegate (.fn (calleeName (u ++ `G))))
    | .applyFn f => pure (.delegate (valueCallee f))
    | .applyUnknown x => throw (.unknownReceiver x)
  return { ident := [i], path, kind }

/-- The summary and the origins of unit `unit` (or of its lambda `lam?`) from a run's records. -/
def summaryOfRecs (unit : Name) (lam? : Option Nat) (sum : Cleap.Meta.LiftSummary) :
    Except NoRecordCause (Summary × List (List Nat × String)) := do
  let recs := sum.sites.filter fun r => r.unit == unit && r.lam == lam?
  let mut out : Array Use := #[]
  let mut origins : Array (List Nat × String) := #[]
  for h : i in [:recs.size] do
    let r := recs[i]
    out := out.push (← useOfRec unit lam? i r)
    if let some o := r.origin then origins := origins.push ([i], o.toString)
  return (out.toList, origins.toList)

/-- One active scope of the reader: the supply it hands sites from (the unit's, or a lifted
lambda's own), its scope, and the first function value crossed since that supply was bound (the
reason an occurrence at that supply may run more than once). -/
structure ReadScope where
  base : FVarId
  scope : Scope
  crossed : Option String

/-- What the reader knows of the body's declaration: its name (a call of it from the unit's own
body is the level itself), the level's continuations (the binders before its fuel: a call of one
at the unit's own supply is the same invocation), its function-valued parameters by binder name,
the units the record names as one-per-path consumers (`LiftSummary.consumers`), the arguments of
the declaration's own application on the left of its unfolding equation (`lhs`, all its binders in
order), and the unit's supply (`base`). The last two decide which match alternatives are
administrative (`adminAlt`). -/
structure ReadCtx where
  decl : Name
  conts : Array FVarId
  params : Array (FVarId × String)
  consumers : Array Name
  lhs : Array Expr
  base : FVarId
  /-- The body of the equation's right side, the invocation's entry: only a match that is this
  whole term may have administrative alternatives (a nested match on a declaration argument may
  not, review of PR 254). -/
  entry : Option Expr := none
  /-- The function value each `let`-bound local stands for, found from the body alone (step V19.2,
  Fable's ruling P3): never from the record, or the comparison would be circular. -/
  refs : Std.HashMap FVarId Cleap.Meta.FnRefRec := {}
  /-- The place of the term being read, innermost step first (step P22.1), as step V22 numbers places. -/
  place : List Nat := []

/-- The context at step `i` below the term being read (step P22.1). -/
def ReadCtx.at (cx : ReadCtx) (i : Nat) : ReadCtx := { cx with place := i :: cx.place }

/-- The call at the place being read (step P22.1). -/
def ReadCtx.call (cx : ReadCtx) : Cleap.Meta.CallOcc := .at cx.decl cx.place.reverse

/-- The context with local `x` standing for `r?` (step V19.2). -/
def ReadCtx.withRef (cx : ReadCtx) (x : Expr) : Option Cleap.Meta.FnRefRec → ReadCtx
  | some r => { cx with refs := cx.refs.insert x.fvarId! r }
  | none => cx

/-- A refusal of the reader: the body is outside what it reads. -/
def refuseRead {α : Type} (msg : MessageData) : MetaM α :=
  throwError m!"the validator cannot read the body: {msg}"

/-- The scope and path of a supply built from an active scope's supply by literal sites; `none`
when the term is not built that way. A site whose digit is not a closed literal (a digit alias,
`let j := 0; site j s`) is refused: its position is not determined before inlining (R1). -/
partial def basePath (scopes : List ReadScope) : Expr → MetaM (Option (ReadScope × List Nat))
  | .fvar id => return (scopes.find? (·.base == id)).map (·, [])
  | .mdata _ e => basePath scopes e
  | e@(.app (.app (.const n _) j) t) => do
    if n != ``Cleap.Supply.site then return none
    let some (sc, p) ← basePath scopes t | return none
    if j.hasFVar || j.hasLooseBVars then
      refuseRead m!"a site whose digit is not a literal (a digit alias):{indentExpr e}"
    let some d := (← whnf j).rawNatLit? |
      refuseRead m!"a site whose digit is not a literal:{indentExpr e}"
    return some (sc, d :: p)
  | _ => return none

/-- Marks every active scope as crossing a function value, keeping an earlier reason. -/
def crossAll (scopes : List ReadScope) (why : String) : List ReadScope :=
  scopes.map fun sc => { sc with crossed := sc.crossed <|> some why }

/-- A lifted lambda, standalone (step V18.4, R7): the lambda closed over the variables it mentions
(and those their types mention), in the order of the local context, as a function of them; its
type; and the variables (empty once the reader's telescope is left). A `let`-bound variable
becomes a parameter (captured data), not a `let`. -/
structure StandaloneLam where
  value : Expr
  type : Expr
  vars : Array Expr
  deriving Inhabited

/-- **A site handed to a function that calls returned** (step P22.1, R2): its scope and path, and the
function, by its origin (`Cleap.Meta.FnRefRec.origin`). -/
structure CallUse where
  scope : Scope
  path : List Nat
  fn : Cleap.Meta.FnRefRec
  deriving Inhabited, BEq, Repr

/-- The reader's state: the occurrences read, and the lifted lambdas met, in reading order. -/
structure ReadState where
  occs : Array Occ := #[]
  lams : Array StandaloneLam := #[]
  /-- The first reason met why the validator has no record for this body (step V19.1). -/
  noRecord : Option NoRecordCause := none
  /-- The sites handed to functions that calls returned (step P22.1). -/
  calls : Array CallUse := #[]

/-- Notes a site handed to `r`, if a call returned it (step P22.1). -/
def noteCall (sc : ReadScope) (path : List Nat) (r : Cleap.Meta.FnRefRec) : StateRefT ReadState MetaM Unit :=
  if r.base.returned then
    modify fun st => { st with calls := st.calls.push { scope := sc.scope, path, fn := r.origin } }
  else pure ()

/-- Notes the reason the validator has no record for the body, keeping the first. -/
def noteNoRecord (c : NoRecordCause) : StateRefT ReadState MetaM Unit :=
  modify fun st => { st with noRecord := st.noRecord <|> some c }

/-- Whether the argument `a`, at position `i` of an application of `head` to `args`, is a supply:
the callee's binder there is declared `Supply`, or `a`'s own type is. (`Supply` abbreviates
`List Nat`, so neither type is unfolded: a closed `[]` handed where a supply is expected has type
`List Nat`.) -/
def isSupplyArg (head : Expr) (args : Array Expr) (i : Nat) (a : Expr) : MetaM Bool := do
  if (← instantiateMVars (← inferType a)).consumeMData.isConstOf ``KicsLean.Supply then return true
  let fty ← whnf (← inferType (mkAppN head (args.extract 0 i)))
  match fty with
  | .forallE _ d _ _ => return (← instantiateMVars d).consumeMData.isConstOf ``KicsLean.Supply
  | _ => return false

/-- The lifted function whose lift is `c`, if any (keyed by its source, which may be a skeleton). -/
def liftedFunOf (c : Name) : MetaM (Option Cleap.Meta.LiftedFun) := do
  -- keyed by the source, which may be a skeleton: found by its lift
  return ((Cleap.Meta.liftedFunExt.getState (← getEnv)).toList.find? (·.2.lift == c)).map (·.2)

/-- The links of a chain of returned functions `retCheck` follows past the first (step V20.3, W10). -/
def retDepth : Nat := 8

/-- **The callee's lambda group and the function it returns past it, from its definition (step
V19.2, Fable's ruling P4).** `lf.groupArity` is lifter state, so it is checked against the lift's
own definition: after its fuel (and its supply), exactly `groupArity` value binders, then either
a supply binder (the returned lambda, merged into the telescope) or, through `let`s, a lambda whose
first binder is a supply, or one of the group's own binders, a function whose first binder is a
supply (step V21.5, W9: a returned parameter, whose arrows are the parameter's: the site is handed
to the caller's argument, at the arrow it would have been handed to directly). A returned binder of
a type variable is not one: its arrows can't be read here. The callee's record must be found by key with its current hash (V18.3):
a stale or doubled record is a refusal. `none` when all hold. -/
partial def retCheck (c : Name) (lf : Cleap.Meta.LiftedFun) (depth : Nat := retDepth) :
    MetaM (Option NoRecordCause) := do
  let some ci := (← getEnv).find? c | return some (.arityUnverified c)
  let some v := ci.value? | return some (.arityUnverified c)
  -- `inr callee`: the body returns what `callee`'s call returns past its group (checked in turn)
  let shape ← lambdaTelescope v fun xs body => do
    let isSup (x : Expr) : MetaM Bool := return (← inferType x).isConstOf ``KicsLean.Supply
    -- the binder after which the group's value binders start: the group's supply, or the fuel
    let some k ← (if lf.supply then xs.findIdxM? isSup
        else xs.findIdxM? fun x => return (← inferType x).isConstOf ``Nat) |
      return Sum.inl (some (NoRecordCause.arityUnverified c))
    -- `groupArity` counts the source's type parameters too, which the lift takes before its fuel
    let ntp ← (xs.extract 0 k).foldlM (init := 0) fun acc x => do
      return if (← whnf (← inferType x)).isSort then acc + 1 else acc
    let m := lf.groupArity - ntp
    let rest := xs.extract (k + 1) xs.size
    if rest.size < m then return .inl (some (.arityUnverified c))
    for x in rest.extract 0 m do
      if ← isSup x then return .inl (some (.arityUnverified c))
    -- a callee that takes no supply has no record (no key): accepted only when its returned
    -- lambda does not use the supply an application hands it either
    if rest.size > m then
      unless ← isSup rest[m]! do return .inl (some (.returnNotLambda c))
      return .inl (if !lf.supply && body.containsFVar rest[m]!.fvarId! then some .noKey else none)
    -- the returned value under its `let`s, each opened as a local (review of PR 275), so a
    -- returned call's arguments stay well scoped
    let rec peeled : Expr → MetaM (Sum (Option NoRecordCause) (Name × Cleap.Meta.LiftedFun))
      | .mdata _ e => peeled e
      | .letE n t w lb _ => withLetDecl n t w fun x => peeled (lb.instantiate1 x)
      | b => do
        if let .fvar x := b then
          -- a local alias is what it names; a group binder is a returned parameter (V21.5)
          if let some w ← x.getValue? then return ← peeled w
          if (rest.extract 0 m).contains b then
            if let .forallE _ t _ _ ← whnf (← inferType b) then
              if t.isConstOf ``KicsLean.Supply then return .inl none
        if let .lam _ t lb _ := b then
          unless t.isConstOf ``KicsLean.Supply do return .inl (some (.returnNotLambda c))
          return .inl (if !lf.supply && lb.hasLooseBVar 0 then some .noKey else none)
        -- a call of another lifted function covering exactly its group returns that function's
        -- returned function (step V19.2: a chain of returns, each link checked)
        if let .const c' _ := b.getAppFn then
          if let some lf' ← liftedFunOf c' then
            let args := b.getAppArgs
            let mut sups := 0
            for h : i in [:args.size] do
              if ← isSupplyArg b.getAppFn args i args[i] then sups := sups + 1
            if sups == (if lf'.supply then 1 else 0) then
              return .inr (c', lf')
        return .inl (some (.returnNotLambda c))
    peeled body
  let ok ← match shape with
    | .inl r => pure r
    | .inr (c', lf') =>
      -- W10 (step V20.3): an exhausted budget is an analysis limit, not a non-lambda
      if depth == 0 then pure (some (.returnChainLimit c' retDepth)) else retCheck c' lf' (depth - 1)
  if ok.isSome then return ok
  if !lf.supply then return none
  match ← findRecord (bodyDeclOf (← getEnv) c.getPrefix) with
  | .ok _ => return none
  | .error (.noRecord cause) => return some cause
  | .error (.refuse why) => refuseRead m!"the callee `{c}` whose returned function receives a site \
      has no usable record: {why}"
  | .error .accept => return none

/-- Checks every returned function a reference names (step V19.2, J4): a site handed to one is
read only when the callee's group and return are its definition's, and its record is current. -/
partial def checkRef : Cleap.Meta.FnBaseRec → StateRefT ReadState MetaM Unit
  | .ret c _ | .fwd c _ _ => do
    let some lf ← liftedFunOf c | noteNoRecord (.arityUnverified c)
    if let some why ← retCheck c lf then noteNoRecord why
  | .choice _ a b => do checkRef a; checkRef b
  | _ => return

/-- Whether an application stops between an arrow's supply and its value (review of PR 275): the
function it denotes has captured the supply and may run any number of times with it, so it is read
crossed, never as a named value. -/
def endsMidArrow (v : Expr) : MetaM Bool := do
  let args := v.getAppArgs
  -- the application has fed some arrow its supply …
  let mut fed := false
  for h : i in [:args.size] do
    if ← isSupplyArg v.getAppFn args i args[i] then fed := true
  unless fed do return false
  -- … and stops before that arrow's group is complete: what remains still owes a value argument
  -- (a parameter's arrow, a lifted function's group such as `retShared.L lvl s` or
  -- `twiceF.L lvl s f`, a lambda group), so the supply is captured. A completed group leaves a
  -- new arrow (a supply) or no function: `aliasH0.L lvl s` (review of PR 275, rounds 6 to 8)
  match ← whnf (← inferType v) with
  | .forallE _ d _ _ => return !(← instantiateMVars d).consumeMData.isConstOf ``KicsLean.Supply
  | _ => return false

/-- **The parameter a lifted function returns, from its definition alone** (step P22.1, R3): its position
among the lift's binders, and how many of its arrows are consumed. `none` for any other body: a match,
a lambda, a call that returns something else; the function is then named by the call that returned
it. -/
partial def returnedParam (c : Name) (lf : Cleap.Meta.LiftedFun) (depth : Nat := retDepth) :
    MetaM (Option (Nat × Nat)) := do
  let some v := (← getEnv).find? c |>.bind (·.value?) | return none
  lambdaTelescope v fun xs body => do
    let some k ← (if lf.supply then xs.findIdxM? fun x => return (← inferType x).isConstOf ``KicsLean.Supply
        else xs.findIdxM? fun x => return (← inferType x).isConstOf ``Nat) | return none
    let ntp ← (xs.extract 0 k).foldlM (init := 0) fun acc x => do
      return if (← whnf (← inferType x)).isSort then acc + 1 else acc
    -- a returned lambda is folded into the binders
    unless xs.size == k + 1 + (lf.groupArity - ntp) do return none
    let rec value (e : Expr) : MetaM (Option (Nat × Nat)) := do
      match e with
      | .mdata _ e => value e
      | .letE n t w b _ => withLetDecl n t w fun x => value (b.instantiate1 x)
      | _ =>
        let fn := e.getAppFn.consumeMData
        let args := e.getAppArgs
        if ← endsMidArrow e then return none
        let mut arrows := 0
        for h : i in [:args.size] do
          if ← isSupplyArg fn args i args[i] then arrows := arrows + 1
        match fn with
        | .fvar x =>
          if let some w ← x.getValue? then
            let some (p, j) ← value w | return none
            return some (p, j + arrows)
          let some p := xs.idxOf? fn | return none
          return if p ≤ k then none else some (p, arrows)
        | .const c' _ =>
          let some lf' ← liftedFunOf c' | return none
          let own := if lf'.supply then 1 else 0
          if depth == 0 || arrows < own then return none
          let some (p', j') ← returnedParam c' lf' (depth - 1) | return none
          let some a := args[p']? | return none
          let some (p, j) ← value a | return none
          return some (p, j + j' + (arrows - own))
        | _ => return none
    let some (p, j) ← value body | return none
    return if (← whnf (← inferType xs[p]!)).isForall then some (p, j) else none

mutual
/-- **What the call `c args` at the place being read returns past its group** (step P22.1, R1, R3): one
of its arguments, when `c` returns that parameter and the argument is a value the reader names here (a
local, an application of one, or a call); else the function of this call. -/
partial def returnedBase (cx : ReadCtx) (c : Name) (lf : Cleap.Meta.LiftedFun) (args : Array Expr) :
    StateRefT ReadState MetaM Cleap.Meta.FnBaseRec := do
  if let some (p, k) ← returnedParam c lf then
    if let some a := args[p]? then
      let a := a.consumeMData
      if (a.isApp || a.isFVar) && !(← endsMidArrow a) then
        if let some r ← exprRef (cx.at p) a then return .fwd c (r.arrow + k) r.base
  return .ret c cx.call

/-- The value an application denotes, without reading it (step V19.2): a `let`-bound local's
value or a parameter, after as many arrows as the spine hands supplies; a lifted function past
its group, its returned function. -/
partial def exprRef (cx : ReadCtx) (v : Expr) : StateRefT ReadState MetaM (Option Cleap.Meta.FnRefRec) := do
  let fn := v.getAppFn.consumeMData
  let args := v.getAppArgs
  let mut arrows := 0
  for h : i in [:args.size] do
    if ← isSupplyArg fn args i args[i] then arrows := arrows + 1
  match fn with
  | .fvar h =>
    if let some r := cx.refs[h]? then return some (r.after arrows)
    match cx.params.find? (·.1 == h) with
    | some (_, k) => return some { base := .param k, arrow := arrows }
    | none => return none
  | .const c _ =>
    let some lf ← liftedFunOf c | return none
    let own := if lf.supply then 1 else 0
    if arrows < own then return none
    return some { base := ← returnedBase cx c lf args, arrow := arrows - own }
  | _ => return none
end

/-- **The receiver of the `j`-th supply of an application of `head` (V18.1; step V19.2)**, the
use at scope `sc` and path `p`. A call of the level itself (or of its continuation) at the unit's
own scope is a delegation to the level; at the whole supply (`p = []`) no record holds it, so the
validator refuses it: it overlaps every recorded region. The lifter's own re-entries at the whole
supply sit only in administrative match alternatives, which the reader checks and skips as a
whole (`adminAlt`), never by the callee's name. Step V19.2: a lifted function's supplies past its
lambda group go to the function it returns (`ret`, J4); a parameter's past its first arrow to that
arrow (`param k j`); a `let`-bound local's to the value it stands for (`refs`, J2/J3). A local the
body does not name is an unknown receiver: no record (J5, the conservative route). -/
def spineReceiver (cx : ReadCtx) (sc : ReadScope) (p : List Nat) (head : Expr) (args : Array Expr)
    (j : Nat) :
    StateRefT ReadState MetaM UseKind := do
  let value (r : Cleap.Meta.FnRefRec) : StateRefT ReadState MetaM UseKind := do
    checkRef r.base
    noteCall sc p r
    return .delegate (valueCallee r)
  match head with
  | .const n _ =>
    if n == cx.decl && sc.scope.isNone then
      return .delegate .self
    if let some lf ← liftedFunOf n then
      let own := if lf.supply then 1 else 0
      if j ≥ own then
        return ← value { base := ← returnedBase cx n lf args, arrow := j - own }
    return .delegate (.fn n.toString)
  | .fvar h =>
    if cx.conts.contains h && sc.scope.isNone then
      return .delegate .self
    if let some r := cx.refs[h]? then return ← value (r.after j)
    match cx.params.find? (·.1 == h) with
    | some (_, k) =>
      if j == 0 then return .delegate (.param k)
      value { base := .param k, arrow := j }
    | none =>
      noteNoRecord (.unknownReceiver (some (← h.getDecl).userName))
      return .delegate (.fn "")
  | _ => refuseRead m!"the supply {p} is handed to `{head}`: its receiver is unknown"

/-- Closes the lambda `e` over its free variables (`StandaloneLam`). -/
def closeLam (e : Expr) : MetaM StandaloneLam := do
  let e ← instantiateMVars e
  let ty ← inferType e
  -- the variables of `e` and of its type, closed under the variables their types mention
  let mut set : FVarIdSet := (collectFVars (collectFVars {} e) ty).fvarSet
  let mut todo := set.toList
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail!
    let d ← x.getDecl
    for y in (collectFVars {} (← instantiateMVars d.type)).fvarIds do
      unless set.contains y do
        set := set.insert y
        todo := y :: todo
  let lctx ← getLCtx
  let xs := (set.toList.filterMap fun x => lctx.find? x).toArray.qsort (·.index < ·.index)
  let vars := xs.map (·.toExpr)
  let mut val := e.abstract vars
  let mut typ := ty.abstract vars
  for i in [:xs.size] do
    let j := xs.size - 1 - i
    let d := xs[j]!
    let dty := (← instantiateMVars d.type).abstractRange j vars
    let bi := if d.isLet then BinderInfo.default else d.binderInfo
    val := .lam d.userName dty val bi
    typ := .forallE d.userName dty typ bi
  return { value := val, type := typ, vars }

/-- Whether `head` is a unit the record names as a one-per-path consumer (`f.M<k>.L`, `f.A<k>.G`). -/
def recordedConsumer (cx : ReadCtx) (head : Expr) : Bool :=
  match head with
  | .const n _ =>
    -- the generated unit's own declarations only, not anything under its namespace
    cx.consumers.contains n.getPrefix && (n.getString! == "L" || n.getString! == "G")
  | _ => false

/-- Whether `e` is the declaration's own application with its arguments unchanged except at
position `q` (the scrutinee), where it has `sub`: the same invocation, forwarded to `sub`. -/
def forwardedCall (cx : ReadCtx) (q : Nat) (sub : Expr) (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  unless e.consumeMData.isAppOf cx.decl do return false
  let args := e.consumeMData.getAppArgs
  unless args.size == cx.lhs.size do return false
  for h : i in [:args.size] do
    let want := if i == q then sub else cx.lhs[i]!
    unless args[i] == want do return false
  return true

/-- Whether `e` mentions the unit's supply. -/
def mentionsSupply (cx : ReadCtx) (e : Expr) : Bool := e.containsFVar cx.base

/-- Whether an argument of an administrative wrapper beside the forwarded term is inert: one of
the alternative's pattern variables (the scrutinee's own fields), one of the declaration's own
arguments, or a type or a type-class instance; in every case free of the unit's supply and of any
supply operation. Anything else could hide a use the skipped alternative would not show (review
of PR 254). -/
def inertArg (cx : ReadCtx) (vs : Array Expr) (a : Expr) : MetaM Bool := do
  let a := a.consumeMData
  -- A function value the reader resolved to a reference (step V19.2) carries sites: never inert
  -- (Fable's ruling on V19: new receivers grant no whole-supply permission).
  if let some fv := a.fvarId? then
    if cx.refs.contains fv then return false
  if vs.contains a || cx.lhs.contains a then return true
  if mentionsSupply cx a then return false
  if (a.find? fun e => e.isConstOf ``Cleap.Supply.idAt || e.isConstOf ``Cleap.Supply.site ||
      e.isConstOf ``KicsLean.Supply.id).isSome then return false
  let t ← whnf (← inferType a)
  if t.isSort then return true
  return (← isClass? t).isSome

/-- **An administrative alternative** (review of PR 254, Astra's review §5): the alternative of a
match on the scrutinee `cx.lhs[q]`, with its pattern variables `vs` and body `b`, is exactly one of
the lifter's three re-entries of the same invocation at the whole supply, and contains nothing
else:
* `NonDet.choice i ars (fun j => D … (v j) …)`, `v` one of `vs`;
* `NonDet.guard g c (D … v …)`, `v` one of `vs`;
* `T.narrow i (k s y…)` with `T.narrow` the lifted type's registered narrowing, `k` a
  continuation, `s` the unit's supply and `y…` the declaration's arguments after its supply other
  than the scrutinee, in order.
In each, `D … _ …` is the declaration applied to its own arguments with only the scrutinee
replaced (`forwardedCall`), and no other argument mentions the supply. The permission is local to
this alternative's whole body: a guard, choice or narrowing anywhere else, or with any other
argument, a nested binding or a sibling call, is read as any term is. -/
def adminAlt (cx : ReadCtx) (q : Nat) (vs : Array Expr) (b : Expr) : MetaM Bool := do
  let b := (← instantiateMVars b).consumeMData
  let .const n _ := b.getAppFn | return false
  let args := b.getAppArgs
  let some last := args.back? | return false
  let others := args.pop
  unless ← others.allM (inertArg cx vs) do return false
  if n == ``KicsLean.NonDet.choice then
    let .lam jn jt jb jbi := last.consumeMData | return false
    withLocalDecl jn jbi jt fun j => do
      let body := jb.instantiate1 j
      vs.anyM fun v => forwardedCall cx q (mkApp v j) body
  else if n == ``KicsLean.NonDet.guard then
    vs.anyM fun v => forwardedCall cx q v last
  else
    let some info := Cleap.Meta.findIn Cleap.Meta.liftedTypeExt (← getEnv) n.getPrefix.getPrefix |
      return false
    unless info.narrow == n do return false
    let k := last.consumeMData
    let .fvar kh := k.getAppFn | return false
    unless cx.conts.contains kh do return false
    let some si := cx.lhs.findIdx? (·.isFVarOf cx.base) | return false
    let mut want := #[mkFVar cx.base]
    for i in [si + 1:cx.lhs.size] do
      if i != q then want := want.push cx.lhs[i]!
    return k.getAppArgs == want

/-- The alternatives of a match on the scrutinee that `adminAlt` accepts, by index; the match is
an application of matcher `n` to `args`. Empty unless the match has one discriminant and it is one
of the declaration's own arguments. -/
def adminAlts (cx : ReadCtx) (n : Name) (args : Array Expr) : MetaM (Array Nat) := do
  let some mi ← getMatcherInfo? n | return #[]
  unless mi.numDiscrs == 1 do return #[]
  let some d := args[mi.numParams + 1]? | return #[]
  let some q := cx.lhs.findIdx? (· == d) | return #[]
  let mut out := #[]
  for i in [:mi.numAlts] do
    let some alt := args[mi.getFirstAltPos + i]? | continue
    let np := mi.altNumParams[i]!
    let ok ← lambdaBoundedTelescope alt np fun vs b =>
      if vs.size == np then adminAlt cx q vs b else return false
    if ok then out := out.push i
  return out

/-- The reason a value of type `t` bound by `let n` may run more than once, when it is a function
value (V18: the scopes it captures are crossed). -/
def fnWhy (n : Name) (t : Expr) : MetaM (Option String) := do
  if (← whnf t).isForall then
    return some s!"is inside a function value bound by `let {n}`, which may be applied more than once"
  return none

mutual
/-- One pass of the reader over the body before inlining. `cx.place` is the place of `e` (P22.1). -/
partial def readGo (cx : ReadCtx) (scopes : List ReadScope) (e : Expr) :
    StateRefT ReadState MetaM Unit := do
  match e with
  | .app .. =>
    let head := e.getAppFn
    let args := e.getAppArgs
    -- a beta-redex is the binding it is
    if let .lam n t b _ := head then
      let rest := args.extract 1 args.size
      return ← readGo cx scopes (mkAppN (.letE n t args[0]! b false) rest)
    if e.isAppOfArity ``Cleap.Supply.idAt 2 then
      let some (sc, p) ← basePath scopes args[1]! |
        refuseRead m!"an allocation at a supply not built from a scope's by literal sites:{indentExpr e}"
      let j := args[0]!
      if j.hasFVar || j.hasLooseBVars then
        refuseRead m!"an allocation whose digit is not a literal (a digit alias):{indentExpr e}"
      let some d := (← whnf j).rawNatLit? | refuseRead m!"an allocation whose digit is not a literal:{indentExpr e}"
      modify fun st => { st with occs := st.occs.push { scope := sc.scope, path := d :: p, kind := .alloc, fault := sc.crossed } }
      return
    if e.isAppOfArity ``Cleap.Supply.site 2 then
      refuseRead m!"a sub-supply that is not handed to a receiver:{indentExpr e}"
    -- a choice between function values applied to arguments (step V19.2, J3): the choice is read
    -- as the value it is, and the rest of the spine goes to it
    if head.isConstOf ``Cleap.choice2 && args.size > 5 then
      let r? ← readValue cx scopes (some "is inside a choice between function values") (mkAppN head (args.extract 0 5))
      discard <| readSpine cx scopes r? head args 5
      return
    unless head.isConst || head.isFVar do readGo cx scopes head
    -- a match on the scrutinee: its administrative alternatives are checked whole and skipped
    let skip ← match head with
      | .const n _ => do
        if cx.entry == some e && (← isMatcher n) then
          let some mi ← getMatcherInfo? n | pure #[]
          pure ((← adminAlts cx n args).map (mi.getFirstAltPos + ·))
        else pure #[]
      | _ => pure #[]
    let mut j := 0
    for h : i in [:args.size] do
      let a := args[i]
      if skip.contains i then continue
      if let some (sc, p) ← basePath scopes a then
        let kind ← spineReceiver cx sc p head args j
        j := j + 1
        modify fun st => { st with occs := st.occs.push { scope := sc.scope, path := p, kind, fault := sc.crossed } }
        continue
      -- every supply handed on is built from a scope's by literal sites: a closed supply, or one
      -- of a lambda group's outer binders, has no region in the record
      if ← isSupplyArg head args i a then
        refuseRead m!"a supply not built from a scope's by literal sites is handed to \
          `{head}`:{indentExpr a}"
      let fnVal := (← whnf (← inferType a)).isForall
      let modelled := a.consumeMData.isLambda && (← modelledConsumer head)
      if fnVal && !(modelled || (a.consumeMData.isLambda && recordedConsumer cx head)) then
        readFnArg (cx.at i) scopes s!"is inside a function value handed to `{head}`, whose calls of it are not modelled" a
      else readGo (cx.at i) scopes a
  | .lam _ t _ _ =>
    if t.isConstOf ``KicsLean.Supply then
      -- a lifted lambda: one group of supply and argument binders, one record (`liftLambda` and
      -- `partialApp` take one `freshLam` per group and draw its sites from the last supply)
      let k := (← get).lams.size
      let lam ← closeLam e
      modify fun st => { st with lams := st.lams.push lam }
      -- the value may be applied any number of times wherever it goes (returned, bound, passed):
      -- every enclosing scope it captures is crossed; its own supply scope is fresh (review of
      -- PR 254)
      readGroup cx (crossAll scopes "is inside a lifted lambda, which may be applied more than once") k e
    else
      let .lam n t b bi := e | unreachable!
      withLocalDecl n bi t fun x => readGo (cx.at 0) scopes (b.instantiate1 x)
  | .letE n t v b _ =>
    if t.isConstOf ``KicsLean.Supply then
      refuseRead m!"a supply bound by `let` survives alias substitution"
    let r? ← readValue (cx.at 0) scopes (← fnWhy n t) v
    withLetDecl n t v fun x => readGo ((cx.at 1).withRef x r?) scopes (b.instantiate1 x)
  | .mdata _ x => readGo cx scopes x
  | .proj _ _ x => readGo (cx.at 0) scopes x
  | _ => return

/-- A lifted lambda's group `fun (s₁ : Supply) x₁ => … fun (sₙ : Supply) xₙ => body`, numbered `k`:
its body is read in a new scope whose supply is the last, `sₙ`. The outer supplies are not scopes,
so any use of one is refused (`basePath` finds no scope for it). -/
partial def readGroup (cx : ReadCtx) (scopes : List ReadScope) (k : Nat) (e : Expr) :
    StateRefT ReadState MetaM Unit := do
  match e with
  | .lam n t b bi =>
    withLocalDecl n bi t fun s => do
      let b := b.instantiate1 s
      let cx := cx.at 0
      let inScope := { base := s.fvarId!, scope := some k, crossed := none } :: scopes
      match b with
      | .lam m u c ci =>
        if u.isConstOf ``KicsLean.Supply then refuseRead m!"a lifted lambda with two supplies in a row"
        withLocalDecl m ci u fun x => do
          let c := c.instantiate1 x
          let cx := cx.at 0
          match c with
          | .lam _ v _ _ =>
            if v.isConstOf ``KicsLean.Supply then readGroup cx scopes k c
            else readGo cx inScope c
          | _ => readGo cx inScope c
      | _ => readGo cx inScope b
  | _ => readGo cx scopes e

/-- A function value handed to a callee whose calls of it are not modelled: its leading `let`/`have`
bindings are evaluated once, where the value is built (the lifter binds an under-applied call's
arguments so, shared captured data, REPORT-V17 F3), and read in the enclosing scopes as they are;
the rest is read with every scope crossing the function value. -/
partial def readFnArg (cx : ReadCtx) (scopes : List ReadScope) (why : String) (e : Expr) :
    StateRefT ReadState MetaM Unit := do
  match e with
  | .mdata _ x => readFnArg cx scopes why x
  | .letE n t v b _ =>
    if t.isConstOf ``KicsLean.Supply then
      refuseRead m!"a supply bound by `let` survives alias substitution"
    let r? ← readValue (cx.at 0) scopes (← fnWhy n t) v
    withLetDecl n t v fun x => readFnArg ((cx.at 1).withRef x r?) scopes why (b.instantiate1 x)
  | e => readGo cx (crossAll scopes why) e

/-- **The function value a bound term denotes, read from the body alone (step V19.2, Fable's
ruling P3)**, reading the term as V18 did, with the parts that run once where the value is bound
read in the enclosing scopes. `why` is `some` reason when the bound term is a function value (it
may be applied more than once): `let`s around a value (an under-applied call binds its arguments
so) are evaluated once and read as they are; a lifted lambda is the lambda the reader numbers
(J2), and crosses the scopes it captures itself; `Cleap.choice2 (idAt n s) a b` is the choice at
digit `n` (its identifier drawn once) between its alternatives' values, each a thunk
`fun _ : Unit => v` (J3); an application whose value `exprRef` names (a call past a lifted
function's group, a parameter or a named local applied to more arguments) is evaluated once, and
shared, D27. Anything else is read with every scope crossed, as V18 read every bound function
value, and names no value. -/
partial def readValue (cx : ReadCtx) (scopes : List ReadScope) (why : Option String) (v : Expr) :
    StateRefT ReadState MetaM (Option Cleap.Meta.FnRefRec) := do
  let crossed := match why with
    | some w => crossAll scopes w
    | none => scopes
  match v with
  | .mdata _ x => readValue cx scopes why x
  | .letE n t w b _ =>
    if t.isConstOf ``KicsLean.Supply then
      refuseRead m!"a supply bound by `let` survives alias substitution"
    let r? ← readValue (cx.at 0) scopes (← fnWhy n t) w
    withLetDecl n t w fun x => readValue ((cx.at 1).withRef x r?) scopes why (b.instantiate1 x)
  | .lam _ t _ _ =>
    if t.isConstOf ``KicsLean.Supply then
      let k := (← get).lams.size
      readGo cx scopes v
      return some { base := .lam k, arrow := 0 }
    readGo cx crossed v
    return none
  | _ =>
    -- a choice between function values applied to some of its arguments (review of PR 275): the
    -- choice's value past the arrows the spine feeds
    if why.isSome && v.isAppOf ``Cleap.choice2 && v.getAppNumArgs > 5 && !(← endsMidArrow v) then
      let args := v.getAppArgs
      let r? ← readValue cx scopes why (mkAppN v.getAppFn (args.extract 0 5))
      let n ← readSpine cx scopes r? v.getAppFn args 5
      return r?.map (·.after n)
    if why.isSome && v.isAppOfArity ``Cleap.choice2 5 then
      let args := v.getAppArgs
      readGo (cx.at 2) scopes args[2]!
      let ra ← readAlt (cx.at 3) args[3]!
      let rb ← readAlt (cx.at 4) args[4]!
      let id := args[2]!.consumeMData
      unless id.isAppOfArity ``Cleap.Supply.idAt 2 do return none
      let some d := (← whnf id.appFn!.appArg!).rawNatLit? | return none
      return match ra, rb with
        | some { base := a, arrow := 0 }, some { base := b, arrow := 0 } =>
          some { base := .choice d a b, arrow := 0 }
        | _, _ => none
    -- a bare local (a parameter or a `let`-bound value, as a choice's alternative) names its value
    -- as an application does (review of PR 275)
    if (v.isApp && !(← endsMidArrow v)) || v.isFVar then
      if let some r ← exprRef cx v then
        readGo cx scopes v
        return some r
    readGo cx crossed v
    return none
where
  /-- A choice's alternative: a thunk `fun _ : Unit => v`, run at most once per path (the choice is
  a modelled consumer), whose value is `v`'s. -/
  readAlt (cx : ReadCtx) (a : Expr) : StateRefT ReadState MetaM (Option Cleap.Meta.FnRefRec) := do
    match a.consumeMData with
    | .lam n t b bi =>
      if t.isConstOf ``Unit || (← whnf t).isConstOf ``PUnit then
        withLocalDecl n bi t fun x => do
          let body := b.instantiate1 x
          readValue (cx.at 0) scopes (← fnWhy `alternative (← inferType body)) body
      else readGo cx scopes a; return none
    | _ => readGo cx scopes a; return none

/-- The rest of an application spine whose head is the value `r?` (step V19.2): `head args` with
the value's own arguments before `start`. Its `j`-th supply goes to arrow `j` of the value; without
a value, its receiver is unknown (J5). As in the ordinary walk, a supply not built from a scope's
by literal sites is refused when its owner is established (closed, or built from a scope's
supply) and gives no record otherwise (W2, step V20.0), and a function value handed on is read
crossed (the value's calls of it are not modelled). An argument that is no supply (`isSupplyArg`,
the ordinary walk's test) is read as the ordinary walk reads it. -/
partial def readSpine (cx : ReadCtx) (scopes : List ReadScope) (r? : Option Cleap.Meta.FnRefRec)
    (head : Expr) (args : Array Expr) (start : Nat) : StateRefT ReadState MetaM Nat := do
  let mut j := 0
  for h : i in [start:args.size] do
    let a := args[i]
    if let some (sc, p) ← basePath scopes a then
      let kind ← match r? with
        | some r => do
          checkRef r.base
          noteCall sc p (r.after j)
          pure (.delegate (valueCallee (r.after j)))
        | none => do noteNoRecord (.unknownReceiver none); pure (.delegate (.fn ""))
      j := j + 1
      modify fun st => { st with occs := st.occs.push { scope := sc.scope, path := p, kind, fault := sc.crossed } }
      continue
    if ← isSupplyArg head args i a then
      -- W2 (step V20.0): a supply whose owner is established (closed, or built from a scope's
      -- supply) and that is not a scope's by literal sites is a known violation, refused with the
      -- supply; one whose owner the reader cannot establish gives no record, with its reason
      let locals := (Lean.collectFVars {} a).fvarIds
      if locals.isEmpty || locals.any (fun x => scopes.any (·.base == x)) then
        refuseRead m!"a supply not built from a scope's by literal sites is handed to a choice \
          between function values:{indentExpr a}"
      let x ← locals[0]!.getUserName
      noteNoRecord (.unknownSupplyOwner (some x))
      j := j + 1
      continue
    if (← whnf (← inferType a)).isForall then
      readFnArg (cx.at i) scopes "is inside a function value handed to a choice between function values, \
        whose calls of it are not modelled" a
    else readGo (cx.at i) scopes a
  return j
end

/-- **The reader (V18.1)**: the occurrences of the body of declaration `D` (a level `u.G`, or a
non-recursive unit's `u.L`) before inlining, read from `D.eq_def`, with `consumers` the units the
record names as one-per-path consumers. The reader numbers lifted lambdas (a lambda whose first
binder is a supply) in reading order. `wrap` rewrites the right side before it is read; it is the
identity except in tests (V18Tests moves the entry match under `id`). -/
def readBodyState (D : Name) (consumers : Array Name := #[]) (wrap : Expr → MetaM Expr := pure) :
    MetaM ReadState :=
  -- the unfolding equation may be realised here; nothing read keeps it, so it is not kept: a
  -- command that reads a body adds no declaration (registration, step E5.1)
  withoutModifyingEnv do
  let some eqDef ← getUnfoldEqnFor? D (nonRec := true) | refuseRead m!"`{D}` has no unfolding equation"
  forallTelescopeReducing (← inferType (mkConst eqDef)) fun xs b => do
    let some (_, l, r) := b.eq? | refuseRead m!"`{eqDef}` is not an equation"
    let some bi ← xs.findIdxM? fun x => return (← inferType x).isConstOf ``KicsLean.Supply |
      refuseRead m!"`{D}` takes no supply"
    let base := xs[bi]!.fvarId!
    -- a unit takes one supply: a later supply binder starts a lifted lambda the body returns,
    -- which the equation has folded into its binders. It is restored as the lambda it is, so its
    -- own scope is fresh and the scopes it captures are crossed (review of PR 254).
    let later ← (xs.extract (bi + 1) xs.size).findIdxM? fun x =>
      return (← inferType x).isConstOf ``KicsLean.Supply
    let (xs, l, r) ← match later with
      | none => pure (xs, l, r)
      | some j => do
        let cut := bi + 1 + j
        let lArgs := l.getAppArgs
        unless lArgs.size == xs.size do refuseRead m!"`{eqDef}`'s left side is not `{D}` applied to its binders"
        pure (xs.extract 0 cut, mkAppN l.getAppFn (lArgs.extract 0 cut),
          ← mkLambdaFVars (xs.extract cut xs.size) r)
    -- a level `G k… lvl s …` takes its group's continuations before its fuel
    let conts := if D.getString! == "G" && bi ≥ 1 then
      ((xs.extract 0 (bi - 1)).map (·.fvarId!)) else #[]
    let mut params : Array (FVarId × String) := #[]
    for x in xs do
      if conts.contains x.fvarId! || x.fvarId! == base then continue
      if (← whnf (← inferType x)).isForall then
        params := params.push (x.fvarId!, (← x.fvarId!.getDecl).userName.toString)
    let body ← wrap (zetaSupplies r)
    let entry := some body.consumeMData
    let lhs := l.getAppArgs
    let cx : ReadCtx := { decl := D, conts, params, consumers, lhs, base, entry }
    let ((), st) ← (readGo cx
      [{ base, scope := none, crossed := none }] body).run {}
    -- outside the telescope only the closed terms remain
    return { st with lams := st.lams.map fun l => { l with vars := #[] } }

/-- `readBodyState` without the calls: the occurrences, the lambdas and the reason for no record. -/
def readBodyFull (D : Name) (consumers : Array Name := #[]) (wrap : Expr → MetaM Expr := pure) :
    MetaM (List Occ × Array StandaloneLam × Option NoRecordCause) := do
  let st ← readBodyState D consumers wrap
  return (st.occs.toList, st.lams, st.noRecord)

/-- `readBodyFull` without the reason for no record (the standalone lambdas, `#logic_summary`). -/
def readBody (D : Name) (consumers : Array Name := #[]) (wrap : Expr → MetaM Expr := pure) :
    MetaM (List Occ × Array StandaloneLam) := do
  let (os, ls, _) ← readBodyFull D consumers wrap
  return (os, ls)

/-- The occurrences of `D`'s body (`readBody`). -/
def readOccs (D : Name) (consumers : Array Name := #[]) (wrap : Expr → MetaM Expr := pure) :
    MetaM (List Occ) :=
  return (← readBody D consumers wrap).1

/-- The record of unit `u` from a run's records (step V16.3), per scope (R1). -/
def recordOfRun (u : Name) (rec : Cleap.Meta.LiftSummary) : Except NoRecordCause Record := do
  let (unit, _) ← summaryOfRecs u none rec
  let mut lams := #[]
  for (i, lu) in rec.lams do
    if lu != u then continue
    let (s, _) ← summaryOfRecs u (some i) rec
    lams := lams.push (i, s)
  return { unit, lams := lams.toList }

/-- A function value's base with its lambdas renumbered by `f`, through choices. -/
def renumberBase (f : Nat → Nat) : FnBase → FnBase
  | .lam i => .lam (f i)
  | .choice site a b => .choice site (renumberBase f a) (renumberBase f b)
  | b => b

/-- The record's number for the reader's `k`-th lambda (`renumberLams`). -/
def lamNumber (rec : Record) (k : Nat) : Nat :=
  let idx := (rec.lams.map (·.1)).mergeSort (· ≤ ·)
  idx.getD k ((idx.foldl max 0) + 1 + k)

/-- Renumbers the reader's lambdas (reading order) by the record's lambda indices of the unit, in
increasing order; a lambda the record lacks gets a number the record does not use, so the
validator refuses it. -/
def renumberLams (rec : Record) (os : List Occ) : List Occ :=
  let f := lamNumber rec
  os.map fun o =>
    -- a lambda reference (step V19.2) is numbered as the lambda's scope is (review of PR 275)
    let o := match o.kind with
      | .delegate (.value r) => { o with kind := .delegate (.value { r with base := renumberBase f r.base }) }
      | _ => o
    match o.scope with
    | none => o
    | some k => { o with scope := some (f k) }

/-- The sites a run's records hand to functions that calls returned, for unit `u` (step P22.1). -/
def callsOfRun (u : Name) (rec : Cleap.Meta.LiftSummary) : Array CallUse :=
  rec.sites.filterMap fun r => match r.kind with
    | .applyFn f =>
      if r.unit == u && f.base.returned then
        some { scope := r.lam, path := r.digit.toList, fn := f.origin }
      else none
    | _ => none

/-- A function value with its lambdas renumbered (step P22.1), as `renumberBase`. -/
def renumberRec (f : Nat → Nat) : Cleap.Meta.FnBaseRec → Cleap.Meta.FnBaseRec
  | .lam i => .lam (f i)
  | .choice n a b => .choice n (renumberRec f a) (renumberRec f b)
  | .fwd l k a => .fwd l k (renumberRec f a)
  | b => b

/-- Whether the record's function value is the body's (step P22.1, R2). A call the record has no place
for (`CallOcc.unplaced`) is compared by its callee. -/
def sameFn : Cleap.Meta.FnBaseRec → Cleap.Meta.FnBaseRec → Bool
  | .ret l .unplaced, .ret l' _ => l == l'
  | .choice n a b, .choice n' a' b' => n == n' && sameFn a a' && sameFn b b'
  | .fwd l k a, .fwd l' k' a' => l == l' && k == k' && sameFn a a'
  | a, b => a == b

/-- A function value as a refusal names it (step P22.1). -/
def fnText : Cleap.Meta.FnBaseRec → String
  | .lam i => s!"lambda {i}"
  | .ret l (.at _ pl) => s!"the function the call of `{l}` at {pl} returns"
  | .ret l (.mark k) => s!"the function the call of `{l}` marked {k} returns"
  | .ret l .unplaced => s!"the function a call of `{l}` returns"
  | .fwd l _ a => s!"{fnText a}, through `{l}`"
  | .param k => s!"parameter `{k}`"
  | .contract x => s!"`{x}`"
  | .choice n a b => s!"the choice {n} of {fnText a} or {fnText b}"

/-- **Whether the record and the body hand each site to the same function** (step P22.1, R2): the first
site where they don't, with the function each names. Two calls of one callee return two functions; one
call's result, wherever it is used, is one; an argument that comes back is the argument. -/
def callFault (rec body : Array CallUse) : Option String := Id.run do
  let mut left := body.toList
  let same (a b : CallUse) : Bool :=
    a.scope == b.scope && a.path == b.path && a.fn.arrow == b.fn.arrow && sameFn a.fn.base b.fn.base
  for u in rec do
    if left.any (same u) then left := left.eraseP (same u)
    else
      let theirs := match body.find? fun v => v.scope == u.scope && v.path == u.path with
        | some v => s!"{fnText v.fn.base} (arrow {v.fn.arrow})"
        | none => "no function that a call returned"
      return some s!"the site {u.path} goes to {fnText u.fn.base} (arrow {u.fn.arrow}) in the record, \
        and to {theirs} in the body"
  match left with
  | [] => return none
  | v :: _ => return some s!"the site {v.path} goes to {fnText v.fn.base} (arrow {v.fn.arrow}) in the \
      body, and the record has no such use"

/-- **The validator on a body against a record (V18.1)**: reads `D` and validates its occurrences
against `r`, and, given `calls?`, the calls that returned the functions it applies (step P22.1). A body
the reader cannot read is refused, with the reader's reason. -/
def validateBody (D : Name) (r : Record) (consumers : Array Name := #[])
    (calls? : Option (Array CallUse) := none) : MetaM Verdict := do
  try
    let st ← readBodyState D consumers
    let os := st.occs.toList
    if let some c := st.noRecord then return .noRecord c
    let os := renumberLams r os
    match choiceAssignments (r.unit ++ r.lams.flatMap (·.2) ++ os.map occUse) with
    | none => return .noRecord (.tooManyAlternatives (choiceCount (r.unit ++ r.lams.flatMap (·.2) ++ os.map occUse)))
    | some asg =>
      -- J3: a use of a choice is a use of exactly one alternative; the body is validated once per
      -- assignment of alternatives, and accepted only if every assignment passes
      for σ in asg do
        if let some why := validate (r.assign σ) (os.map (·.assign σ)) then
          return .refuse why
      if let some calls := calls? then
        let f := lamNumber r
        let body := st.calls.map fun u =>
          { u with scope := u.scope.map f, fn := { u.fn with base := renumberRec f u.fn.base } }
        if let some why := callFault calls body then return .refuse why
      return .accept
  catch e => return .refuse (← e.toMessageData.toString)

/-- **The validator's verdict on the body declaration `D` (V18.1, V18.3)**: its record by key,
then the body against it. -/
def validateDecl (D : Name) : MetaM Verdict := do
  match ← findRecord D with
  | .error v => return v
  | .ok (k, rec) =>
    match recordOfRun k.unit rec with
    | .error c => return .noRecord c
    | .ok r => validateBody D r rec.consumers (callsOfRun k.unit rec)

/-- `productionVerdict` with a checker given: for its tests. -/
def productionVerdictBy (checker? : MetaM (Option G3Checker)) (G : Name) : MetaM Verdict := do
  try
    match ← sharedRecSupplyAt checker? (← supplyPlace G) G with
    | some s => return .refuse s!"two independent recursive calls at one supply `{s.site}`{s.withheld}"
    | none => return .accept
  catch e => return .refuse (← e.toMessageData.toString)

/-- **The production checks' verdict** (`recCallFault` and `sharedRecSupply`) on level `G`, under a policy. -/
def productionVerdict (policy : G3Policy) (G : Name) : MetaM Verdict :=
  productionVerdictBy policy.checker G

/-- **A verdict as one pin line (step V19.1, J1)**: the three outcomes apart; a failure's reason is
not pinned (it is printed by the tests that need it), a missing record's typed cause is. -/
def Verdict.pinText : Verdict → String
  | .accept => "validated"
  | .refuse _ => "failed"
  | .noRecord c => s!"no record: {c.text}"

/-- **Every keyed body's outcome (step V19.1)**: for each record key in the environment, the module
that wrote it, the body declaration and the validator's verdict. A declaration with keys from two
modules is listed under each. -/
def recordOutcomes : MetaM (Array (Name × Name × Verdict)) := do
  let st := Cleap.Meta.recordKeyExt.getState (← getEnv)
  let mut out := #[]
  for (D, ks) in st.toList do
    let v ← validateDecl D
    for k in ks do out := out.push (k.module, D, v)
  return out

/-- **V18.2, the parallel run (R2)**: on level `G`, the validator beside the production checks. A
disagreement is reported with both verdicts, as information; production's verdict stands. With
no record (R4) nothing is said. -/
def parallelReport (G : Name) : MetaM Unit := do
  let v ← validateDecl G
  let p ← productionVerdict .withException G
  if v.disagrees p then
    logInfo m!"V18 parallel run on `{G}`: the validator {verdictText v}; the production checks \
      {verdictText p}. Production's verdict stands (step V18.2)."
where
  verdictText : Verdict → String
    | .accept => "accept"
    | .refuse why => s!"refuse ({why})"
    | .noRecord c => s!"have no record ({c.text})"

end RecordValidate

/-- **`f.toRef_recS`, step V10.1 (H1, L1)**: the equation between the generated lift of a
recursion **with a supply** and the model, `(f.L n s … x …).toRef = recLS z' st' n s x.toRef` for
every fuel, supply and argument, by `PairRecGen.IsRecLS.toRef` with every field of `IsRecLS` and
`IsRecGS` `rfl` and the step's `toRef` by `simp only`. One fixed parameter (the shape the
generator lifts `addC` to). Refuses, naming the limit: a base case that allocates (it reads the
supply, H8); a recursive call that changes the parameter or the supply layout; a step not built
from number constructors and binary choices over the recursive result.

**Shape restriction (step V12 Z5).** `IsRecLS` is generated for **one syntactic recursive call**,
at `site 0 s`: the layout `recLS` models (the step at `s` draws from `site 1 s`, the call gets
`site 0 s`). Occurrences of the call with one supply are one call (the equation lemma inlines
`addTwo`'s `let r := …`). A step with calls at two or more supplies (`addD`: `site 0 s` and
`site 1 s`, its choice at `site 2 s`) is refused with a message naming the restriction, until
that layout is modelled (`V10Tests` M6, T4). **Identity (step V13 G3):** removing duplicates by
supply is only sound for occurrences of one call; two occurrences in `G.eq_def` (before inlining)
at one supply are two independent calls given one supply, and are refused (`sharedRecSupply`,
`V10Tests` T2). The emitter does not call
this: `recToRef` still refuses an allocating recursion (the step after V10). -/
def recToRefS (L : Name) : MetaM Name := do
  let f := L.getPrefix
  let thm := f ++ `toRef_recS
  if (← getEnv).contains thm then return thm
  let G := f ++ `G
  let Gc := mkConst G
  let supTy := mkConst ``KicsLean.Supply
  unless ((← inferType (mkConst L)).find? (·.isConstOf ``KicsLean.Supply)).isSome do
    refuse m!"`{L}` takes no supply: use the table's `recToRef` (step V10.1 reads a recursion \
      that allocates)"
  unless (← inferType Gc).getForallArity == 5 do
    refuse m!"`{G}` is not one level of a recursion with a supply and one fixed parameter \
      (no fixed parameter, or two or more, are outside step V10.1)"
  -- The successor level of `f.L` fixes the argument order of `f.G` (supply, parameter, scrutinee).
  let some eqsL ← getEqnsFor? L | refuse m!"`{L}` has no equation lemmas"
  let some eqL := eqsL[1]? | refuse m!"`{L}` is not a fuel recursion"
  let (ip, ix) ← forallTelescopeReducing (← inferType (mkConst eqL)) fun _ b => do
    let some (_, _, r) := b.eq? | refuse m!"`{eqL}` is not an equation"
    lambdaTelescope r fun xs body => do
      unless body.isAppOf G && xs.size == 3 && body.getAppNumArgs == 5 do
        refuse m!"`{L}` is not a generated recursion with a supply and one fixed parameter"
      let gargs := body.getAppArgs
      unless gargs[2]! == xs[0]! do refuse m!"`{L}` does not pass its supply to `{G}`"
      let some ip := xs.idxOf? gargs[3]! |
        refuse m!"`{L}` changes its parameter in the recursive call (outside step V10.1)"
      let some ix := xs.idxOf? gargs[4]! | refuse m!"`{L}` does not recur on an argument"
      unless ip ≥ 1 && ix ≥ 1 do refuse m!"`{L}` passes its supply as an argument of `{G}`"
      -- positions among `f.L`'s two arguments after the supply
      return (ip - 1, ix - 1)
  let Lad ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `s supTy fun s =>
    withLocalDeclD `b liftedTy fun b => withLocalDeclD `x liftedTy fun x => do
      let args := if ip < ix then #[b, x] else #[x, b]
      mkLambdaFVars #[n, s, b, x] (mkAppN (mkConst L) (#[n, s] ++ args))
  let eqZ ← eqnAt G ``Cleap.Std.N.L.zero
  let eqS ← eqnAt G ``Cleap.Std.N.L.succ
  -- The zero branch: neither the continuation nor the supply (H8: a base case that allocates).
  let z ← forallTelescopeReducing (← inferType (mkConst eqZ)) fun xs b => do
    let some (_, _, r) := b.eq? | refuse m!"`{eqZ}` is not an equation"
    if r.containsFVar xs[0]!.fvarId! then refuse m!"`{G}`'s zero branch uses its continuation"
    if r.containsFVar xs[2]!.fvarId! then
      refuse m!"`{G}`'s zero branch reads the supply: a base case that allocates is outside \
        step V10's rule (H8; `recLS`'s zero branch takes no supply)"
    mkLambdaFVars #[xs[1]!, xs[3]!] r
  -- The step: the recursive call at `site 0 s`, abstracted.
  let st ← forallTelescopeReducing (← inferType (mkConst eqS)) fun xs b => do
    let some (_, l, r) := b.eq? | refuse m!"`{eqS}` is not an equation"
    -- Z5 (step V12): one syntactic recursive call. Occurrences with one supply are one call (the
    -- equation lemma inlines a `let`); calls at two supplies are refused, naming the limit.
    let sups := (← recCallSupplies G (← supplyPlace G) r).foldl (fun acc e => if acc.contains e then acc else acc.push e) #[]
    if sups.size ≥ 2 then
      refuse m!"`{G}`'s step makes recursive calls at {sups.size} supplies: \
        `IsRecLS` is generated for one syntactic recursive call (step V12 Z5); a step with two or \
        more calls is refused until its layout is modelled"
    -- G3 (step V13): two occurrences before inlining are two identities; they may not share a
    -- supply, though the inlined equation reads the same after duplicates are removed.
    -- V18.2: the record-guided validator runs beside the production checks; production stands.
    parallelReport G
    if let some sup ← sharedRecSupply .withException G then
      refuse m!"`{G}` makes two independent recursive calls at one supply `{sup.site}` (two \
        occurrences in `{G}.eq_def`, before inlining): a shared call is bound once, independent \
        calls need their own supplies (step V13 G3){sup.withheld}"
    let s0 ← mkAppM ``Cleap.Supply.site #[toExpr (0 : Nat), xs[2]!]
    let rec_ := mkAppN Gc #[xs[0]!, xs[1]!, s0, xs[3]!, xs[4]!]
    let r' ← kabstract r rec_
    withLocalDeclD `r liftedTy fun rv => do
      let r'' := r'.instantiate1 rv
      if r''.containsFVar xs[0]!.fvarId! then
        refuse m!"`{G}`'s step uses its continuation beyond one recursive call at `site 0 s` \
          (outside step V10.1's layout):{indentExpr l}"
      mkLambdaFVars #[xs[1]!, xs[2]!, xs[3]!, xs[4]!, rv] r''
  let hL ← rflFields (← mkAppOptM ``Cleap.Bridge.PairRecGen.IsRecLS.mk
    #[some liftedTy, some Lad, some Gc]) m!"`{L}` (fuel levels with a supply)"
  let hG ← rflFields (← mkAppOptM ``Cleap.Bridge.PairRecGen.IsRecGS.mk
    #[some liftedTy, some Gc, some z, some st]) m!"`{G}` (one level with a supply)"
  -- The reference zero branch: `toRef` of the generated one (definitional).
  let z' ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `b liftedTy fun b => do
    mkLambdaFVars #[n, b] (← mkAppM ``Cleap.Std.N.L.toRef #[← whnfCore (mkAppN z #[n, b])])
  let hz ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `b liftedTy fun b => do
    let l ← mkAppM ``Cleap.Std.N.L.toRef #[mkAppN z #[n, b]]
    mkLambdaFVars #[n, b] (← mkEqRefl l)
  -- The reference step and its proof, by `stepRefS`.
  let (st', hst) ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `s supTy fun s =>
    withLocalDeclD `b liftedTy fun b =>
    withLocalDeclD `p liftedTy fun p => withLocalDeclD `q liftedTy fun q =>
    withLocalDeclD `p' refTy fun p' => withLocalDeclD `q' refTy fun q' => do
      let body ← whnfCore (mkAppN st #[n, s, b, p, q])
      let (e, pf) ← stepRefS G body p q p' q'
      return (← mkLambdaFVars #[n, s, b, p', q'] e, ← mkLambdaFVars #[n, s, b, p, q] pf)
  let core ← mkAppOptM ``Cleap.Bridge.PairRecGen.IsRecLS.toRef
    #[some liftedTy, some Lad, some Gc, some z, some st, some hL, some hG, some z', some st',
      some hz, some hst]
  let (ty, val) ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `s supTy fun s =>
    withLocalDeclD `a liftedTy fun a => withLocalDeclD `b liftedTy fun b => do
      let xs := #[a, b]
      let pf := mkAppN core #[n, s, xs[ip]!, xs[ix]!]
      let ty ← Core.betaReduce (← instantiateMVars (← inferType pf))
      return (← mkForallFVars #[n, s, a, b] ty, ← mkLambdaFVars #[n, s, a, b] pf)
  addGenTheorem thm ty val
  return thm

/-- **A structure of equations, each proved by `rfl`** (step A7): `ty` is an equation, one of the
structures of a matcher's evidence (`IsSkip`, `IsThreeAt`, `CaseAt`), or a definition that unfolds to
one, under binders. `what` names the matcher in a refusal. -/
partial def proveMatcher (what : MessageData) (ty : Expr) : MetaM Expr := do
  forallTelescope ty fun xs b => do
    if let some (_, l, r) := b.eq? then
      unless ← isDefEq l r do
        refuse m!"{what}: the equation{indentExpr b}\nof the matcher the table reads does not hold"
      return ← mkLambdaFVars xs (← mkEqRefl l)
    if let some c := b.getAppFn.constName? then
      if [``Cleap.Bridge.A7Case.IsSkip, ``Cleap.Bridge.A7Case.IsThreeAt,
          ``Cleap.Bridge.A7Case.CaseAt].contains c then
        let ctor := mkAppN (mkConst (c ++ `mk)) b.getAppArgs
        let fields ← forallTelescope (← inferType ctor) fun fs _ => fs.mapM (inferType ·)
        let args ← fields.mapM (proveMatcher what)
        return ← mkLambdaFVars xs (mkAppN ctor args)
    let some b' ← unfoldDefinition? b | refuse m!"internal: not a matcher's evidence:{indentExpr b}"
    mkLambdaFVars xs (← proveMatcher what b')

/-- The shapes of a generated matcher on a number the table reads. -/
inductive CaseShape where
  /-- `0` and `succ p`. -/
  | two
  /-- `0` and `succ _`: the successor continuation takes `Unit` (step A7, Z1). -/
  | skip
  /-- `0`, `succ 0` and `succ (succ w)` (step A7, Z3). -/
  | three
  /-- The same, the third continuation taking `Unit`. -/
  | threeSkip
  deriving BEq

/-- **The shape of the matcher `L`**, by its type: a fuel, one continuation for each alternative
(from `Unit`, or from the number bound by the pattern), the scrutinee. -/
def caseShape? (L : Name) : MetaM (Option CaseShape) := do
  let ty := (← getConstInfo L).type
  let unit ← mkArrow (mkConst ``Unit) liftedTy
  let num ← mkArrow liftedTy liftedTy
  let shape (conts : List Expr) : MetaM Bool := do
    isDefEq ty (← mkArrow (mkConst ``Nat) (← conts.foldrM (fun a b => mkArrow a b) num))
  if ← shape [unit, num] then return some .two
  if ← shape [unit, unit] then return some .skip
  if ← shape [unit, unit, num] then return some .three
  if ← shape [unit, unit, unit] then return some .threeSkip
  return none

/-- The matcher's function of the predecessor (`M.A2`): the one auxiliary level its own level
calls. -/
def innerMatcher (M : Name) : MetaM Name := do
  let auxs := (← bodyUses (M ++ `G)).filter fun c => c != M ++ `G && M.isPrefixOf c && c.getString! == "G"
  unless auxs.size == 1 do
    refuse m!"`{M ++ `G}` calls {auxs.size} auxiliary levels, where a match of three alternatives has one"
  return auxs[0]!.getPrefix

/-- **`M.toRef_case`**: the reference form of a generated matcher `M.L` on a number: `IsCaseL.toRef`,
or for a match on the predecessor `IsSkip.toRef`, `IsThree.toRef` or `IsThreeSkip.toRef` (step A7),
with every equation of its evidence `rfl`. -/
def caseToRef (L : Name) (shape : CaseShape := .two) : MetaM Name := do
  let m := L.getPrefix
  let thm := m ++ `toRef_case
  if (← getEnv).contains thm then return thm
  let G := m ++ `G
  let val ← match shape with
    | .two => do
      let hL ← rflFields (← mkAppOptM ``Cleap.Bridge.AtomPairedGen.IsCaseL.mk
        #[some (mkConst L), some (mkConst G)]) m!"`{L}` (fuel levels)"
      let hG ← rflFields (← mkAppOptM ``Cleap.Bridge.AtomPairedGen.IsCaseG.mk #[some (mkConst G)])
        m!"`{G}` (one level)"
      mkAppOptM ``Cleap.Bridge.AtomPairedGen.IsCaseL.toRef #[none, none, some hL, some hG]
    | .skip => do
      let h ← proveMatcher m!"`{L}`"
        (mkApp2 (mkConst ``Cleap.Bridge.A7Case.IsSkip) (mkConst L) (mkConst G))
      mkAppM ``Cleap.Bridge.A7Case.IsSkip.toRef #[h]
    | .three | .threeSkip => do
      let m₂ ← innerMatcher m
      let (is, toRef) := if shape == .three
        then (``Cleap.Bridge.A7Case.IsThree, ``Cleap.Bridge.A7Case.IsThree.toRef)
        else (``Cleap.Bridge.A7Case.IsThreeSkip, ``Cleap.Bridge.A7Case.IsThreeSkip.toRef)
      let ty := mkAppN (mkConst is) #[mkConst L, mkConst (m₂ ++ `L), mkConst G, mkConst (m₂ ++ `G)]
      let h ← mkExpectedTypeHint (← proveMatcher m!"`{L}`" ty) ty
      mkAppM toRef #[h]
  let ty ← Core.betaReduce (← inferType val)
  addGenTheorem thm ty val
  return thm

/-- The simp set of a query's normal form: `q.L`, its non-recursive callees unfolded, a reference
form per recursive callee and matcher, and the lifted maps through choices, guards and atoms. -/
partial def collectSimp (L : Name) (seen : NameSet) (unfold : Array Name) (lemmas : Array Name) :
    MetaM (NameSet × Array Name × Array Name) := do
  let gen := (Cleap.Meta.generatedExt.getState (← getEnv))
  let mut seen := seen.insert L
  let mut unfold := unfold.push L
  let mut lemmas := lemmas
  for c in ← bodyUses L do
    if seen.contains c || !(c.getString! == "L") || !gen.contains c then continue
    seen := seen.insert c
    if (← getEnv).contains (c.getPrefix ++ `G) then
      if let some shape ← caseShape? c then
        lemmas := lemmas.push (← caseToRef c shape)
      else
        lemmas := lemmas.push (← recToRef c)
    else
      let (s, u, l) ← collectSimp c seen unfold lemmas
      seen := s; unfold := u; lemmas := l
  return (seen, unfold, lemmas)

/-- The fixed lemmas of the normal form: `toRef` through a choice and a guard, the round trips. -/
def fixedLemmas : Array Name :=
  #[``Cleap.Bridge.AtomPairedGen.toRef_choice2, ``Cleap.Bridge.PairGenRules.toRef_ensureL,
    ``Cleap.Bridge.PairGenRules.toRef_succ, ``Cleap.Bridge.PairGenRules.toRef_zero,
    ``Bool.L.toRef_ofRef, ``Cleap.Std.N.L.toRef_ofRef]

/-- The run `q.L n root`, or `q.L n` for a query that takes no supply (it allocates nothing). -/
def runAt (L : Name) (n : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType (mkApp (mkConst L) n))
  if ty.isForall && ty.bindingDomain!.isConstOf ``KicsLean.Supply then
    return mkApp2 (mkConst L) n (mkConst ``KicsLean.Supply.root)
  return mkApp (mkConst L) n

/-- The normal form of `(q.L n root).toRef` at the fuel variable `n`, and its proof. -/
def normalForm (q : Name) (n : Expr) : MetaM (Expr × Expr × Expr) := do
  let L := q ++ `L
  let (_, unfold, lemmas) ← collectSimp L {} #[] #[]
  let mut thms : SimpTheorems := {}
  for u in unfold do thms ← thms.addDeclToUnfold u
  for l in lemmas ++ fixedLemmas do thms ← thms.addConst l
  let ctx ← Simp.mkContext {} (simpTheorems := #[thms])
  let lhs ← mkAppM ``Cleap.Std.N.L.toRef #[← runAt L n]
  let (r, _) ← simp lhs ctx
  let pf ← match r.proof? with
    | some p => pure p
    | none => mkEqRefl lhs
  return (lhs, r.expr, pf)

/-! ## The differ -/

/-- Where a prediction and a program first differ. -/
structure Mismatch where
  /-- The predicted subterm and the program's. -/
  predicted : Expr
  actual : Expr
  /-- The positions the predicted subterm stands under, innermost first (`markPos`). -/
  under : List Path
  /-- Whether the innermost position was predicted as exactly this subterm. Otherwise it is the
  enclosing one, and a message says so. -/
  exact : Bool

/-- Strips the marks off a term, adding their positions to those it stands under. -/
partial def stripMarks (e : Expr) (under : List Path) : Expr × List Path × Bool :=
  match e with
  | .mdata d b =>
    let (b, us, m) := stripMarks b (match markedPos? d with | some p => p :: under | none => under)
    (b, us, m || (markedPos? d).isSome)
  | _ => (e, under, false)

/-- The first structural mismatch between a marked prediction and the normal form. The roots are
assigned as the walk goes, in the order of the terms: the first use of an unknown fixes its root, so
a root alone is no mismatch, and a later use that disagrees is. -/
partial def firstMismatch (p a : Expr) (under : List Path := []) : MetaM (Option Mismatch) := do
  if ← isDefEq p a then return none
  let (p₀, under, exact) := stripMarks (← instantiateMVars p) under
  let here : Mismatch := { predicted := p₀, actual := a, under, exact }
  let p' ← whnfR p₀
  let a' ← whnfR a
  if p'.getAppFn.isConst && p'.getAppFn == a'.getAppFn &&
      p'.getAppNumArgs == a'.getAppNumArgs then
    for (x, y) in p'.getAppArgs.zip a'.getAppArgs do
      if let some m ← firstMismatch x y under then return some m
    return some here
  if p'.isLambda && a'.isLambda then
    return ← lambdaTelescope p' fun xs b => do
      let some m ← firstMismatch b (a'.beta xs) under | return none
      -- The binders are not in scope of the message.
      return some { m with
        predicted := ← mkLambdaFVars xs m.predicted (usedOnly := true)
        actual := ← mkLambdaFVars xs m.actual (usedOnly := true) }
  return some here

/-- Removes the marks inside a term, for a message. -/
partial def eraseMarks (e : Expr) : Expr :=
  e.replace fun
    | .mdata d b => if (markedPos? d).isSome then some (eraseMarks b) else none
    | _ => none

/-- The nearest variable occurrence, outside the innermost position, that a subterm was read
through. -/
def readThrough (pr : Predicted) : List Path → MetaM (Option Path)
  | [] => return none
  | u :: us => do
    if let some e ← subtermAt pr.term u then
      if (← viewTm e).1 == ``Cleap.Source.Tm.var then return some u
    readThrough pr us

/-- The case on its own predecessor that the successor branch `f` of the case at `path` starts with,
below `let`s only: its position, or none. The source of a match of three alternatives has this form
(`Cleap.Bridge.A7Rules.Needs`). -/
partial def innerCase? (path : Path) (f : Expr) (i : Nat := 0) : MetaM (Option Path) := do
  let (c, args) ← viewTm f
  match c with
  | ``Cleap.Source.Tm.let_ => innerCase? (1 :: path) args[4]! (i + 1)
  | ``Cleap.Source.Tm.caseNat =>
    let (c, xs) ← viewTm args[2]!
    if c == ``Cleap.Source.Tm.var then
      if (← varIdx xs[2]!) == i then return some path
    return none
  | _ => return none

/-- What is below the binders of an expression. -/
def underLams : Expr → Expr
  | .lam _ _ b _ => underLams b
  | e => e

/-- **Which nested cases the program reads in one match** (step A7, Z3). The source of a match of
three alternatives is two cases, and two nested matches are two cases too; the lifter merges a match
on the predecessor into the match that binds it, when nothing stands between. So the choice is read
off the program: starting from two matchers everywhere, a first mismatch of a case with a matcher of
three marks the case, until none is left. Each mark is checked by the unification that follows. -/
partial def readThrees (pr : Predicted) (n nf : Expr) (three : List (Path × Path) := []) :
    MetaM (List (Path × Path)) := do
  if (nf.find? (·.isConstOf ``Cleap.Bridge.A7Case.caseV)).isNone then return []
  let more ← withoutModifyingState do
    let roots := { ← allocRoots [] pr.term {} with three }
    let some m ← firstMismatch (← tgt roots true [] pr.term [] n) nf | return none
    let some u := m.under.head? | return none
    -- Below binders the mismatch is closed over them (`firstMismatch`).
    unless m.exact && (underLams m.predicted).isAppOf ``Cleap.Bridge.PVal.caseL &&
      (underLams m.actual).isAppOf ``Cleap.Bridge.A7Case.caseV do return none
    let some e ← subtermAt pr.term u | return none
    let (c, args) ← viewTm e
    unless c == ``Cleap.Source.Tm.caseNat do return none
    return (← innerCase? (2 :: u) args[4]!).map (u, ·)
  match more with
  | some p => if three.contains p then return three else readThrees pr n nf (p :: three)
  | none => return three

/-- **What the lifter recorded of alternative `num` (from 1) of a match of `k`** (step P21): the
branch the user wrote. A position of the source term names no matcher of the program, so the record is
used only where `q.L` calls one matcher of `k` continuations. It explains, and decides nothing. -/
def recordedBranch (q : Name) (k num : Nat) : MetaM (Option String) := do
  let env ← getEnv
  let ms ← (← bodyUses (q ++ `L)).filterM fun c => do
    if !(c.getString! == "L" && env.contains (c.getPrefix ++ `G)) then return false
    return match ← caseShape? c with
      | some .two | some .skip => k == 2
      | some .three | some .threeSkip => k == 3
      | none => false
  let #[m] := ms | return none
  -- The parameters are the fuel, the continuations, the number.
  match (Cleap.Meta.originsOf? env m).bind (·.params[num]?) with
  | some (.known o@(.branch ..)) => return some o.render
  | _ => return none

/-- **The alternative the subterm at a position stands in** (step A7, Z6): of the innermost match
around it, the branch the user wrote (`recordedBranch`), or its pattern by constructors where there is
no record; its number; and the position of the match. -/
partial def alternativeAt (q : Name) (pr : Predicted) (three : List (Path × Path)) (u : Path) :
    MetaM (Option MessageData) := do
  let i :: p := u | return none
  if i == 1 || i == 2 then
    if let some e ← subtermAt pr.term p then
      if (← viewTm e).1 == ``Cleap.Source.Tm.caseNat then
        let say (at_ : Path) (k num : Nat) (pat : String) : MetaM (Option MessageData) := do
          let what := (← recordedBranch q k num).getD s!"the alternative `{pat}`"
          return m!"\nin {what} (number {num} of {k} of the match at {← pr.at_ at_})"
        if let some (outer, _) := three.find? (·.2 == p) then
          return ← say outer 3 (i + 1) (if i == 1 then "succ zero" else "succ (succ _)")
        if i == 1 then return ← say p (if three.any (·.1 == p) then 3 else 2) 1 "zero"
        if three.any (·.1 == p) then
          -- Above the inner case of a match of three: what its last two alternatives share.
          return m!"\nin the alternatives `succ _` (numbers 2 and 3 of 3 of the match at {← pr.at_ p})"
        return ← say p 2 2 "succ _"
  alternativeAt q pr three p

/-- The refusal of a program that is not the prediction of its source term, naming the source
subterm by position (step A6.3). -/
def mismatchMsg (q : Name) (pr : Predicted) (roots : Roots) (n nf : Expr) : MetaM MessageData := do
  let what := m!"the generated program does not match its source term"
  let some m ← firstMismatch (← tgt roots true [] pr.term [] n) nf | return what
  let mut at_ : MessageData := m!""
  if let u :: us := m.under then
    let approx := if m.exact then m!"" else m!" (approximate: the smallest enclosing subterm)"
    at_ := m!"\nthe prediction of the source subterm{approx} at {← pr.show u}"
    if let some o ← readThrough pr us then
      at_ := at_ ++ m!"\nread through the variable at {← pr.at_ o}"
  -- The alternative around it, or around the innermost variable it was read through (Z6).
  if let some alt ← m.under.findSomeM? (alternativeAt q pr roots.three) then at_ := at_ ++ alt
  -- Name each root of the prediction by the source position that allocated it.
  for (path, r) in roots.toList do
    let r ← instantiateMVars r
    if (m.predicted.find? (· == r)).isSome then
      at_ := at_ ++ m!"\n{r} is the root allocated at {← pr.at_ path} (one unknown or choice of \
        the source, shared by every use of its variable)"
  return m!"{what}: predicted{indentExpr (eraseMarks m.predicted)}\
    \nbut the program has{indentExpr m.actual}{at_}"

/-! ## `q.T` and `q.toRef_eq` -/

/-- The translation's result for a query: `q.T` and `q.toRef_eq` emitted, and the root table
(assigned). -/
structure Target where
  /-- The source term, and the term the target was predicted from. -/
  pred : Predicted
  /-- The roots and supplies, assigned by the unification, by position in `pred.term`. -/
  roots : Roots
  /-- `q.T`, `q.toRef_eq`. -/
  T : Name
  toRefEq : Name
  /-- The generated reference forms of callees. -/
  callees : Array Name

/-- The names of all the leading bindings of `q`'s skeleton, outermost first. -/
def skeletonBinders (q : Name) : MetaM (Array Name) := do
  let some v := ((← getEnv).find? (`LogicSkel ++ q)).bind (·.value?) | return #[]
  let mut v := v
  let mut out := #[]
  repeat
    match v with
    | .letE n _ _ b _ => out := out.push n; v := b
    | _ => break
  return out

/-- The unknowns of `q` that nothing reads, as the source spells them, with their types: read off the
skeleton of `q` and of the definitions it calls. A message uses them, and nothing is decided by them. -/
partial def unusedUnknowns (q : Name) (seen : NameSet := {}) : MetaM (Array (Name × Expr)) := do
  let env ← getEnv
  let some v := (env.find? (`LogicSkel ++ q)).bind (·.value?) | return #[]
  let own ← IO.mkRef #[]
  v.forEach fun e => do
    if let .letE n t b body _ := e then
      if b.getAppFn.isConstOf ``Logic.free && !body.hasLooseBVar 0 && !t.hasLooseBVars then
        own.modify (·.push (n.eraseMacroScopes, t))
  let mut out ← own.get
  for c in ← bodyUses (`LogicSkel ++ q) do
    if (`LogicSkel).isPrefixOf c && !seen.contains c && c != `LogicSkel ++ q then
      out := out ++ (← unusedUnknowns (c.replacePrefix `LogicSkel .anonymous) (seen.insert c))
  return out

/-- **An unread unknown the table does not serve is refused by name** (step A8, Z1), before the program
is compared with the prediction. The table's environments hold numbers, so an unread unknown of another
type has no place in them. -/
partial def checkUnread (q : Name) (roots : Roots) (path : Path) (e : Expr) : MetaM Unit := do
  let (c, args) ← viewTm e
  if c == ``Cleap.Source.Tm.let_ then
    if ← bindsUnread roots path args[4]! then
      unless (← whnf args[1]!).isConstOf ``Cleap.Source.Ty.nat do
        let named ← (← unusedUnknowns q).findM? fun (_, t) =>
          return (← Cleap.Bridge.Extract.natCtors? t).isNone
        let what := match named with
          | some (n, t) => m!"`{n}` is never used, and its type `{t}`"
          | none => m!"the binding at {toString path} is never used, and its type"
        refuse m!"{what} is not a number: a number query is paired only when each of its unread \
          bindings is a number. Remove the binding"
  let kids : List (Nat × Expr) := match c with
    | ``Cleap.Source.Tm.let_ => [(0, args[3]!), (1, args[4]!)]
    | ``Cleap.Source.Tm.choice => [(0, args[2]!), (1, args[3]!)]
    | ``Cleap.Source.Tm.succ => [(0, args[1]!)]
    | ``Cleap.Source.Tm.guard => [(1, args[3]!)]
    | ``Cleap.Source.Tm.recNat | ``Cleap.Source.Tm.caseNat => [(0, args[2]!), (1, args[3]!), (2, args[4]!)]
    | ``Cleap.Source.Tm.rec2 => [(0, args[2]!), (1, args[3]!), (2, args[4]!), (3, args[5]!)]
    | _ => []
  for (i, k) in kids do checkUnread q roots (i :: path) k

/-- **The target of a query**: translate, normalize, unify once, emit `q.T` and `q.toRef_eq`. -/
def emitTarget (q : Name) (src : Expr) : MetaM Target := do
  let pr ← predictedOf src
  withoutModifyingMCtx do checkUnread q (← allocRoots [] src {}) [] src
  if pr.refined then
    -- What the table does not serve is refused at its position in the source term.
    let roots₀ ← allocRoots [] src {}
    withLocalDeclD `n (mkConst ``Nat) fun n => discard <| tgt roots₀ false [] src [] n
  let roots ← allocRoots [] pr.term {}
  let (Tval, eqTy, eqVal, lemmas, roots) ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let (lhs, nf, pf) ← normalForm q n
    let roots := { roots with three := ← readThrees pr n nf }
    let pred ← tgt roots false [] pr.term [] n
    unless ← isDefEq pred nf do refuse (← mismatchMsg q pr roots n nf)
    let pred ← instantiateMVars pred
    if pred.hasMVar then
      refuse m!"a root of the source term is not fixed by the generated program:{indentExpr pred}"
    let Tval ← mkLambdaFVars #[n] pred
    let eqTy ← mkForallFVars #[n] (← mkEq lhs (mkApp (mkConst (q ++ `T)) n))
    let eqVal ← mkLambdaFVars #[n] pf
    let (_, _, lemmas) ← collectSimp (q ++ `L) {} #[] #[]
    return (Tval, eqTy, eqVal, lemmas, roots)
  let Tname := q ++ `T
  let eqName := q ++ `toRef_eq
  let env ← getEnv
  if env.contains Tname || env.contains eqName then
    -- J2: a second request reuses the shared target only after checking it against the present
    -- declaration: both generated, `q.T` the present prediction, `q.toRef_eq` the present equation.
    let gen := Cleap.Meta.generatedExt.getState env
    unless gen.contains Tname && env.contains eqName do
      refuse m!"`{Tname}` or `{eqName}` exists but was not emitted by the generator for this \
        query: refused, not reused"
    let some v := (← getConstInfo Tname).value? | refuse m!"`{Tname}` has no value"
    unless v == Tval do
      refuse m!"the shared target `{Tname}` does not match the present declaration of \
        `{q ++ `L}` (its body changed since the target was emitted): refused, not reused"
    unless (← getConstInfo eqName).type == eqTy do
      refuse m!"the shared equation `{eqName}` does not state the present target: refused, \
        not reused"
  else
    let Tty ← mkArrow (mkConst ``Nat) refTy
    addDecl (Declaration.defnDecl (← mkDefinitionValInferringUnsafe Tname [] Tty Tval
      (.regular 0)))
    Cleap.Meta.recordGenerated #[Tname]
    addGenTheorem eqName eqTy eqVal
  let mut roots' : Roots := { three := roots.three }
  for (k, v) in roots.toList do roots' := roots'.insert k (← instantiateMVars v)
  return { pred := pr, roots := roots', T := Tname, toRefEq := eqName, callees := lemmas }

/-- `#logic_target q`: emits `q.T` and `q.toRef_eq` alone (the translation's check). -/
elab "#logic_target " id:ident : command => Cleap.Meta.Atomic.atomically <| Elab.Command.liftTermElabM do
  let L ← Elab.realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))
  let q := L.getPrefix
  let (src, _) ← Cleap.Bridge.Extract.ofDeclWith q
  let t ← emitTarget q src
  logInfo m!"{t.T}, {t.toRefEq}; callees: {t.callees}"

/-- `#logic_rec_supply f`: emits `f.toRef_recS`, the equation between the generated lift of the
allocating recursion `f` and the model `recLS` (step V10.1). The pairing emitter does not use it
yet. -/
elab "#logic_rec_supply " id:ident : command => Cleap.Meta.Atomic.atomically <| Elab.Command.liftTermElabM do
  let L ← Elab.realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))
  let thm ← recToRefS L
  logInfo m!"{thm}"

/-! ## Summaries emitted with the lift (step V16.3, doc/TASK-V16.md T3, T7)

The lifter records each sub-supply use when it allocates the site (`Cleap.Meta.SiteRec`, in
`liftSummaryExt`): the digit it hands out, what receives it, the lifted lambda it is in and the
binding whose value it is in. `#logic_summary f` turns those records into declarations: for each
unit `u` of `f`'s lift that takes a supply, `u.summary : Summary` (the unit's own body, at its
supply), `u.origins` (each identity's originating binding, V16.5), and for each lifted lambda `i` of
the unit, `u.lam<i>.summary` (its body, at the lambda's own supply: a lifted closure takes one
supply per application, D27, so its paths are rebased by the application, like a named callee's,
Fable's ruling on V16), `u.lam<i>.origins` (the originating bindings of the lambda's own uses,
which `u.origins` does not hold) and `u.lam<i>.supply` (where the value takes its supply from, as
the lifter recorded it where it built the value: `SupplyMode.fresh` for every lifted lambda and
under-applied call, step V17.3). Identities are positions in the unit's records, in the order the lifter
allocated them. The walker `summaryOf` (`Cleap.Bridge.V10Tests`) stays a test oracle; T4 of the brief
compares the two. A unit that hands a site to a function value with no name here is refused by
name: no partial summary is emitted. -/

section SummaryEmit

open Cleap.Bridge.Regions

private def mkNatListE (l : List Nat) : Expr := toExpr l

private def fnBaseE : FnBase → Expr
  | .lam i => mkApp (mkConst ``FnBase.lam) (mkNatLit i)
  | .ret c => mkApp (mkConst ``FnBase.ret) (mkStrLit c)
  | .param k => mkApp (mkConst ``FnBase.param) (mkStrLit k)
  | .contract x => mkApp (mkConst ``FnBase.contract) (mkStrLit x)
  | .choice n a b => mkApp3 (mkConst ``FnBase.choice) (mkNatLit n) (fnBaseE a) (fnBaseE b)

private def calleeE : Callee → Expr
  | .value r => mkApp (mkConst ``Callee.value)
      (mkApp2 (mkConst ``FnRef.mk) (fnBaseE r.base) (mkNatLit r.arrow))
  | .self => mkConst ``Callee.self
  | .fn n => mkApp (mkConst ``Callee.fn) (mkStrLit n)
  | .param n => mkApp (mkConst ``Callee.param) (mkStrLit n)
  | .resolved n => mkApp (mkConst ``Callee.resolved) (mkStrLit n)

private def useE (u : Use) : Expr :=
  let kind := match u.kind with
    | .alloc => mkConst ``UseKind.alloc
    | .delegate c => mkApp (mkConst ``UseKind.delegate) (calleeE c)
  mkApp3 (mkConst ``Use.mk) (mkNatListE u.ident) (mkNatListE u.path) kind

/-- The expression of a summary. -/
def summaryE (sum : Summary) : MetaM Expr := mkListLit (mkConst ``Use) (sum.map useE)

/-- The expression of a list of origins. -/
def originsE (os : List (List Nat × String)) : MetaM Expr := do
  let ty ← mkAppM ``Prod #[← mkAppM ``List #[mkConst ``Nat], mkConst ``String]
  mkListLit ty (← os.mapM fun (i, o) => mkAppM ``Prod.mk #[mkNatListE i, mkStrLit o])

/-- The supply mode of lambda `i` of unit `u`, as the lifter recorded it where it built the value
(step V17.3, R5). An absent record means the provenance this route needs is not available (R8). -/
def supplyModeE (u : Name) (i : Nat) (rec : Cleap.Meta.LiftSummary) : MetaM Expr := do
  match rec.lamSupply.find? (·.1 == i) with
  | some (_, .perApplication) => pure (mkConst ``SupplyMode.fresh)
  | some (_, .captured) =>
    refuseSum m!"lambda {i} of `{u}` is recorded as capturing a sub-supply, but the record carries \
      no capture path: the provenance a `captured` mode needs is not available (step V17.3)"
  | none =>
    refuseSum m!"the lift of `{u}` recorded no supply mode for its lambda {i}: the provenance this \
      route needs is not available (step V17.3); lift the definition again"

/-- Adds one generated data declaration and records it. A name that exists is refused. -/
def addGenData (n : Name) (ty val : Expr) : MetaM Unit := do
  if (← getEnv).contains n then
    refuseSum m!"`{n}` already exists: `#logic_summary` does not overwrite a declaration"
  let d := Declaration.defnDecl (← mkDefinitionValInferringUnsafe n [] ty val (.regular 0))
  addDecl d
  compileDecl d
  Cleap.Meta.recordGenerated #[n]

/-- Adds a lifted lambda's standalone definition (step V18.4) and records it. The tie is checked
syntactically: the declaration as the kernel holds it has the value read from the body. -/
def addLamFn (n : Name) (lps : List Name) (l : StandaloneLam) : MetaM Unit := do
  if (← getEnv).contains n then
    refuseSum m!"`{n}` already exists: `#logic_summary` does not overwrite a declaration"
  let d := Declaration.defnDecl (← mkDefinitionValInferringUnsafe n lps l.type l.value (.regular 0))
  addDecl d
  compileDecl d
  unless (← getConstInfo n).value? == some l.value do
    refuseSum m!"`{n}` is not the lambda read from the body (step V18.4)"
  Cleap.Meta.recordGenerated #[n]

/-- **The tie of an emitted standalone lambda, on consumption (step V18.4, R7)**: lambda `i` of unit
`u`, read again from the unit's current body, is syntactically the value of `u.lam<i>.fn`. A
definitional equality alone is not the tie: it could identify two lambdas the history check
tells apart. -/
def lamTie (u : Name) (i : Nat) : MetaM Bool := do
  let some k := (((Cleap.Meta.recordKeyExt.getState (← getEnv)).find? (bodyDeclOf (← getEnv) u)).getD #[])[0]? |
    return false
  let some rec := Cleap.Meta.findIn Cleap.Meta.liftSummaryExt (← getEnv) k.lift | return false
  let own := ((rec.lams.filter (·.2 == u)).map (·.1)).toList.mergeSort (· ≤ ·)
  let some j := own.idxOf? i | return false
  let some ci := (← getEnv).find? (u ++ Name.mkSimple s!"lam{i}" ++ `fn) | return false
  let (_, lams) ← readBody (bodyDeclOf (← getEnv) u) rec.consumers
  let (some lam, some v) := (lams[j]?, valueOrProof? ci) | return false
  return lam.value == v

/-- **`#logic_summary f` (step V16.3)**: the summaries the lifter recorded for `f`'s lift. Returns
the names it added. -/
def emitSummaries (f : Name) : MetaM (Array Name) := do
  let some rec := Cleap.Meta.findIn Cleap.Meta.liftSummaryExt (← getEnv) f |
    refuseSum m!"`{f}` has no recorded lift: `#logic_summary` reads what the lifter recorded when it \
      lifted the definition (step V16.3)"
  if rec.units.isEmpty then
    refuseSum m!"no unit of `{f}`'s lift takes a supply: it has no summary"
  -- Every summary is computed first, so a refusal adds nothing.
  let mut decls : Array (Name × Expr × Expr) := #[]
  let sumTy := mkConst ``Summary
  let oTy ← mkAppM ``List #[← mkAppM ``Prod #[← mkAppM ``List #[mkConst ``Nat], mkConst ``String]]
  let mut fns : Array (Name × List Name × StandaloneLam) := #[]
  for u in rec.units do
    let (sum, os) ← match summaryOfRecs u none rec with
      | .ok r => pure r
      | .error c => refuseSum m!"`{u}` has no record: {c.text} (step V19.1)"
    decls := decls.push (u ++ `summary, sumTy, ← summaryE sum)
    decls := decls.push (u ++ `origins, oTy, ← originsE os)
    -- the unit's lifted lambdas, standalone (step V18.4): read once, in reading order, matched to
    -- the record's lambdas of the unit in increasing order (as the validator matches them)
    let own := ((rec.lams.filter (·.2 == u)).map (·.1)).toList.mergeSort (· ≤ ·)
    let D := bodyDeclOf (← getEnv) u
    let (occs, standalone) ← if own.isEmpty then pure ([], #[]) else do
      try readBody D rec.consumers
      catch e => refuseSum m!"the lifted lambdas of `{u}` cannot be read standalone: {e.toMessageData}"
    if standalone.size != own.length then
      refuseSum m!"`{D}` has {standalone.size} lifted lambdas where the record of `{u}` has \
        {own.length}: no standalone lambda is emitted (step V18.4)"
    -- the association of read lambdas with recorded ones is checked, not assumed: each lambda's
    -- occurrences must be its record's, one to one (the validator's scope check)
    unless own.isEmpty do
      let r ← match recordOfRun u rec with
        | .ok r => pure r
        | .error c => refuseSum m!"`{u}` has no record: {c.text} (step V19.1)"
      let os := renumberLams r occs
      for i in own do
        if let some (_, why) := (scopeChecks r os (some i)).find? (!·.1) then
          refuseSum m!"the lambda of `{D}` read as lambda {i} is not the record's lambda {i} ({why}): \
            no standalone lambda is emitted (step V18.4)"
    let lps := (← getConstInfo D).levelParams
    for (i, lu) in rec.lams do
      if lu != u then continue
      let (lsum, los) ← match summaryOfRecs u (some i) rec with
        | .ok r => pure r
        | .error c => refuseSum m!"`{u}` has no record: {c.text} (step V19.1)"
      let ln := u ++ Name.mkSimple s!"lam{i}"
      decls := decls.push (ln ++ `summary, sumTy, ← summaryE lsum)
      decls := decls.push (ln ++ `origins, oTy, ← originsE los)
      decls := decls.push (ln ++ `supply, mkConst ``SupplyMode, ← supplyModeE u i rec)
      let some k := own.idxOf? i | refuseSum m!"lambda {i} of `{u}` is not the unit's"
      fns := fns.push (ln ++ `fn, lps, standalone[k]!)
  for (n, ty, v) in decls do addGenData n ty v
  for (n, lps, l) in fns do addLamFn n lps l
  return decls.map (·.1) ++ fns.map (·.1)

end SummaryEmit

/-- `#logic_summary f`: emits the summaries the lifter recorded for `f` (step V16.3). For a mutual
group, one request emits the summaries of every unit of the group's lift. -/
syntax (name := logicSummary) "#logic_summary " ident : command

@[command_elab logicSummary] def elabLogicSummary : Elab.Command.CommandElab := fun stx =>
  match stx with
  | `(#logic_summary $id:ident) => Cleap.Meta.Atomic.atomically <| Elab.Command.liftTermElabM do
    let L ← Elab.realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))
    let ns ← emitSummaries L.getPrefix
    logInfo m!"{ns}"
  | _ => Elab.throwUnsupportedSyntax

end Cleap.Meta.PairGen
