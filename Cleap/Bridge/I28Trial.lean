import Cleap.Bridge.I28NatOnly
import Cleap.Meta.Body

/-!
# Cleap.Bridge.I28Trial: `NatOnly` of a generated context, proved row by row (step I28)

doc/TASK-LEAN-PARALLEL-478.md, I28; results in doc/reports/REPORT-I28.md. **No command uses this.** The production
proof is `Cleap.Meta.PairGen.emitNatOnly`: it unfolds the tables in a hypothesis and splits every match, for which Lean
derives a splitter of each matcher.

`examine q` never splits. It computes each table at the paths that a row needs, and writes the terms of
`Cleap/Bridge/I28NatOnly.lean`. Everything it reads from a definition is a guess that the kernel checks: the rows, and
also the bound, which it takes from the numbers that occur in the table's body. Four answers are kept apart:

* `proved`: the proof of `NatOnly q.ctx`.
* `rejected`: a path whose root isn't a number, with the proof of `¬ NatOnly q.ctx`.
* `uncovered`: a table or a row of a shape that the rule doesn't serve, named.
* An exception at a limit (heartbeats, recursion depth) isn't caught here; `answer` reports it as `exhausted`.
-/

open Lean Meta
open Cleap.Meta (bodyOf bodyUses)

namespace Cleap.Bridge.I28

/-- What the examination of a context finds. A reason is text: a type that holds a `MessageData` brings
`Classical.choice` into the lemmas that Lean adds to it. -/
inductive Finding where
  | proved (proof : Expr)
  /-- `path` is as the table reads it, from the outermost site inward; the root is its reverse. -/
  | rejected (path : List Nat) (site : Expr) (disproof : Expr)
  | uncovered (table : Name) (why : String)

/-- One row, as computed. -/
inductive Row where
  /-- A site of its own or none, and nothing below it. -/
  | site (bad? : Option Expr)
  | call (table : Name)
  | other (why : String)

/-- A message as text, with its terms printed in the present context. -/
def textOf (m : MessageData) : MetaM String := do (← addMessageContextFull m).toString

/-- The greatest number that occurs in a body, or 0. The tables' matches compare a site number with such numbers. -/
def greatestLit (e : Expr) : MetaM Nat := do
  let top ← IO.mkRef 0
  e.forEach fun
    | .lit (.natVal n) => top.modify (max n)
    | _ => pure ()
  top.get

/-- **A guess of the bound**: one more than the greatest number in the body of the table, of its matchers, and of the
constants below its name (the body of a recursion). A matcher may have the name of another table, since Lean makes one
matcher for two matches of one shape. The theorem's last premise checks the guess. -/
def guessBound (T : Name) : MetaM Nat := do
  let env ← getEnv
  let mut top := 0
  for c in #[T] ++ (← bodyUses T).filter (fun c => c != T && (T.isPrefixOf c || isMatcherCore env c)) do
    if let .value v := bodyOf env c then top := max top (← greatestLit v)
  return top + 1

/-- The most rows that are tried. The generator numbers its sites from 0 without gaps, so a greater bound isn't one of
its tables, and a sparse table shouldn't cost a row for each gap. -/
def maxRows : Nat := 4096

/-- The most calls below calls that are followed; each is of another table. -/
def maxDepth : Nat := 1024

private def natTy : Expr := mkConst ``Nat
private def pathTy : Expr := mkApp (mkConst ``List [.zero]) natTy
private def siteTy : Expr := mkApp (mkConst ``Option [.zero]) (mkConst ``KicsLean.Site)
private def tableTy : Expr := mkConst ``Table
private def nil : Expr := mkApp (mkConst ``List.nil [.zero]) natTy
private def cons (a p : Expr) : Expr := mkApp3 (mkConst ``List.cons [.zero]) natTy a p
/-- The list of tables, as a term. -/
def tablesTerm : List Expr → Expr
  | [] => mkApp (mkConst ``List.nil [.zero]) tableTy
  | T :: Ts => mkApp3 (mkConst ``List.cons [.zero]) tableTy T (tablesTerm Ts)
private def rflOf (o : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) siteTy o
private def rflBool (b : Name) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst b)

/-- The value of a table at a path: the table unfolded once, then its matches; a call of another table stays. -/
def valueAt (T : Name) (path : Expr) : MetaM Expr := do
  let e := mkApp (mkConst T) path
  withTransparency .instances <| whnf ((← unfoldDefinition? e).getD e)

/-- Whether a value is a site or none, and the site if `okSite` refuses it. None for anything else. -/
def siteOf? (o : Expr) : MetaM (Option (Option Expr)) := do
  if o.isAppOfArity ``Option.none 1 then return some none
  unless o.isAppOfArity ``Option.some 2 do return none
  let s ← whnfR o.appArg!
  if s.isConstOf ``KicsLean.Site.branch then return some none
  unless s.isAppOfArity ``KicsLean.Site.data 1 do return none
  let c ← whnfR s.appArg!
  if c.isConstOf ``KicsLean.TypeCode.nat then return some none
  if c.isConstOf ``KicsLean.TypeCode.bool || c.isAppOfArity ``KicsLean.TypeCode.prod 2 then return some (some c)
  return none

/-- The table that a value reads at the path `rest`. -/
def callOf? (o rest : Expr) : Option Name :=
  match o with
  | .app (.const T []) p => if p == rest then some T else none
  | _ => none

/-- Computes a row: at the site alone, and at a longer path `m :: a :: r`. -/
def readRow (T : Name) (m : Nat) : MetaM Row :=
  withLocalDeclD `a natTy fun a => withLocalDeclD `r pathTy fun r => do
    let other (why : MessageData) : MetaM Row := return .other (← textOf why)
    let here ← valueAt T (cons (mkRawNatLit m) nil)
    let below ← valueAt T (cons (mkRawNatLit m) (cons a r))
    match callOf? here nil, callOf? below (cons a r) with
    | some G, some G' => if G == G' then return .call G else other m!"reads {G}, then {G'}"
    | some G, none => other m!"reads {G} at the site alone, and below it{indentExpr below}"
    | none, G? =>
      let some bad? ← siteOf? here | other m!"has at the site{indentExpr here}"
      -- A site that isn't allowed refutes the property, whatever is below it.
      if bad?.isSome || below.isAppOfArity ``Option.none 1 then return .site bad?
      match G? with
      | some G => other m!"has a site of its own, and reads {G} below it"
      | none => other m!"has below the site{indentExpr below}"

/-- Whether the table computes to nothing at every number from `B` on, asked for a number `k + B` that isn't known. The
kernel asks it again in the proof; asked here, a guess that is too small is reported as such. -/
def endsAt (T : Name) (B : Nat) : MetaM Bool :=
  withLocalDeclD `k natTy fun k => withLocalDeclD `rest pathTy fun rest => do
    let m ← mkAppM ``HAdd.hAdd #[k, mkRawNatLit B]
    isDefEq (mkApp (mkConst T) (cons m rest)) (mkApp (mkConst ``Option.none [.zero]) (mkConst ``KicsLean.Site))

/-- What is known of one table: the rows, with the bound. -/
structure Read where
  table : Name
  bound : Nat
  rows : Array Row

/-- Reads the tables that `T` reaches, each once, and stops at the first site that isn't allowed: the path to it from the
root table, and its type. `path` is the way to `T`, innermost first. A table of `known` has its theorem and isn't read.
`depth` bounds the calls below calls. -/
def readAll (known : List (Name × Expr)) (depth : Nat) (T : Name) (path : List Nat) :
    ExceptT (List Nat × Expr) (StateRefT (Array Read) (StateRefT (Option (Name × String)) MetaM)) Unit := do
  if (← getThe (Array Read)).any (·.table == T) || known.any (·.1 == T) then return
  let note (why : String) : MetaM (Option (Name × String)) := return some (T, why)
  let depth + 1 := depth
    | let n ← note s!"is more than {maxDepth} calls deep"
      modifyThe (Option (Name × String)) (·.or n)
  let bound ← guessBound T
  if bound > maxRows then
    let n ← note s!"has the number {bound - 1}; at most {maxRows} rows are tried"
    modifyThe (Option (Name × String)) (·.or n)
    return
  let mut rows := #[]
  match ← (siteOf? (← valueAt T nil) : MetaM _) with
  | some none => pure ()
  | some (some c) => throwThe _ (path.reverse, c)
  | none =>
    let n ← note s!"at no site, has no site and not none"
    modifyThe (Option (Name × String)) (·.or n)
  for m in [0:bound] do
    let row ← readRow T m
    rows := rows.push row
    match row with
    | .site (some c) => throwThe _ ((m :: path).reverse, c)
    | .other why =>
      let n ← note s!"at site {m}, {why}"
      modifyThe (Option (Name × String)) (·.or n)
    | _ => pure ()
  unless ← endsAt T bound do
    let n ← note s!"isn't shown to be empty at every number from {bound} on"
    modifyThe (Option (Name × String)) (·.or n)
  -- The state has the table before the tables it reads, so that a recursion ends.
  modifyThe (Array Read) (·.push { table := T, bound, rows })
  for h : m in [0:rows.size] do
    if let .call G := rows[m] then readAll known depth G (m :: path)

/-- `T ∈ Ts`. -/
def memOf (T : Name) : List Expr → MetaM Expr
  | [] => throwError "internal: {T} was not read"
  | U :: Ts => do
    if U.isConstOf T then return mkApp3 (mkConst ``List.Mem.head [.zero]) tableTy U (tablesTerm Ts)
    return mkApp5 (mkConst ``List.Mem.tail [.zero]) tableTy (mkConst T) U (tablesTerm Ts) (← memOf T Ts)

section Terms

variable (known : List (Name × Expr)) (names : List Expr) (Ts : Expr)

/-- `∀ rest, Step Ts rest (T (m :: rest))`. -/
def rowProof (T : Name) (m : Nat) (row : Row) : MetaM Expr := do
  let R := mkConst T
  match row with
  | .site _ =>
    return mkAppN (mkConst ``step_site) #[Ts, R, mkRawNatLit m, rflBool ``true,
      .lam `a natTy (.lam `r pathTy (rflOf (mkApp (mkConst ``Option.none [.zero]) (mkConst ``KicsLean.Site))) .default)
        .default]
  | .call G =>
    let same := .lam `rest pathTy (rflOf (mkApp (mkConst G) (.bvar 0))) .default
    match known.lookup G with
    | some pf => return mkAppN (mkConst ``step_known) #[Ts, R, mkConst G, mkRawNatLit m, pf, same]
    | none => return mkAppN (mkConst ``step_call) #[Ts, R, mkConst G, mkRawNatLit m, ← memOf G names, same]
  | .other why => throwError "internal: no proof for a row that {why}"

/-- `Rows Ts T lo hi`, halved until one row is left; `fuel` is at least the number of rows. -/
def rowsProof (T : Name) (rows : Array Row) (fuel lo hi : Nat) : MetaM Expr := do
  let R := mkConst T
  if h : lo + 1 = hi ∧ lo < rows.size then
    return mkAppN (mkConst ``Rows.one) #[Ts, R, mkRawNatLit lo, ← rowProof known names Ts T lo rows[lo]]
  let fuel + 1 := fuel | throwError "internal: rows {lo} to {hi} of {T} are left"
  unless lo + 1 < hi do throwError "internal: no rows from {lo} to {hi} of {T}"
  let mid := (lo + hi) / 2
  return mkAppN (mkConst ``Rows.join) #[Ts, R, mkRawNatLit lo, mkRawNatLit mid, mkRawNatLit hi,
    ← rowsProof T rows fuel lo mid, ← rowsProof T rows fuel mid hi]

/-- `Reads Ts T`, with the bound `B`. The tail is stated for every number `k + B`. -/
def tableProof (T : Name) (B : Nat) (rows : Array Row) : MetaM Expr := do
  let tail := .lam `k natTy (.lam `rest pathTy
    (rflOf (mkApp (mkConst ``Option.none [.zero]) (mkConst ``KicsLean.Site))) .default) .default
  return mkAppN (mkConst ``table_of_rows) #[Ts, mkConst T, mkRawNatLit B, rflBool ``true,
    ← rowsProof known names Ts T rows B 0 B, tail]

end Terms

/-- `Closed Ts` for tables that were read. -/
def closedProof (known : List (Name × Expr)) (reads : List Read) : MetaM Expr := do
  let names := reads.map (mkConst ·.table)
  let Ts := tablesTerm names
  let P := mkApp (mkConst ``Reads) Ts
  let rec go : List Read → MetaM Expr
    | [] => return mkApp (mkConst ``forall_nil) P
    | r :: rs => do
      let pf ← tableProof known names Ts r.table r.bound r.rows
      return mkApp5 (mkConst ``forall_cons) P (mkConst r.table) (tablesTerm (rs.map (mkConst ·.table))) pf (← go rs)
  go reads

/-- The table `R` of a context `fun p => R p.reverse`. -/
def tableOfCtx? (ctx : Name) : MetaM (Option Name) := do
  let .value v := bodyOf (← getEnv) ctx | return none
  match v with
  | .lam _ _ (.app (.const R []) p) _ =>
    return if p == mkApp2 (mkConst ``List.reverse [.zero]) natTy (.bvar 0) then some R else none
  | _ => return none

/-- `NatOnly ctx`, the statement that `emitNatOnly` proves of `q.ctx`. -/
def statement (ctx : Name) : Expr :=
  mkApp (mkConst ``Cleap.Bridge.PairComplete.NatOnly) (mkConst ctx)

/-- **The trial**: examines a context. `known` has proofs of `∀ p, okSite (T p) = true` for tables `T`, which aren't
examined again. The terms are not checked here. -/
def examine (ctx : Name) (known : List (Name × Expr) := []) : MetaM Finding := do
  let some R ← tableOfCtx? ctx | return .uncovered ctx "is not a table read at the reversed path"
  if let some pf := known.lookup R then
    return .proved <| mkApp2 (mkConst ``natOnly_of_all) (mkConst R) pf
  let ((found, reads), left?) ← ((readAll known maxDepth R []).run.run #[]).run none
  match found, left? with
  | .error (path, site), _ =>
    let p := path.foldr (fun m p => cons (mkRawNatLit m) p) nil
    return .rejected path site (mkApp3 (mkConst ``not_natOnly_reverse) (mkConst R) p (rflBool ``false))
  | .ok (), some (T, why) => return .uncovered T why
  | .ok (), none =>
    let names := reads.toList.map (mkConst ·.table)
    let closed ← closedProof known reads.toList
    return .proved <| mkAppN (mkConst ``natOnly_of_closed) #[tablesTerm names, closed, mkConst R, ← memOf R names]

/-- `∀ p, okSite (T p) = true` for one table: what a later context can use as `known`. -/
def proveTable (T : Name) (known : List (Name × Expr) := []) : MetaM (Option (Expr × Expr)) := do
  let ty := .forallE `p pathTy (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
    (mkApp (mkConst ``okSite) (.app (mkConst T) (.bvar 0))) (mkConst ``true)) .default
  if let some pf := known.lookup T then return some (ty, pf)
  let ((found, reads), left?) ← ((readAll known maxDepth T []).run.run #[]).run none
  let (.ok (), none) := (found, left?) | return none
  let names := reads.toList.map (mkConst ·.table)
  let closed ← closedProof known reads.toList
  let pf := .lam `p pathTy (mkAppN (mkConst ``Closed.all) #[tablesTerm names, closed, .bvar 0, mkConst T,
    ← memOf T names]) .default
  return some (ty, pf)

end Cleap.Bridge.I28
