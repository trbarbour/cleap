import Cleap.Bridge.M33First

/-!
# Requests for the finders of step M33: checked-in ones, and systems written as text

`Case`: a request in the form that every finder takes. `client_any` and `client_value` make one from a request of a checked-in file, whose term it writes out so that
the compiled finders can run on it. Lean's kernel compares that term with the generated query (`same`). `system`: the request that a line of text
describes, for the generated sets.
-/

open Lean Meta Elab
open Cleap.Source (Ctx Ty Tm Var Val Env Rel Total)
open Cleap.Bridge.AbsCases (natCtx lets)
open Cleap.Bridge.NegTable (Table Inp isTotal isTotal_iff)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M33First

namespace M33

register_option m33.file : String := { defValue := "" }

/-- One request. -/
structure Case where
  name : String
  Γ : Ctx
  a : Ty
  input : Inp Γ
  body : Tm Γ a
  tbl : Table libXV.Root
  /-- Whether the query's checker is the library's own, with no hints and none supplied. -/
  plain : Bool
  ask : Ask a

/-! ## Systems as text -/

/-- A guard: the coefficients, innermost unknown first, whether it is an equation, and the constant. -/
structure Guard where
  coeffs : List Int
  equation : Bool
  const : Int
  deriving Repr, ToExpr

def unknown? : (n : Nat) → Nat → Option (Var (natCtx n []) .nat)
  | 0, _ => none
  | _ + 1, 0 => some .here
  | n + 1, j + 1 => (unknown? n j).map .there

def terms (n : Nat) (cs : List Int) : List (Int × Var (natCtx n []) .nat) :=
  (cs.zipIdx).filterMap fun (c, j) => if c == 0 then none else (unknown? n j).map (c, ·)

/-- `let …; atom &> … &> x`, as in the steps before, and here a guard may be an equation. -/
def query (n : Nat) (gs : List Guard) : Tm [] .nat :=
  lets n (gs.foldr (fun g e => .guard (.atom (if g.equation then .eq else .le) (terms n g.coeffs) g.const) e)
    (match unknown? n 0 with | some x => .var x | none => .failed))

def ask : Option Nat → Ask .nat
  | none => .any
  | some v => .value (.ofNat v) (Total.ofNat v)

def leaves : List libXV.Root := [.inl .guardAtom, .inl .letFree, .inr .guardsClash]

/-- The tables of step M17. -/
def tableFor : Option Nat → Table libXV.Root
  | none => ⟨leaves ++ [.inl .freeN], by decide⟩
  | some _ => ⟨leaves ++ [.inr .valueClash, .inl .freeN], by decide⟩

def system (name : String) (n : Nat) (gs : List Guard) (v : Option Nat) : Case :=
  ⟨name, [], .nat, (Env.nil : Env []), query n gs, tableFor v, true, ask v⟩

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

/-- `1,-2:3` is an inequality, `1,-2=3` an equation. -/
def readGuard (s : String) : Except String Guard := do
  let equation := s.contains '='
  let [cs, k] := s.splitOn (if equation then "=" else ":") | throw s
  return ⟨← (cs.splitOn ",").mapM integer, equation, ← integer k⟩

structure Written where
  name : String
  value : Option Nat
  unknowns : Nat
  guards : List Guard

def readLine (s : String) : Except String Written := do
  let [name, value, n, gs] := s.splitOn "\t" | throw s
  return ⟨name, ← if value == "any" then pure none else some <$> number value, ← number n, ← (gs.splitOn ";").mapM readGuard⟩

def Written.case (l : Written) : Case := system l.name l.unknowns l.guards l.value

def readLines (file : String) : IO (Array Written) := do (← IO.FS.lines file).mapM fun s => IO.ofExcept (readLine s)

/-! ## Values as text -/

def showVal : {a : Ty} → Val a → String
  | _, .bot => "⊥"
  | _, .zero => "0b"
  | _, .one => "1b"
  | _, .pair u v => s!"({showVal u}, {showVal v})"
  | _, .nzero => "0"
  | _, .succ v => (Val.num? (.succ v)).elim s!"succ {showVal v}" toString

def showEnv : {Γ : Ctx} → Env Γ → List String
  | _, .nil => []
  | _, .cons v ρ => showVal v :: showEnv ρ

/-- The request as text: the query, the input with the first binder first, and the value. Equal texts are the same request. -/
def Case.key (c : Case) : String :=
  let v := match c.ask with | .any => "any" | .value v _ => showVal v
  s!"{c.name}({", ".intercalate (showEnv (Inp.env c.input)).reverse}) {v}"

/-! ## Requests of checked-in files -/

initialize clientCases : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun xs => xs.foldl (· ++ ·) #[] }

syntax "client_any " ident term:max : command
syntax "client_value " ident term:max : command
syntax "client_requests " ident : command

/-- A request that isn't closed, or doesn't elaborate at its place, is logged and left out. -/
def client (isAny : Bool) (q : Name) (req : Term) : TermElabM Unit := do
  let body ← Term.withoutErrToSorry <| Term.elabTerm (mkIdent (q ++ `negQuery ++ `body)) none
  let ty ← mkAppM (if isAny then ``Cleap.Bridge.NegTable.AnyRequest else ``Cleap.Bridge.NegTable.Request) #[body]
  let r ← Term.withoutErrToSorry do
    let r ← Term.elabTermEnsuringType req ty
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars r
  if r.hasMVar || r.hasFVar || r.hasSorry then throwError "not closed"
  let k := (clientCases.getState (← getEnv)).size
  let written ← withTransparency .all (reduce body (explicitOnly := false) (skipTypes := false) (skipProofs := true))
  let table ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverload (mkIdent (q ++ `negTable)))
  let checker ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverload (mkIdent (q ++ `negChecker)))
  let plain ← withTransparency .all (isDefEqGuarded checker (mkConst ``Cleap.Bridge.ValRule.libXVChecker))
  let some full := (← realizeGlobalConstNoOverload (mkIdent (q ++ `negQuery))).getPrefix.eraseMacroScopes.toString.dropPrefix? "Cleap." | throwError "another name"
  let part (f : Name) : MetaM Expr := do whnfR (← mkAppM f #[r])
  let ask ← if isAny then mkAppOptM ``Ask.any #[(← inferType body).appArg!]
    else mkAppM ``Ask.value #[← part ``Cleap.Bridge.NegTable.Request.v, ← part ``Cleap.Bridge.NegTable.Request.obs]
  let input ← part (if isAny then ``Cleap.Bridge.NegTable.AnyRequest.input else ``Cleap.Bridge.NegTable.Request.input)
  let bodyTy ← inferType body
  let Γ ← withTransparency .all (reduce bodyTy.appFn!.appArg! (explicitOnly := false) (skipTypes := false))
  let a ← withTransparency .all (reduce bodyTy.appArg! (explicitOnly := false) (skipTypes := false))
  let names ← withTransparency .all (reduce (← mkAppM ``Table.names #[table]) (explicitOnly := false) (skipTypes := false))
  let tbl := mkAppN (mkConst ``Table.mk (← mkConstWithFreshMVarLevels ``Table.mk).constLevels!) #[mkApp (mkConst ``Cleap.Bridge.NegTable.RuleLib.Root) (mkConst ``libXV), names, ← mkAppM ``Table.nodup #[table]]
  let made (b t : Expr) : Expr := mkAppN (mkConst ``Case.mk) #[toExpr full.toString, Γ, a, input, b, t, toExpr plain, ask]
  let name := `M33.Client ++ .mkSimple s!"case{k}"
  let decl (n : Name) (value : Expr) : Declaration :=
    .defnDecl { name := n, levelParams := [], type := mkConst ``Case, value, hints := .abbrev, safety := .safe }
  -- the request of the file itself, which the proofs are about; and the same written out, which runs
  addDecl (decl (name ++ `given) (← instantiateMVars (made body table)))
  addAndCompile (decl name (← instantiateMVars (made written tbl)))
  addDecl (.thmDecl { name := name ++ `same, levelParams := [], type := ← mkEq (mkConst name) (mkConst (name ++ `given)), value := ← mkEqRefl (mkConst name) })
  modifyEnv (clientCases.addEntry · name)

def runClient (isAny : Bool) (q : Ident) (req : Term) : Command.CommandElabM Unit := do
  let file := m33.file.get (← getOptions)
  try Command.liftTermElabM (client isAny q.getId req)
  catch e => logInfo m!"left out, {file}: {q} {req}\n{e.toMessageData}"

elab_rules : command
  | `(client_any $q:ident $req:term) => runClient true q req
  | `(client_value $q:ident $req:term) => runClient false q req

/-- All of them, as one list. -/
elab_rules : command
  | `(client_requests $x:ident) => Command.liftTermElabM do
    let cases := clientCases.getState (← getEnv)
    let ty ← mkAppM ``Array #[mkConst ``Case]
    let value ← mkArrayLit (mkConst ``Case) (cases.toList.map (mkConst ·))
    addAndCompile (.defnDecl { name := `M33.Client ++ x.getId, levelParams := [], type := ty, value, hints := .abbrev, safety := .safe })
    logInfo m!"{cases.size} requests"

end M33
