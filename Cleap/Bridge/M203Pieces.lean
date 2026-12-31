import Cleap.Bridge.M159Confirm
import Cleap.Bridge.M203Fast

/-!
# Cleap.Bridge.M203Pieces: `#logic_neg_confirm` with a check in pieces (step M203, an experiment)

doc/TASK-LEAN-AFTER-1508.md M203; doc/reports/REPORT-M203.md. Three private commands. Each is the public command with another check, so request, evidence, theorem and messages are its own (`M159Confirm.runWith`).

* `#m203_one`: one computation, with the functions of `M203Fast`.
* `#m203_pieces`: the same functions, in lemmas that the kernel checks one after another: the rows of the request, the lines without their zeros, each `perBlock` lines, the last row. The rows are definitions, which all lemmas use.
* `#m203_split`: the same pieces with the functions that `#logic_neg_confirm` has today. For a comparison: it shows what the pieces alone do. Evidence with a value's equation gets today's check.

**The pieces are added to an environment of their own, and the command gets it only when the last one is accepted.** So a refusal leaves no declaration. **All pieces share one count of heartbeats**, so together they have the limit that one check has.

What `Meta` reads here is a guess, which the kernel checks. If a request or its evidence can't be read, or was read wrongly, `#m203_one`'s check decides (today's for `#m203_split`).

**No public command reads this module.**
-/

namespace Cleap.Bridge.M203Pieces

open Lean Meta Elab
open Cleap.Source (Rel)
open Cleap.Bridge.GraphGen (atomically)
open Cleap.Bridge.M19Confirm (Asked)
open Cleap.Bridge.M128Verdict (Verdict auxLemma countAnew)
open Cleap.Bridge.M159Confirm (Check runWith)
open Cleap.Bridge.M23Round (Src Rule)
open Cleap.Bridge.M150Sparse (Terms Thin ThinLine)
open Cleap.Bridge.M203Fast (Tree)

/-! ## Reading the request and the evidence -/

/-- A head in normal form. A term that has one of these heads already is taken as it is. -/
def head (names : List Name) (e : Expr) : MetaM Expr := do
  if let some c := e.getAppFn.constName? then if names.contains c then return e
  withTransparency .all (whnf e)

def natOf (e : Expr) : MetaM (Option Nat) := match e with
  | .lit (.natVal n) => return some n
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat _)) (.lit (.natVal n))) _ => return some n
  | _ => Cleap.Bridge.NegTableGen.readNat e

/-- An integer, first as numerals are written. -/
def intOf (e : Expr) : MetaM (Option Int) := do
  let numeral? : Expr → Option Nat
    | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Int _)) (.lit (.natVal n))) _ => some n
    | _ => none
  match e with
  | .app (.const ``Int.ofNat _) (.lit (.natVal n)) => return some (.ofNat n)
  | .app (.const ``Int.negSucc _) (.lit (.natVal n)) => return some (.negSucc n)
  | .app (.app (.app (.const ``Neg.neg _) (.const ``Int _)) _) x => if let some n := numeral? x then return some (-(n : Int))
  | _ => if let some n := numeral? e then return some n
  Cleap.Bridge.NegTableGen.readInt e

/-- The things of a list. `fuel` bounds its length. -/
def listOf {α : Type} (f : Expr → MetaM (Option α)) (e : Expr) (fuel : Nat := 100000) : MetaM (Option (List α)) := do
  let mut e := e
  let mut out := #[]
  for _ in [0:fuel] do
    e ← head [``List.cons, ``List.nil] e
    if e.isAppOfArity ``List.nil 1 then return some out.toList
    unless e.isAppOfArity ``List.cons 3 do return none
    let some x ← f e.appFn!.appArg! | return none
    out := out.push x
    e := e.appArg!
  return none

/-- The two parts of a pair. -/
def pairOf {α β : Type} (f : Expr → MetaM (Option α)) (g : Expr → MetaM (Option β)) (e : Expr) : MetaM (Option (α × β)) := do
  let e ← head [``Prod.mk] e
  unless e.isAppOfArity ``Prod.mk 4 do return none
  let (some a, some b) := (← f e.appFn!.appArg!, ← g e.appArg!) | return none
  return some (a, b)

/-- The position of an unknown. -/
def varOf (e : Expr) (fuel : Nat := 100000) : MetaM (Option Nat) := do
  let mut e := e
  for i in [0:fuel] do
    e ← head [``Cleap.Source.Var.here, ``Cleap.Source.Var.there] e
    if e.isAppOf ``Cleap.Source.Var.here then return some i
    unless e.isAppOfArity ``Cleap.Source.Var.there 4 do return none
    e := e.appArg!
  return none

/-- The unknowns of a body, and the rows of its leading guards, with the public numbers `pub`. -/
def rowsOf (pub : Nat → Int) (body : Expr) (fuel : Nat := 100000) : MetaM (Option (Nat × List Thin)) := do
  let heads := [``Cleap.Source.Tm.let_, ``Cleap.Source.Tm.guard]
  let mut e := body
  let mut n := 0
  let mut out : Array (Rel × List (Int × Nat) × Int) := #[]
  for _ in [0:fuel] do
    e ← head heads e
    let args := e.getAppArgs
    if e.isAppOfArity ``Cleap.Source.Tm.let_ 5 && out.isEmpty then
      let (a, x) := (← head [``Cleap.Source.Ty.nat] args[1]!, ← head [``Cleap.Source.Tm.free] args[3]!)
      unless a.isConstOf ``Cleap.Source.Ty.nat && x.isAppOf ``Cleap.Source.Tm.free do break
      n := n + 1
      e := args[4]!
    else if e.isAppOfArity ``Cleap.Source.Tm.guard 4 then
      let c ← head [``Cleap.Source.Tm.atom] args[2]!
      unless c.isAppOfArity ``Cleap.Source.Tm.atom 4 do break
      let cs := c.getAppArgs
      let rel ← head [``Rel.le, ``Rel.eq] cs[1]!
      let (some ts, some k) := (← listOf (pairOf intOf varOf) cs[2]!, ← intOf cs[3]!) | return none
      out := out.push (if rel.isConstOf ``Rel.eq then .eq else .le, ts, k)
      e := args[3]!
    else break
  return some (n, out.toList.foldr (fun (rel, ts, k) rest => M203Fast.withRows rel (M166Rows.gather n ts, LeastPoint.pubSum n pub ts + k) rest) [])

def srcOf (e : Expr) : MetaM (Option Src) := do
  let e ← head [``Src.row, ``Src.line, ``Src.unknown] e
  unless e.getAppNumArgs == 1 do return none
  let some i ← natOf e.appArg! | return none
  if e.isAppOf ``Src.row then return some (.row i)
  if e.isAppOf ``Src.line then return some (.line i)
  if e.isAppOf ``Src.unknown then return some (.unknown i)
  return none

def lineOf (e : Expr) : MetaM (Option ThinLine) := do
  let e ← head [``M23Round.Line.mk] e
  unless e.isAppOfArity ``M23Round.Line.mk 2 do return none
  let how ← head [``Rule.sum, ``Rule.div] e.appFn!.appArg!
  let how? ← if how.isAppOfArity ``Rule.sum 1 then pure ((← listOf (pairOf intOf srcOf) how.appArg!).map Rule.sum)
    else if how.isAppOfArity ``Rule.div 2 then
      let (some d, some s) := (← natOf how.appFn!.appArg!, ← srcOf how.appArg!) | return none
      pure (some (Rule.div d s))
    else pure none
  let (some how, some (cs, k)) := (how?, ← pairOf (listOf intOf) intOf e.appArg!) | return none
  return some ⟨how, M150Sparse.pack 0 cs, k⟩

/-- What the pieces are made from. All of it is a guess. -/
structure Parts where
  /-- The evidence is about the guards, and not with a value's equation. -/
  guards : Bool
  derivation : Expr
  n : Nat
  rows : List Thin
  lines : List ThinLine

def thinOf (e : Expr) : MetaM (Option Thin) := do
  let e ← head [``LeastPoint.Con.mk] e
  unless e.isAppOfArity ``LeastPoint.Con.mk 3 do return none
  let (some cs, some k) := (← listOf intOf e.getAppArgs[1]!, ← intOf e.getAppArgs[2]!) | return none
  return some (M150Sparse.pack 0 cs, k)

def readParts (r : Asked) (w : Expr) : MetaM (Option Parts) :=
  tryCatchRuntimeEx (do
    let w ← head [``M19Cert.Evidence.guards, ``M19Cert.Evidence.value] w
    let guards := w.isAppOfArity ``M19Cert.Evidence.guards 1
    unless guards || w.isAppOfArity ``M19Cert.Evidence.value 1 do return none
    let D ← head [``M23Round.Derivation.mk] w.appArg!
    unless D.isAppOfArity ``M23Round.Derivation.mk 2 do return none
    let some lines ← listOf lineOf D.appFn!.appArg! | return none
    let some ns ← M107Read.readNums Cleap.Bridge.NegTableGen.readDepth r.ρ | return none
    let some (n, rows) ← rowsOf (M107Read.at_ ns) r.body | return none
    let last ← if guards then pure (some []) else match r.point? with
      | some (v, _) => listOf thinOf (← mkAppM ``LeastPoint.valueCons #[r.ρ, r.body, v])
      | none => pure none
    let some last := last | return none
    return some { guards, derivation := w.appArg!, n, rows := rows ++ last, lines }) fun _ => return none

/-! ## Terms -/

def natE : Nat → Expr := mkRawNatLit
def intE : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (natE n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (natE n)
def pairT (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b
def pairE (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
def listT (a : Expr) : Expr := mkApp (mkConst ``List [0]) a
def listE (a : Expr) (xs : List Expr) : Expr := xs.foldr (mkApp3 (mkConst ``List.cons [0]) a) (mkApp (mkConst ``List.nil [0]) a)
def termT : Expr := pairT (mkConst ``Nat) (mkConst ``Int)
def thinT : Expr := pairT (listT termT) (mkConst ``Int)
def thinE (t : Thin) : Expr := pairE (listT termT) (mkConst ``Int) (listE termT (t.1.map fun p => pairE (mkConst ``Nat) (mkConst ``Int) (natE p.1) (intE p.2))) (intE t.2)
def srcE : Src → Expr
  | .row i => mkApp (mkConst ``Src.row) (natE i)
  | .line i => mkApp (mkConst ``Src.line) (natE i)
  | .unknown i => mkApp (mkConst ``Src.unknown) (natE i)
def lineT : Expr := mkConst ``ThinLine
def ruleE : Rule → Expr
  | .sum ps => mkApp (mkConst ``Rule.sum) (listE (pairT (mkConst ``Int) (mkConst ``Src)) (ps.map fun p => pairE (mkConst ``Int) (mkConst ``Src) (intE p.1) (srcE p.2)))
  | .div d s => mkApp2 (mkConst ``Rule.div) (natE d) (srcE s)
/-- A line whose row is `says`. -/
def lineE (l : ThinLine) (says : Expr) : Expr := mkApp2 (mkConst ``ThinLine.mk) (ruleE l.how) says

def treeT : Expr := mkApp (mkConst ``Tree) thinT
/-- What `grow d` gives. -/
def treeE (d : Nat) (xs : List Expr) : Expr :=
  let rec go : Nat → List Expr → Expr × List Expr
    | 0, [] => (mkApp2 (mkConst ``Tree.leaf) thinT (mkApp (mkConst ``Option.none [0]) thinT), [])
    | 0, x :: xs => (mkApp2 (mkConst ``Tree.leaf) thinT (mkApp2 (mkConst ``Option.some [0]) thinT x), xs)
    | d + 1, xs => let (l, xs) := go d xs; let (r, xs) := go d xs; (mkApp3 (mkConst ``Tree.node) thinT l r, xs)
  (go d xs).1

/-! ## The pieces -/

/-- How a piece ended that wasn't accepted. `ε` is a parameter as in `Verdict`, so that no theorem about this type reaches `Classical.choice` through `Exception`. -/
inductive Failed (ε : Type) where
  /-- A guess of `Meta` was wrong, which says nothing about the evidence. -/
  | misread
  | verdict (v : Verdict ε)

/-- An environment of its own, to which the pieces are added. -/
abbrev PieceM := StateT Environment (ExceptT (Failed Exception) MetaM)

/-- Adds one declaration, with what is left of the heartbeats. `guess` is whether it says that `Meta` read something rightly. -/
def add (decl : Declaration) (guess : Bool) : PieceM Unit := do
  let opts ← getOptions
  match ← M132Fresh.checkHere (← get) (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl (← readThe Core.Context).cancelTk? with
  | .ok env => set env
  | .error e =>
    -- A wrong guess is a type error, of the whole proof or of a part of it.
    let wrong := match e with | .declTypeMismatch .. | .appTypeMismatch .. => true | _ => false
    if guess && wrong then throwThe (Failed Exception) .misread
    throwThe (Failed Exception) (.verdict (← Verdict.failed e))

/-- A name that this environment doesn't have. (`mkAuxDeclName` looks at the command's.) -/
def fresh (kind : Name) : PieceM Name := do
  let (name, ngen) := (← getDeclNGen).mkUniqueName (← get) («infix» := kind)
  setDeclNGen ngen
  return name

def addDef (type value : Expr) : PieceM Expr := do
  let name ← fresh `_piece
  add (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }) true
  return mkConst name

def addThm (type value : Expr) (guess : Bool := false) : PieceM Expr := do
  let name ← fresh `_proof
  add (.thmDecl { name, levelParams := [], type, value }) guess
  return mkConst name

/-- So many lines are in one lemma. -/
def perBlock : Nat := 8

def blocks {α : Type} (k : Nat) (xs : List α) (fuel : Nat := xs.length) : List (List α) := match fuel with
  | 0 => []
  | fuel + 1 => if xs.isEmpty then [] else xs.take k :: blocks k (xs.drop k) fuel

def eqE (type a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) type a b
def reflE (type a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) type a
def trueE : Expr := mkConst ``Bool.true
def isTrue (e : Expr) : Expr := eqE (mkConst ``Bool) e trueE
def andE (p q : Expr) : Expr := mkApp2 (mkConst ``And) p q
def intro (p q x y : Expr) : Expr := mkApp4 (mkConst ``And.intro) p q x y
def appendE (a b : Expr) : Expr :=
  let t := listT lineT
  mkAppN (mkConst ``HAppend.hAppend [0, 0, 0]) #[t, t, t, mkApp2 (mkConst ``instHAppendOfAppend [0]) t (mkApp (mkConst ``List.instAppend [0]) lineT), a, b]
/-- The blocks one behind the other, from the first on. -/
def together : List Expr → Expr
  | [] => listE lineT []
  | [s] => s
  | s :: ss => appendE s (together ss)

/-- The theorem that puts two parts of the lines together, folded over the blocks. `proof` gives the lemma of a block, and `app` the theorem with its lists, numbers and premises. -/
def fold (app : (a b i j ha hj hb : Expr) → Expr) : List (Expr × Expr × Nat) → Nat → Expr
  | [], _ => mkConst ``True.intro
  | [(_, h, _)], _ => h
  | (s, h, k) :: rest, i => app s (together (rest.map (·.1))) (natE i) (natE (i + k)) h (reflE (mkConst ``Nat) (natE (i + k))) (fold app rest (i + k))

/-- The context and the type of the request's body. -/
def typeArgs (r : Asked) : MetaM (Array Expr) := do
  let t ← whnfR (← instantiateMVars (← inferType r.body))
  unless t.isAppOfArity ``Cleap.Source.Tm 2 do throwError "the request's body isn't a term"
  return t.getAppArgs

/-- `confirm … = true`, from a proof that the evidence checks. The first piece is that the table has the rule. `Meta` doesn't infer the type of a piece, since its environment has none. -/
def confirming (r : Asked) (w : Expr) (evidence : PieceM Expr) : PieceM Expr := do
  let args := (← typeArgs r) ++ #[r.tbl, r.ρ, r.body]
  let (whole, args) := match r.point? with
    | some (v, _) => (mkConst ``M203Fast.confirm_of_ok, args ++ #[v, w])
    | none => (mkConst ``M203Fast.confirmAny_of_ok, args ++ #[w])
  let .forallE _ enabled _ _ ← instantiateForall (← inferType whole) args | throwError "the theorem has no premise"
  let stmt ← mkEq (← r.at_ ``M19Cert.confirm ``M19Cert.confirmAny w) trueE
  let named ← addThm enabled (reflE (mkConst ``Bool) trueE)
  let scope := if r.point?.isSome then #[] else #[reflE (mkConst ``NegTable.Scope) (mkConst ``NegTable.Scope.noResult)]
  addThm stmt (mkAppN whole (args ++ #[named] ++ scope ++ #[← evidence]))

/-- The value that the check is about. Evidence about the guards doesn't look at it. -/
def valueOf (r : Asked) : MetaM Expr := do
  match r.point? with
  | some (v, _) => return v
  | none => return mkApp (mkConst ``Cleap.Source.Val.bot) (← typeArgs r)[1]!

/-- The pieces with the functions of `M203Fast`. -/
def fastPieces (r : Asked) (w : Expr) (x : Parts) : PieceM Expr := confirming r w do
  let v ← valueOf r
  let last := (← head [``M23Round.Derivation.mk] x.derivation).appArg!
  let d := Nat.log2 (max x.rows.length x.lines.length) + 1
  let (n, dE) := (natE x.n, natE d)
  let rowsE ← if x.guards then mkAppM ``M203Fast.guardRowsF #[r.ρ, r.body] else mkAppM ``M203Fast.valueRowsF #[r.ρ, r.body, v]
  -- The rows of the lines are in the lines and in the tree.
  let says := x.lines.map (thinE ·.says)
  let R ← addDef treeT (treeE d (x.rows.map thinE))
  let T ← addDef treeT (treeE d says)
  let ss ← (blocks perBlock (List.zipWith lineE x.lines says)).mapM fun b => return (← addDef (listT lineT) (listE lineT b), b.length)
  let ls := together (ss.map (·.1))
  let holds (t xs : Expr) := mkApp3 (mkConst ``M203Fast.Holds) dE t xs
  let grown (t : Expr) := reflE (pairT treeT (listT thinT)) (pairE treeT (listT thinT) t (listE thinT []))
  let nat := mkConst ``Nat
  let part (f : Name) := mkApp3 (mkConst f [0, 0]) nat (listT thinT) rowsE
  let (p1, p2) := (eqE nat (part ``Prod.fst) n, holds R (part ``Prod.snd))
  let hRows ← addThm (andE p1 p2) (intro p1 p2 (reflE nat n) (grown R)) true
  let thinned := mkApp2 (mkConst ``M150Sparse.thinLines) (mkApp (mkConst ``M150Sparse.scanFast) n) (mkApp (mkConst ``M23Round.Derivation.lines) x.derivation)
  let some' := mkApp2 (mkConst ``Option.some [0]) (listT lineT) ls
  let optT := mkApp (mkConst ``Option [0]) (listT lineT)
  let saysE := mkApp4 (mkConst ``List.map [0, 0]) lineT thinT (.lam `l lineT (mkApp (mkConst ``ThinLine.says) (.bvar 0)) .default) ls
  let (q1, q2) := (eqE optT thinned some', holds T saysE)
  let hLines ← addThm (andE q1 q2) (intro q1 q2 (reflE optT some') (grown T)) true
  let mut i := 0
  let mut done := #[]
  for (s, k) in ss do
    let h ← addThm (isTrue (mkAppN (mkConst ``M203Fast.linesF) #[n, dE, R, T, s, natE i])) (reflE (mkConst ``Bool) trueE)
    done := done.push (s, h, k)
    i := i + k
  let h := if done.isEmpty then reflE (mkConst ``Bool) trueE else fold (fun a b i j ha hj hb => mkAppN (mkConst ``M203Fast.linesF_append) #[n, dE, R, T, b, a, i, j, ha, hj, hb]) done.toList 0
  let hLast ← addThm (isTrue (mkAppN (mkConst ``M203Fast.lastF) #[n, dE, R, T, mkApp2 (mkConst ``List.length [0]) lineT ls, last])) (reflE (mkConst ``Bool) trueE)
  let part (f : Name) (p q h : Expr) := mkApp3 (mkConst f) p q h
  return mkAppN (mkConst (if x.guards then ``M203Fast.guards_of_pieces else ``M203Fast.value_of_pieces)) ((← typeArgs r) ++
    #[r.ρ, r.body, v, n, dE, x.derivation, R, T, ls, part ``And.left p1 p2 hRows, part ``And.right p1 p2 hRows, part ``And.left q1 q2 hLines, part ``And.right q1 q2 hLines, h, hLast])

/-- The pieces with the functions of the public command. -/
def splitPieces (r : Asked) (w : Expr) (x : Parts) : PieceM Expr := confirming r w do
  unless x.guards do throwThe (Failed Exception) .misread
  let v ← valueOf r
  let last := (← head [``M23Round.Derivation.mk] x.derivation).appArg!
  let n := natE x.n
  let nat := mkConst ``Nat
  let lines := List.zipWith lineE x.lines (x.lines.map (thinE ·.says))
  let R ← addDef (listT thinT) (listE thinT (x.rows.map thinE))
  let L ← addDef (listT lineT) (listE lineT lines)
  let ss ← (blocks perBlock lines).mapM fun b => return (← addDef (listT lineT) (listE lineT b), b.length)
  let pairsT := pairT nat (listT thinT)
  let rowsE := pairE nat (listT thinT) n R
  let hRows ← addThm (eqE pairsT (← mkAppM ``M166Rows.thinRows #[← mkAppM ``SumFibre.numIx #[r.ρ], natE 0, r.body]) rowsE) (reflE pairsT rowsE) true
  let optT := mkApp (mkConst ``Option [0]) (listT lineT)
  let some' := mkApp2 (mkConst ``Option.some [0]) (listT lineT) L
  let hLines ← addThm (eqE optT (mkApp2 (mkConst ``M150Sparse.thinLines) (mkApp (mkConst ``M150Sparse.scanFast) n) (mkApp (mkConst ``M23Round.Derivation.lines) x.derivation)) some') (reflE optT some') true
  let refusedT := mkApp (mkConst ``Option [0]) (mkConst ``M23Round.Refused)
  let none' := mkApp (mkConst ``Option.none [0]) (mkConst ``M23Round.Refused)
  let mut i := 0
  let mut done := #[]
  for (s, k) in ss do
    let h ← addThm (eqE refusedT (mkAppN (mkConst ``M166Rows.rowFirst) #[n, R, L, natE i, s]) none') (reflE refusedT none')
    done := done.push (s, h, k)
    i := i + k
  let h := if done.isEmpty then reflE refusedT none' else fold (fun a b i j ha hj hb => mkAppN (mkConst ``M203Fast.rowFirst_append) #[n, R, L, b, a, i, j, ha, hj, hb]) done.toList 0
  let hLast ← addThm (eqE refusedT (mkApp3 (mkConst ``M203Fast.rowLast) n R (mkApp2 (mkConst ``M150Sparse.ThinDerivation.mk) L last)) none') (reflE refusedT none')
  return mkAppN (mkConst ``M203Fast.guards_of_split) ((← typeArgs r) ++ #[r.ρ, r.body, v, n, R, x.derivation, L, hRows, hLines, h, hLast])

/-! ## The checks and their commands -/

/-- One computation. -/
def oneCheck : Check := fun r w => do
  match ← auxLemma (← mkEq (← r.at_ ``M203Fast.confirmFast ``M203Fast.confirmFastAny w) trueE) (reflE (mkConst ``Bool) trueE) with
  | .accepted ok => return .accepted (← mkAppM (if r.point?.isSome then ``M203Fast.confirm_of_fast else ``M203Fast.confirmAny_of_fast) #[ok])
  | v => return v

/-- The pieces, and `whole` where they can't be made. -/
def inPieces (make : Asked → Expr → Parts → PieceM Expr) (whole : Check) : Check := fun r w => do
  let some x ← readParts r w | whole r w
  countAnew
  match ← (make r w x).run (← getEnv) |>.run with
  | .ok (ok, env) => setEnv env; return .accepted ok
  | .error .misread => whole r w
  | .error (.verdict v) => return v

def pieceCheck : Check := inPieces fastPieces oneCheck
def splitCheck : Check := inPieces splitPieces M19Confirm.checked

def oneCmd : Name := .mkSimple "#m203_one"

/-- `#m203_one ans [by w] as name`: `#logic_neg_confirm`, where the kernel looks rows up in a tree and runs functions that are written for it. Experimental (step M203). -/
syntax (name := m203One) "#m203_one " term:max (&" by " term:max)? " as " ident : command

@[command_elab m203One]
def elabM203One : Command.CommandElab := fun stx =>
  atomically (runWith oneCmd oneCheck ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId (elabw := M176Written.elabEvidence))

def piecesCmd : Name := .mkSimple "#m203_pieces"

/-- `#m203_pieces ans [by w] as name`: the same, in lemmas that the kernel checks one after another. Experimental (step M203). -/
syntax (name := m203Pieces) "#m203_pieces " term:max (&" by " term:max)? " as " ident : command

@[command_elab m203Pieces]
def elabM203Pieces : Command.CommandElab := fun stx =>
  atomically (runWith piecesCmd pieceCheck ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId (elabw := M176Written.elabEvidence))

def splitCmd : Name := .mkSimple "#m203_split"

/-- `#m203_split ans [by w] as name`: `#logic_neg_confirm`'s own functions, in lemmas. Experimental (step M203). -/
syntax (name := m203Split) "#m203_split " term:max (&" by " term:max)? " as " ident : command

@[command_elab m203Split]
def elabM203Split : Command.CommandElab := fun stx =>
  atomically (runWith splitCmd splitCheck ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId (elabw := M176Written.elabEvidence))

end Cleap.Bridge.M203Pieces
