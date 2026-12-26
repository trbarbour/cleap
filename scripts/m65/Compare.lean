import Wrong
import Today
import Request
import Cleap.Bridge.M5Client

/-!
# The comparison of step M65, private to this directory

An **arm** is one way to show an answer: `today`, the elaborator of `#logic_neg_show` with a clock (`Today.lean`); `exact` and `core`, the record read by
reduction and confirmed by one equation (`Read.lean`). A line has the key, the arm, what came of it, microseconds for the whole and for each step, and the
message as a hash.

* `m65_client REPEAT KEY ANSWER`: a checked-in request by each arm, in an order that turns with the repeat.
* `m65_spoil KEY ANSWER`: the same request with one part of the record changed, for each part and each way to confirm; then once more unchanged.
* `m65_system FILE KEY ARM`: a generated system by one arm. It gets the definitions that `#logic_neg_table` would make, without code. The run whose cuts are shown is `sum2`'s.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegTable

namespace M65

inductive Arm where
  | today | exact | core
  deriving DecidableEq, Repr

def Arm.all : List Arm := [.today, .exact, .core]
def Arm.name (a : Arm) : String := ((reprStr a).splitOn ".").getLast!
def Arm.named (s : String) : Option Arm := all.find? (·.name == s)

/-- The messages of a command, which are taken from the log. -/
def said (act : CommandElabM Unit) : CommandElabM (Bool × String) := do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  act
  let ms := (← get).messages.toList
  modify fun s => { s with messages := before }
  let texts ← ms.mapM fun m => m.data.toString
  return (ms.all (·.severity == .information), "\n".intercalate texts)

/-- One arm on one answer: what came of it, the message, and the microseconds of each step. -/
def runArm (arm : Arm) (e : Term) : CommandElabM (String × String × String) := do
  match arm with
  | .today =>
    let ((ok, text), t) ← clocked fun _ => said do elabCommand (← `(m65_today $e))
    let s ← NegTableGen.spent.get
    return (if ok then "shown" else "failed", text, s!"{t}\t{s.read} {s.confirm} {s.kernel} {s.checks}")
  | _ =>
    let ((r, t), all) ← clocked fun _ => liftTermElabM (execute e (if arm == .core then .core else .exact))
    let (how, text) ← match r with
      | .shown text => pure ("shown", text)
      | .unread why => pure ("unread", ← why.toString)
      | .refused ps why => pure ("refused", s!"{", ".intercalate ps}: {← why.toString}")
    return (how, text, s!"{all}\t{t.text}")

def line (key arm how text times : String) : String := "\t".intercalate [key, arm, how, times, toString text.hash]

syntax "m65_client " num str term : command
@[command_elab commandM65_client___] def elabClient : CommandElab := fun stx => do
  let i := stx[1].toNat
  let key := (stx[2].isStrLit?).get!
  let mut texts := #[]
  for arm in Arm.all.drop (i % 3) ++ Arm.all.take (i % 3) do
    let (how, text, times) ← runArm arm ⟨stx[3]⟩
    IO.println s!"RUN\t{i}\t{line key arm.name how text times}"
    if how != "shown" then IO.println s!"WHY\t{key}\t{arm.name}\t{(text.replace "\n" " ").take 300}"
    else texts := texts.push text
  unless texts.all (· == texts[0]!) do throwError "{key}: the arms show different messages:\n{"\n---\n".intercalate texts.toList}"

/-- What each way has to say. A true explanation in another place, or one left out, is valid; a part that is left out of `core` is allowed for the rule only. -/
def expected (way : Way) (part : String) (changed : Bool) : Option String :=
  if !changed then some "accepted" else match way with
  | .exact => some "refused"
  | .core => some (if part == "noLeftOut" then "accepted" else "refused")
  | .valid => if part == "noDetail" || part == "noLeftOut" || part.startsWith "true: " then some "accepted"
    else if part == "detail" || part == "leftOut" then none  -- the changed part can be true by chance
    else some "refused"

syntax "m65_spoil " str term : command
@[command_elab commandM65_spoil__] def elabSpoil : CommandElab := fun stx => do
  let key := (stx[1].isStrLit?).get!
  let lines ← liftTermElabM <| reading do
    let (a, _, isValue) ← answer ⟨stx[2]⟩
    let (_, _, r, _) ← readRecord a isValue
    let made := (Spoil.all.map fun s => let (lit, changed) := r.spoiled s; (s.name, lit, changed)) ++
      ((← others a r).map fun (k, lit) => (s!"true: {k}", lit, true)) ++ [("no", (r.spoiled .no).1, false)]
    made.flatMapM fun (part, lit, changed) => do
      if !changed && part != "no" then return [s!"SPOIL\t{key}\t-\t{part}\tsame\t-"]
      [Way.exact, .core, .valid].mapM fun way => do
        let v ← verdict way a lit isValue
        if let some x := expected way part changed then unless v == x do throwError "{key}: {part}, {reprStr way}: {v}"
        return s!"SPOIL\t{key}\t{(reprStr way).splitOn "." |>.getLast!}\t{part}\t{if changed then "changed" else "same"}\t{v}"
  for x in lines do IO.println x

/-! ## Generated systems -/

def bare (body : Cleap.Source.Tm [] .nat) : NegQuery [] .nat :=
  NegQuery.ofNumSel M5Client.sum2.ctx [] body (fun _ h => nomatch h) .nil

def define (n : Name) (type value : Expr) : MetaM Unit := do
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })

/-- The definitions, and the answer as a term. -/
def systemAnswer (w : M33.Written) : TermElabM Term := do
  let q := `M65.Made
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let elabT (t : Term) (type? : Option Expr) : TermElabM Expr := do
    let e ← Term.elabTermEnsuringType t type?
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let make (n : Name) (type value : Term) : TermElabM Unit := do
    let type ← elabT type none
    define (q ++ n) type (← elabT value type)
  define (q ++ `body) (← elabT (← `(Cleap.Source.Tm [] .nat)) none)
    (← withTransparency .all (reduce (mkApp2 (mkConst ``M33.query) (toExpr w.unknowns) (toExpr w.guards)) (explicitOnly := false) (skipTypes := false) (skipProofs := true)))
  make `negQuery (← `(NegQuery [] .nat)) (← `(bare $(id `body)))
  let names ← withTransparency .all (reduce (← mkAppM ``Table.names #[mkApp (mkConst ``M33.tableFor) (toExpr w.value)]) (explicitOnly := false) (skipTypes := false))
  make `negTable (← `(Table ValRule.libXV.Root)) (← `(⟨$(← Term.exprToSyntax names), by decide⟩))
  make `negChecker (← `(TableChecker ValRule.libXV)) (← `(ValRule.libXVChecker))
  let rep ← `((⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport M5Client.sum2.ctx M5Client.sum2.L))
  match w.value with
  | none =>
    make `replyAny (← `((req : AnyRequest ($(id `negQuery)).body) → (rep : RunReport M5Client.sum2.ctx M5Client.sum2.L) →
        AnyAnswer $(id `negChecker) $(id `negQuery) $(id `negTable) req Cleap.Std.N rep))
      (← `(fun req rep => NegTable.replyAny $(id `negChecker) $(id `negQuery) $(id `negTable) req rep (LineMember.anySource ($(id `negQuery)).body)))
    `($(id `replyAny) (Request.any (Cleap.Source.Env.nil : Cleap.Source.Env [])) $rep)
  | some v =>
    make `reply (← `((req : Request ($(id `negQuery)).body) → (rep : RunReport M5Client.sum2.ctx M5Client.sum2.L) →
        Answer $(id `negChecker) $(id `negQuery) $(id `negTable) req Cleap.Std.N rep))
      (← `(fun req rep => NegTable.reply $(id `negChecker) $(id `negQuery) $(id `negTable) req rep (LineMember.source ($(id `negQuery)).body)))
    `($(id `reply) (Request.value (Cleap.Source.Env.nil : Cleap.Source.Env []) (.ofNat $(Syntax.mkNumLit (toString v)))) $rep)

syntax "m65_system " str str str : command
@[command_elab commandM65_system___] def elabSystem : CommandElab := fun stx => do
  let [file, key, arm] := [1, 2, 3].map fun i => (stx[i].isStrLit?).get! | throwUnsupportedSyntax
  let some w := (← M33.readLines file).find? (fun w => w.case.key == key) | throwError "no such request"
  let e ← liftTermElabM (systemAnswer w)
  if arm == "none" then IO.println s!"RUN\t{line key arm "shown" "" "0\t"}"; return
  let some arm := Arm.named arm | throwError "no such arm"
  let (how, text, times) ← runArm arm e
  IO.println s!"RUN\t{line key arm.name how text times}"
  if how != "shown" then IO.println text

end M65
