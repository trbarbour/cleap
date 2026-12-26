import Execute
import Today
import Request
import Cleap.Bridge.M5Client

/-!
# The comparison of step M47, private to this directory

An **arm** is one way to show an answer: `today`, the elaborator of `#logic_neg_show` with a clock (`Today.lean`); `equation` and `parts`, the search run as a
program, with either confirmation (`Execute.lean`). A line has the key, the arm, what came of it, microseconds for the whole and for each step, and the message as a hash.

* `m47_client REPEAT KEY ANSWER`: a checked-in request by each arm, in an order that turns with the repeat.
* `m47_steps KEY ANSWER`: the run without the kernel, with the time of each step. The search and the conversion are apart here.
* `m47_spoil KEY ANSWER`: the same request with one part of the proposal made wrong, for each part and each confirmation; then once more unspoiled.
* `m47_system FILE KEY ARM`: a generated system by one arm. It gets the definitions that `#logic_neg_table` would make, without code. The run whose cuts are shown is `sum2`'s.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegTable

namespace M47

inductive Arm where
  | today | equation | parts
  /-- The run without the kernel, for the time of its steps. It isn't a way to show an answer. -/
  | propose
  deriving DecidableEq, Repr

def Arm.all : List Arm := [.today, .equation, .parts]
def Arm.named (s : String) : Option Arm := (all ++ [Arm.propose]).find? fun a => ((reprStr a).splitOn ".").getLast! == s
def Arm.name (a : Arm) : String := ((reprStr a).splitOn ".").getLast!

/-- The one message of a command, which is taken from the log. -/
def said (act : CommandElabM Unit) : CommandElabM (Bool × String) := do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  act
  let ms := (← get).messages.toList
  modify fun s => { s with messages := before }
  let texts ← ms.mapM fun m => m.data.toString
  return (ms.all (·.severity == .information), "\n".intercalate texts)

/-- One arm on one answer: what came of it, the message, and the microseconds of each step. -/
unsafe def runArm (arm : Arm) (e : Term) : CommandElabM (String × String × String) := do
  match arm with
  | .today =>
    let ((ok, text), t) ← clocked fun _ => said do elabCommand (← `(m47_today $e))
    let s ← NegTableGen.spent.get
    return (if ok then "shown" else "failed", text, s!"{t}\t{s.read} {s.confirm} {s.kernel} {s.checks}")
  | _ =>
    let ((r, t, _), all) ← clocked fun _ => liftTermElabM (execute e (if arm == .parts then .parts else .equation) .no (proposeOnly := arm == .propose))
    let (how, text) ← match r with
      | .shown text => pure ("shown", text)
      | .notRun why => return ("notrun", ← why.toString, s!"{all}\t{t.text}")
      | .refused ps => pure ("refused", ", ".intercalate ps)
    return (how, text, s!"{all}\t{t.text}")

def line (key arm how text times : String) : String := "\t".intercalate [key, arm, how, times, toString text.hash]

syntax "m47_client " num str term : command
@[command_elab commandM47_client___] unsafe def elabClient : CommandElab := fun stx => do
  let i := stx[1].toNat
  let key := (stx[2].isStrLit?).get!
  let arms := Arm.all.drop (i % 3) ++ Arm.all.take (i % 3)
  let mut texts := #[]
  for arm in arms do
    let (how, text, times) ← runArm arm ⟨stx[3]⟩
    IO.println s!"RUN\t{i}\t{line key arm.name how text times}"
    texts := texts.push text
  unless texts.all (· == texts[0]!) do throwError "{key}: the arms show different messages:\n{"\n---\n".intercalate texts.toList}"

syntax "m47_steps " str term : command
@[command_elab commandM47_steps__] unsafe def elabSteps : CommandElab := fun stx => do
  let (how, text, times) ← runArm .propose ⟨stx[2]⟩
  IO.println s!"STEPS\tclient\t{line (stx[1].isStrLit?).get! "propose" how text times}"

syntax "m47_spoil " str term : command
@[command_elab commandM47_spoil__] unsafe def elabSpoil : CommandElab := fun stx => do
  let key := (stx[1].isStrLit?).get!
  for way in [Way.equation, .parts] do
    for s in Spoil.all ++ [.no] do
      let (r, _, spoiled) ← liftTermElabM (execute ⟨stx[2]⟩ way s)
      let how := match r with
        | .shown _ => "shown"
        | .notRun _ => "notrun"
        | .refused ps => s!"refused: {", ".intercalate ps}"
      IO.println s!"SPOIL\t{key}\t{(reprStr way).splitOn "." |>.getLast!}\t{s.name}\t{if spoiled then "wrong" else "same"}\t{how}"
      -- a changed part that is true as well, though the function leaves it out, passes part by part; it is recorded
      if spoiled == (how == "shown") && !(spoiled && way matches .parts) then throwError "{key}: {s.name}: {how}"

/-! ## Generated systems -/

def bare (body : Cleap.Source.Tm [] .nat) : NegQuery [] .nat :=
  NegQuery.ofNumSel M5Client.sum2.ctx [] body (fun _ h => nomatch h) .nil

def define (n : Name) (type value : Expr) : MetaM Unit := do
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })

/-- The definitions, and the answer as a term. -/
def systemAnswer (w : M33.Written) : TermElabM Term := do
  let q := `M47.Made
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

syntax "m47_system " str str str : command
@[command_elab commandM47_system___] unsafe def elabSystem : CommandElab := fun stx => do
  let [file, key, arm] := [1, 2, 3].map fun i => (stx[i].isStrLit?).get! | throwUnsupportedSyntax
  let some w := (← M33.readLines file).find? (fun w => w.case.key == key) | throwError "no such request"
  let e ← liftTermElabM (systemAnswer w)
  if arm == "none" then IO.println s!"RUN\t{line key arm "shown" "" "0\t"}"; return
  let some arm := Arm.named arm | throwError "no such arm"
  let (how, text, times) ← runArm arm e
  IO.println s!"RUN\t{line key arm.name how text times}"
  if how != "shown" then IO.println text

end M47
