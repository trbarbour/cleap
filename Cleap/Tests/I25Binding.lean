import Cleap.Tests.Q16
import Cleap.Tests.AtomSurface
import Cleap.Tests.I24Registration
import Cleap.Tests.I25Walk

/-!
# Cleap.Tests.I25Binding: the walk that proves a shared binding once, beside the generator (step I25)

Brief: "I25" in doc/TASK-LEAN-AFTER-476.md. Report: doc/reports/REPORT-I25.md. Each program below is a text. It is
elaborated by the generator as it is and by the trial (`Cleap/Tests/I25Walk.lean`), each time from the same environment, and
undone. The two must leave the same constants, statements, axioms, records, origins, reasons and messages.
The trial may leave more proofs, and the table says where.
-/

open Lean Meta Elab Command
open Cleap.Meta Cleap.Meta.MonoTac
open Cleap.Meta.Atomic (atomically dryRun restoringEnv)
open Cleap.Tests.I25Walk
open Cleap.Tests.I24Registration (unnumbered kindOf)

namespace Cleap.Tests.I25Binding

open Cleap Cleap.Tests Cleap.Tests.Sharing
open Cleap.Std (N)

/-! ## The three ways -/

/-- The generator as it is; the same, with its walk counted; and the trial. -/
inductive Arm where
  | production | counted | trial
  deriving DecidableEq, Repr

/-- Runs `x` with the arm's tactics in place, and only `x`. -/
def Arm.run {α : Type} (a : Arm) (x : CommandElabM α) : CommandElabM α := do
  let ns? := match a with
    | .production => none
    | .counted => some `Cleap.Tests.I25Walk.Counting
    | .trial => some `Cleap.Tests.I25Walk.Binding
  let some ns := ns? | x
  pushScope
  activateScoped ns
  try x finally popScope

/-- The commands of a text. -/
def parseAll (src : String) : CommandElabM (Array Syntax) := do
  let ctx := Parser.mkInputContext src "<I25>"
  let mut state : Parser.ModuleParserState := {}
  let mut out := #[]
  while true do
    let scope := (← get).scopes.head!
    let pm := { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace
                openDecls := scope.openDecls }
    let (cmd, next, log) := Parser.parseCommand ctx pm state {}
    if log.hasErrors then throwError "{← log.toList.mapM (·.toString)}\n{src}"
    if Parser.isTerminalCommand cmd then break
    out := out.push cmd
    state := next
  return out

/-- What can be seen of a run. The constants are given with kind, type, value and axioms; the value of a theorem, its
proof, is left out. The outcomes are, for every declaration that has any, how the attempts at each proof went and where each
binder comes from. -/
structure Seen where
  constants : List (Name × String × Expr × Option Expr × List Name)
  recorded : List Name
  outcomes : List (Name × List String × Option OriginRecord)
  messages : List String
  deriving BEq

/-- Where the programs are declared. -/
def here : Name := `Cleap.Tests.I25Binding

/-- A text without the numbers of its locals, and with one space at each break: where a line ends depends on the
numbers. -/
def spaced (s : String) : String :=
  " ".intercalate ((((unnumbered s).replace "\\n" " ").replace "\n" " ").splitOn " " |>.filter (· != ""))

/-- The records of the six proofs of one declaration. -/
def outcomesOf (env : Environment) (n : Name) : List String :=
  let get {α : Type} [Repr α] (ext : MapExt α) : String :=
    match (ext.getState env).find? n with
    | some r => spaced ((repr r).pretty 1000000)
    | none => "none"
  [get monoRecordExt, get goodRecordExt, get typedRecordExt, get legalRecordExt, get keysFormExt,
    get altsExt, get noAltsExt]

/-- What a run has left, compared with the environment before it. -/
def seen (before : Environment) (proofs : Bool) : CommandElabM Seen := do
  let env ← getEnv
  let added := (env.constants.map₂.foldl (init := []) fun acc n c =>
    if before.contains n then acc else (n, c) :: acc).toArray.qsort fun a b => a.1.lt b.1
  let constants ← added.toList.mapM fun (n, c) => do
    let value? := if kindOf c == "theorem" && !proofs then none else valueOrProof? c
    return (n, kindOf c, c.type, value?, ((← liftCoreM (collectAxioms n)).qsort Name.lt).toList)
  let recordedIn (e : Environment) := (generatedProofExt.getState e).toList
  let keys := added.toList.map (·.1)
  return {
    constants
    recorded := (recordedIn env).drop (recordedIn before).length
    outcomes := keys.filterMap fun n =>
      let o := outcomesOf env n
      let r? := originsOf? env n
      if o.all (· == "none") && r?.isNone then none else some (n, o, r?)
    messages := ← (← get).messages.toList.mapM fun m => spaced <$> m.data.toString }

/-- Runs a text of commands one way, reads what is left and what was counted, and undoes it.
`proofs`: also the terms of the proofs. -/
def observe (a : Arm) (src : String) (proofs : Bool := false) : CommandElabM (Seen × Visits) := do
  let messages ← modifyGet fun s => (s.messages, { s with messages := {} })
  try
    restoringEnv do
      let before ← getEnv
      visitsRef.set {}
      a.run do for c in ← parseAll src do elabCommand c
      -- `Meta` agrees with the kernel on each proof (the generators ask the kernel alone).
      if a == .trial then
        for n in ((generatedProofExt.getState (← getEnv)).toList.drop (generatedProofExt.getState before).size) do
          let c ← getConstInfo n
          if let some v := valueOrProof? c then liftTermElabM do
            Meta.check v
            unless ← isDefEq (← inferType v) c.type do throwError "{n}: another statement"
      return (← seen before proofs, ← visitsRef.get)
  finally modify fun s => { s with messages }

/-- What differs between two runs, for a message. -/
def Seen.diff (a b : Seen) : String :=
  let only {α : Type} [BEq α] (f : α → String) (xs ys : List α) := (xs.filter (!ys.contains ·)).map f
  let part {α : Type} [BEq α] (what : String) (f : α → String) (xs ys : List α) :=
    if xs == ys then "" else s!"{what}: {only f xs ys} / {only f ys xs}\n"
  part "constants" (fun c => s!"{c.1} {c.2.2.2.2}") a.constants b.constants ++
    part "recorded" toString a.recorded b.recorded ++
    part "outcomes" (fun o => s!"{o.1} {o.2.1}") a.outcomes b.outcomes ++
    part "messages" id a.messages b.messages

/-- The proofs that the records of `outcomesOf` are about, in their order. -/
def recordOf : List String := ["mono", "good", "typed", "legal", "keys", "alts", "alts"]

/-- Whether a declaration is one of the generated proofs of the kind `proof`: by its last part, `q.L.good`, `q.keyCons`,
`q.G_good_all`. -/
def isOfKind (proof : String) (n : Name) : Bool :=
  match n with
  | .str _ last => last == proof || last == s!"{proof}_all" || last.endsWith s!"_{proof}_all" ||
      (proof == "keys" && last == "keyCons")
  | _ => false

/-- The kinds of proof that `t` has and `p` hasn't, if that is the only difference. `none` if there is another one: a
constant missing or not the same, a new one that isn't such a proof, a reason that differs for a proof that neither
has, an origin, a message. -/
def onlyMore (p t : Seen) : Option (List String) := do
  let new := t.constants.filter (!p.constants.contains ·)
  let kinds := recordOf.eraseDups.filter fun k => new.any (isOfKind k ·.1)
  guard (t.constants.filter (!new.contains ·) == p.constants && t.messages == p.messages)
  guard (new.all fun (n, kind, _) => kind == "theorem" && kinds.any (isOfKind · n))
  guard (t.recorded.filter (fun n => !new.any (·.1 == n)) == p.recorded)
  let old := t.outcomes.filter fun o => !new.any (·.1 == o.1)
  guard (old.map (·.1) == p.outcomes.map (·.1) && old.map (·.2.2) == p.outcomes.map (·.2.2))
  for (x, y) in old.zip p.outcomes do
    for (k, r, r') in recordOf.zip (x.2.1.zip y.2.1) do guard (r == r' || kinds.contains k)
  return kinds

/-- **The trial leaves what the generator leaves**, but for the proofs' terms and for proofs that the generator doesn't
find. Returns the kinds of those. -/
def compare (src : String) : CommandElabM (List String × Seen × Visits) := do
  let (p, _) ← observe .production src
  let (t, v) ← observe .trial src
  let some more := onlyMore p t | throwError "the trial leaves another state:\n{p.diff t}\n{src}"
  unless more.isEmpty == (p == t) do throwError "a difference that isn't named:\n{p.diff t}\n{src}"
  return (more, t, v)

/-! ## The programs

Capture, shadowing, unused bindings; closures; the three controls of question Q16 with their answers; the shapes on which key
consistency depends. `coin` and `add` are those of `Cleap/Tests/Sharing.lean`. A call of `coin` has no typing or
legality proof in production, so those walks fail there and here, for the same reason. -/

/-- A name for the test, and the text. Each declares `q`. -/
def programs : List (String × String) := [
  ("chain", "@[logic] def q : Bool := let x := (false <|> true); let y := (x <|> x); (y <|> y)"),
  ("capture", "@[logic] def q (a : N) : N := let f := fun x => add a x; let a := coin; add (f a) (f a)"),
  ("shadowing", "@[logic] def q : N := let x := coin; let x := add x x; let x := add x x; add x x"),
  ("unused", "@[logic] def q : N := let _x := coin; let _y : N := failed; N.zero"),
  ("unused by the next", "@[logic] def q : N := let x := coin; let _y := add x x; x"),
  ("one call, read four times", "@[logic] def q : N := let x := coin; add (add x x) (add x x)"),
  ("two calls", "@[logic] def q : N := let x := coin; let y := coin; add (add x x) (add y y)"),
  ("redex", "@[logic] def q : N := (fun x => add x x) coin"),
  ("closure", "@[logic] def q : N × N := let f := add coin; (f .zero, f .zero)"),
  ("closure over a value",
    "@[logic] def q : N × N := let c := coin; let f := fun x => add c x; (f .zero, f .zero)"),
  ("closure with a call",
    "@[logic] def q : N × N := let f := fun x => add coin x; (f .zero, f .zero)"),
  ("nested", "@[logic] def q : N := let x := (let y := coin; add y y); add x x"),
  ("under a choice", "@[logic] def q : N := let x := coin; (let y := add x x; add y y) <|> x"),
  ("below two choices", "@[logic] def q : N := let x : N := (.zero <|> .succ .zero); x <|> (x <|> .zero)"),
  ("pair", "@[logic] def q : N × N := let p := (coin, coin); (p.1, add p.1 p.2)"),
  ("pair read in an alternative", "@[logic] def q : N × N := let p : N × N := free
  let z : N := N.zero <|> (atom!(p.1 ≤ p.2) &> N.zero)
  atom!(p.1 ≤ p.2) &> (z, z)"),
  ("call in each alternative", "@[logic] def q : N → N → N
  | .zero, y => y
  | .succ x, y => let r := q x y; .succ r <|> .succ (.succ r)"),
  ("unknown", "@[logic] def q : N := let x : N := free; let y := add x x; add y y"),
  ("unknown pair", "@[logic] def q : N := let p : N × N := free; add p.1 p.2"),
  ("two types",
    "@[logic] def q : (N × N) × (Bool × Bool) := let x := coin; let y := x; let x := (false <|> true); ((y, y), (x, x))"),
  ("function argument", "@[logic] def q (f : N → N) (x : N) : N := let y := f x; f (add y y)"),
  ("alternatives", "@[logic] def q (x : N) : N := let c := coin; match x with
  | .zero => add c c
  | .succ k => let d := add c k; add d d"),
  ("guard", "@[logic] def q : N := let x : N := free; let c := atom!(x ≤ 1); c &> c &> x"),
  ("guard in a guard", "@[logic] def q : N := let x : N := free; let y : N := free
  let c := atom!(x ≤ 1) &> atom!(y ≤ x)
  c &> c &> y"),
  ("one text, two guards",
    "@[logic] def q : N := let x : N := free; let c := atom!(x ≤ 1); let d := atom!(x ≤ 1); c &> d &> x"),
  ("guard, fixed frame",
    "@[logic] def q (f : N → N) (x : N) : N := let y : N := atom!(1 ≤ x) &> x; f (add y y)"),
  ("guard on a call",
    "@[logic] def q : N := let c := coin; let z := (atom!(c ≤ 0) &> N.zero); let w := (z <|> z); w <|> w"),
  ("viaRedex", "@[logic] def q : N → N
  | .zero => coin
  | .succ k => (fun r => add r r) (q k)
#guard answersAre (q.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2]"),
  ("viaLet", "@[logic] def q : N → N
  | .zero => coin
  | .succ k => let r := q k; add r r
#guard answersAre (q.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 2]"),
  ("twoCalls", "@[logic] def q : N → N
  | .zero => coin
  | .succ k => (fun r s => add r s) (q k) (q k)
#guard answersAre (q.L 4 [] (Cleap.Lifted.embed (n 1))) [n 0, n 1, n 1, n 2]")]

/-- The comparison of each program, and what the trial's walks did. -/
def table : CommandElabM String := do
  let mut lines := #[]
  for (name, src) in programs do
    let (c, t, v) ← compare src
    unless t.messages.isEmpty do throwError "{name}: {t.messages}"
    let verdict := if c.isEmpty then "same" else s!"same, and {", ".intercalate c}"
    lines := lines.push <| s!"{name}: {verdict}; {v.goals} goals, {v.shared} + {v.framed} shared, {v.reused} reused, " ++
      s!"{v.once + v.named} substituted, {v.copied} copied, {v.returned} of {v.walks} walks failed"
  return "\n".intercalate lines.toList

/--
info: chain: same; 83 goals, 12 + 0 shared, 12 reused, 0 substituted, 0 copied, 0 of 6 walks failed
capture: same; 55 goals, 8 + 0 shared, 19 reused, 0 substituted, 0 copied, 4 of 6 walks failed
shadowing: same; 53 goals, 8 + 1 shared, 16 reused, 0 substituted, 0 copied, 3 of 6 walks failed
unused: same; 0 goals, 0 + 0 shared, 0 reused, 0 substituted, 0 copied, 0 of 0 walks failed
unused by the next: same; 14 goals, 0 + 0 shared, 1 reused, 6 substituted, 0 copied, 3 of 6 walks failed
one call, read four times: same; 41 goals, 2 + 1 shared, 12 reused, 0 substituted, 0 copied, 3 of 6 walks failed
two calls: same; 52 goals, 4 + 2 shared, 13 reused, 0 substituted, 0 copied, 3 of 6 walks failed
redex: same; 27 goals, 2 + 1 shared, 6 reused, 0 substituted, 0 copied, 3 of 6 walks failed
closure: same; 57 goals, 2 + 0 shared, 8 reused, 8 substituted, 2 copied, 2 of 4 walks failed
closure over a value: same; 53 goals, 2 + 0 shared, 8 reused, 4 substituted, 2 copied, 2 of 4 walks failed
closure with a call: same; 40 goals, 2 + 0 shared, 8 reused, 0 substituted, 2 copied, 2 of 4 walks failed
nested: same; 54 goals, 4 + 2 shared, 11 reused, 0 substituted, 0 copied, 3 of 6 walks failed
under a choice: same, and keys; 47 goals, 5 + 1 shared, 10 reused, 0 substituted, 0 copied, 3 of 6 walks failed
below two choices: same; 77 goals, 6 + 0 shared, 6 reused, 0 substituted, 0 copied, 0 of 6 walks failed
pair: same, and keys; 57 goals, 2 + 1 shared, 9 reused, 0 substituted, 0 copied, 3 of 6 walks failed
pair read in an alternative: same; 257 goals, 5 + 1 shared, 12 reused, 6 substituted, 0 copied, 0 of 6 walks failed
call in each alternative: same, and good, legal; 78 goals, 5 + 1 shared, 30 reused, 0 substituted, 0 copied, 1 of 6 walks failed
unknown: same; 58 goals, 6 + 0 shared, 12 reused, 6 substituted, 0 copied, 0 of 6 walks failed
unknown pair: same; 37 goals, 0 + 0 shared, 1 reused, 6 substituted, 0 copied, 0 of 6 walks failed
two types: same; 6 goals, 0 + 0 shared, 0 reused, 2 substituted, 0 copied, 2 of 2 walks failed
function argument: same; 45 goals, 5 + 0 shared, 27 reused, 0 substituted, 0 copied, 1 of 6 walks failed
alternatives: same; 57 goals, 5 + 1 shared, 16 reused, 0 substituted, 0 copied, 3 of 6 walks failed
guard: same; 125 goals, 5 + 1 shared, 12 reused, 6 substituted, 0 copied, 0 of 6 walks failed
guard in a guard: same; 218 goals, 5 + 1 shared, 13 reused, 12 substituted, 0 copied, 0 of 6 walks failed
one text, two guards: same; 143 goals, 0 + 0 shared, 2 reused, 18 substituted, 0 copied, 0 of 6 walks failed
guard, fixed frame: same; 90 goals, 5 + 0 shared, 27 reused, 0 substituted, 0 copied, 1 of 6 walks failed
guard on a call: same; 104 goals, 5 + 1 shared, 6 reused, 6 substituted, 0 copied, 3 of 6 walks failed
viaRedex: same; 27 goals, 2 + 1 shared, 13 reused, 0 substituted, 0 copied, 0 of 3 walks failed
viaLet: same; 27 goals, 2 + 1 shared, 13 reused, 0 substituted, 0 copied, 0 of 3 walks failed
twoCalls: same; 29 goals, 0 + 0 shared, 13 reused, 6 substituted, 0 copied, 1 of 3 walks failed
-/
#guard_msgs in
run_cmd logInfo (← table)

/-! ## The work grows with the program -/

/-- `let x1 := (false <|> true); let x2 := (x1 <|> x1); …`, with `k` bindings. -/
def chain (k : Nat) : String :=
  (List.range (k - 1)).foldl (init := "@[logic] def q : Bool := let x1 := (false <|> true); ")
    (fun s i => s ++ s!"let x{i + 2} := (x{i + 1} <|> x{i + 1}); ") ++ s!"x{k}"

-- **29 goals more for each binding, where the generator's walk doubles.** The counted walk is a copy of the
-- generator's: it leaves the same proofs, term for term.
/--
info: 2 bindings: 57 goals, and 60 with a lemma for each
3 bindings: 125 goals, and 89 with a lemma for each
4 bindings: 261 goals, and 118 with a lemma for each
5 bindings: 533 goals, and 147 with a lemma for each
6 bindings: 1077 goals, and 176 with a lemma for each
-/
#guard_msgs in
run_cmd do
  let mut lines := #[]
  for k in [2, 3, 4, 5, 6] do
    let (p, _) ← observe .production (chain k) (proofs := true)
    let (c, counted) ← observe .counted (chain k) (proofs := true)
    unless p == c do throwError "{k}: the counted walk isn't the generator's\n{p.diff c}"
    let (_, trial) ← observe .trial (chain k)
    lines := lines.push s!"{k} bindings: {counted.goals} goals, and {trial.goals} with a lemma for each"
  logInfo ("\n".intercalate lines.toList)

/-! ## Failure and retry -/

/-- A program of the list. -/
def program (name : String) : CommandElabM String := do
  let some src := programs.lookup name | throwError "no program {name}"
  return src

/-- A text under a test option of `Cleap/Meta/Atomic.lean`. -/
def failing (option src : String) : String := s!"set_option cleap.test.{option} in\n{src}"

-- One proof fails after its work, or the whole command does. The same is left as by the generator, and it isn't what a
-- clean run leaves.
run_cmd do
  let one (proof : String) := s!"injectFailureAt \"{here ++ `q.L}.{proof}\""
  for src in [← program "chain", ← program "guard"] do
    let (clean, _) ← observe .trial src
    for option in [one "mono", one "good", one "typed", one "legal", "injectAt \"keys\"", "injectFailure true"] do
      let (c, t, _) ← compare (failing option src)
      unless c.isEmpty do throwError "{option}: {c}"
      if t == clean then throwError "{option}: nothing failed"

-- **A failed command, then the same command again**: what a clean run leaves, and the message of the failure.
run_cmd do
  let src ← program "chain"
  let (c, t, retried) ← compare (failing "injectFailure true" src ++ "\n" ++ src)
  let (clean, v) ← observe .trial src
  unless c.isEmpty && t.messages.length == 1 && { t with messages := [] } == clean do throwError "{clean.diff t}"
  -- Nothing is remembered from the failed run: the second does all the work again.
  unless retried.goals == 2 * v.goals do throwError "{retried.goals} goals, and {v.goals} in one run"

-- **A fault that the trial doesn't meet.** The generator reaches this point only when its first attempt at the keys has
-- failed, and the trial's first attempt succeeds. The report says so.
run_cmd do
  let (c, _, _) ← compare (failing "injectAt \"keysSides\"" (← program "guard"))
  unless c == ["keys"] do throwError "{c}"

/-! ## A value that isn't determined yet is copied -/

open KicsLean (Supply) in
run_cmd liftTermElabM do
  let lemmas ← (altsLemmaIdents (← getEnv)).mapM fun (l : Ident) => do
    let e ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverload l)
    candOf .alts e (← inferType e)
  let goal (v : Term) : TermElabM Expr := do
    let e ← Term.elabTerm (← `(KicsLean.AltShape.AW 2
      (have x : N.L := $v; Cleap.choice2 (Supply.idAt 0 .root) (fun _ => x) (fun _ => x)))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let known ← `((Cleap.choice2 (Supply.idAt 1 .root) (fun _ => .zero) (fun _ => .zero) : N.L))
  -- Whether the goal is closed, lemmas, copies.
  for (v, expected) in [(known, (true, 1, 0)), (← `(?v), (false, 0, 1))] do
    let g ← mkFreshExprMVar (← goal v)
    visitsRef.set {}
    let closed ← walk true .alts lemmas 400 g.mvarId!
    let c ← visitsRef.get
    unless (closed, c.shared, c.copied) == expected do throwError "{v}: {closed}, {c.shared} shared, {c.copied} copied"

end Cleap.Tests.I25Binding
