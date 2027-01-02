/-!
# Step M224: the stages of a refusal, in Lean's own process

`run.sh` puts this after step M176's `Runs.lean`, whose queries and written evidence it uses. `PROTOCOL.md` says what is measured. One process runs one way, once for each case:

* `whole`: one command from its text to its words, without a clock inside. The public command for `now` and `again`, step M224's private one for `quick`.
* `stages`: the same, with the clock between the stages.

`M224_MODE=pieces` takes the reason apart instead, `same` compares what the ways say, and `text` writes the evidence for `editor.py`.
-/

namespace M224Stages

open M176Runs M224Reason

/-! ## The cases -/

/-- Where the evidence is wrong: nowhere, or one constant raised by one. -/
def faults (D : Derivation) : List (String × Derivation) :=
  let n := D.lines.length
  [("right", D), ("first", raised 0 D), ("middle", raised (n / 2) D), ("last", raised (n - 1) D)]

/-- Step M216's two layouts: one line of text, or one for each line of evidence. -/
def layouts : List (String × (String → String)) := [("one", id), ("lines", (·.replace "⟩, ⟨" "⟩,\n⟨"))]

def source (cmd ev : String) : String := s!"{cmd} asked.ans by {ev} as t"

/-- The ways: the command, and how the reason is read in the copy with a clock. -/
def ways : List (String × String × Reader) :=
  [("now", "#logic_neg_confirm", M19Confirm.readReason), ("again", "#logic_neg_confirm", M19Confirm.readReason), ("quick", "#m224_confirm", quickReason)]

/-! ## The two measurements -/

/-- The words of all messages. -/
def display : CommandElabM (List String) := do (← get).messages.toList.mapM (·.data.toString)

/-- The state is put back, with no messages to start with. -/
def fresh {α : Type} (x : CommandElabM α) : CommandElabM α := do
  let s ← get
  modify fun s => { s with messages := {} }
  let y ← withScope (fun s => { s with opts := Elab.async.set s.opts false }) x
  set s
  return y

/-- From the text to the words, in microseconds. -/
def whole (src cmd : String) : CommandElabM (List String × Nat) := fresh do
  let (said, us) ← timed do
    elabCommand (← parse src)
    display
  return (said.map (·.replace cmd "#"), us)

/-- The same with a clock between the stages, and the sum of all. What is between the last stage that is named and the end of the command is `end`. -/
def stages (src cmd : String) (read : Reader) : CommandElabM (List String × List (String × Nat)) := fresh do
  let start ← IO.monoNanosNow
  let stx ← parse src
  let at_ ← IO.mkRef #[("syntax", ← IO.monoNanosNow)]
  let done (p : Part) : BaseIO Unit := do
    let t ← IO.monoNanosNow
    at_.modify (·.push ((reprStr p).splitOn "." |>.getLast!, t))
  try GraphGen.atomically (runWith (.mkSimple cmd) read ⟨stx[1]⟩ ⟨stx[2][1]⟩ stx[4].getId done)
  catch e => logException e
  at_.modify (·.push ("end", 0))
  let ended ← IO.monoNanosNow
  let said ← display
  let shown ← IO.monoNanosNow
  let marks := (← at_.get).pop ++ #[("end", ended), ("display", shown)]
  let mut before := start
  let mut out := #[]
  for (name, t) in marks do
    out := out.push (name, (t - before) / 1000)
    before := t
  return (said.map (·.replace cmd "#"), out.toList ++ [("sum", (shown - start) / 1000)])

/-! ## The reason, taken apart -/

/-- Today's reading and the quick one, piece by piece. -/
def pieces (put : String → Nat → CommandElabM Unit) (ev : String) : CommandElabM Unit := fresh do
  let stx ← parse (source "#logic_neg_confirm" ev)
  liftTermElabM do
    let time {α : Type} (name : String) (x : MetaM α) : TermElabM α := do
      let t ← IO.monoNanosNow
      let y ← x
      let t' ← IO.monoNanosNow
      liftM (m := CoreM) (liftCommandElabM (put name ((t' - t) / 1000)))
      return y
    let r ← M19Confirm.readAsked ⟨stx[1]⟩
    let w ← M176Written.elabEvidence ⟨stx[2][1]⟩
    let some e ← time "now: the refusal as a term" (M107Read.flatten r.tbl r.ρ r.body (r.point?.map (·.1)) w) | throwError "not flat"
    let o ← time "now: the lines, worked out by reduction" (withTransparency .all (whnf e))
    discard <| time "now: all of the reason from its reduced form" (M19Confirm.readRefusal o)
    let some (_, D) ← time "quick: the evidence's head" (M107Read.readDerivation none w) | throwError "no derivation"
    let some D ← time "quick: the lines as data" (dataOf D) | throwError "no data"
    let some ns ← time "quick: the public numbers" (M107Read.readNums NegTableGen.readDepth r.ρ) | throwError "no numbers"
    let some (n, rows) ← time "quick: the request's rows" (do NegFind.read? (Nat × List LeastPoint.Con) (← mkAppM ``LeastPoint.system #[← mkAppM ``M107Read.at_ #[toExpr ns], mkRawNatLit 0, r.body])) | throwError "no rows"
    let bad ← time "quick: the check, compiled" (checked n rows D)
    discard <| time "quick: all" (quick? r w)
    unless bad.isSome == !(ev == "") do throwError "nothing is wrong"
where
  @[noinline] checked (n : Nat) (rows : List LeastPoint.Con) (D : Derivation) : MetaM (Option Refused) := return check n rows D

/-! ## The runs -/

elab "#m224_measured" : command => do
  let some mode ← IO.getEnv "M224_MODE" | return
  let names := ((← IO.getEnv "M224_NAMES").getD "").splitOn " "
  let round := ((← IO.getEnv "M224_ROUND").getD "0").toNat!
  let h ← IO.FS.Handle.mk (← env "M224_OUT") .append
  for line in ← IO.FS.lines (← env "M224_FILE") do
    let x ← ofExcept (Asked.read line)
    unless names.contains x.name do continue
    let s ← get
    modify fun s => { s with scopes := s.scopes.map fun c => { c with opts := unlimited c.opts } }
    declare x
    let cases := (layouts.map fun (l, f) => (faults x.D).map fun (fault, D) => (l, fault, f (withZeros D))).flatten
    let put (l fault what : String) (us : Nat) : CommandElabM Unit := h.putStrLn s!"{x.name}\t{l}\t{fault}\t{what}\t{us}"
    match mode with
    | "text" => for (l, fault, ev) in cases do h.putStrLn s!"{x.name}\t{l}\t{fault}\t{ev.replace "\n" "\\n"}"
    | "pieces" => for (l, fault, ev) in cases do if l == "one" && fault != "right" then pieces (put l fault) ev
    | "same" =>
      -- Every way, and the copy with a clock, have to say the same words.
      for (l, fault, ev) in cases do
        let mut all := #[]
        for (_, cmd, read) in ways do
          all := (all.push (← whole (source cmd ev) cmd).1).push (← stages (source "#logic_neg_confirm" ev) cmd read).1
        unless all.all (· == all[0]!) && all[0]! != [] do throwError "{x.name}, {l}, {fault}: {all}"
        h.putStrLn s!"{x.name}\t{l}\t{fault}\t{(all[0]!.map (·.take 300)).toString.replace "\n" "\\n"}"
    | way =>
      let some (_, cmd, read) := ways.find? (·.1 == way) | throwError "no such mode: {mode}"
      for (l, fault, ev) in turned cases round do
        let one : CommandElabM Unit := do put l fault "whole" (← whole (source cmd ev) cmd).2
        let apart : CommandElabM Unit := do for (stage, us) in (← stages (source "#logic_neg_confirm" ev) cmd read).2 do put l fault stage us
        if round % 2 == 0 then do one; apart else do apart; one
        h.flush
    set s

end M224Stages

open M224Stages
#m224_measured
