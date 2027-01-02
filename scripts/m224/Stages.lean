/-!
# Step M224: the stages of a refusal, in Lean's own process

`run.sh` puts this after step M176's `Runs.lean`, whose queries and written evidence it uses. `PROTOCOL.md` says what is measured. One process runs one way, once for each case:

* `whole`: one command from its text to its words, without a clock inside. The command as it was until step M224A for `now` and `again`, the public one for `quick`.
* `stages`: the same, with the clock between the stages.

Both run under Lean's ordinary limits.

`M224_MODE=pieces` takes the reason apart instead, `same` compares what the ways say, and `text` writes the evidence for `editor.py`.
-/

namespace M224Stages

open M176Runs M224Reason M224Data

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
  [("now", "#m224_before", M19Confirm.readReason), ("again", "#m224_before", M19Confirm.readReason), ("quick", "#logic_neg_confirm", M19Confirm.rejectedReason)]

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
  let done (p : M224Reason.Part) : BaseIO Unit := do
    let t ← IO.monoNanosNow
    at_.modify (·.push ((reprStr p).splitOn "." |>.getLast!, t))
  try GraphGen.atomically (M224Reason.runWith (.mkSimple cmd) read ⟨stx[1]⟩ ⟨stx[2][1]⟩ stx[4].getId done)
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
    let some (_, D) ← time "quick: the evidence's head" (M107Read.readDerivation none w) | throwError "no derivation"
    let some D ← time "quick: the lines as data" (dataOf D) | throwError "no data"
    let some roots ← time "quick: the table's entries" (do NegTableGen.readList NegTableGen.readRoot NegTableGen.readDepth (← mkAppM ``NegTable.Table.names #[r.tbl])) | throwError "no table"
    unless roots.contains M107Read.About.guards.root do throwError "no entry"
    let some ns ← time "quick: the public numbers" (M107Read.readNums NegTableGen.readDepth r.ρ) | throwError "no numbers"
    let some ⟨_, _, e⟩ ← time "quick: the query as data" (bodyOf r.body) | throwError "no body"
    let why ← time "quick: the check, compiled" (checked ns e D)
    let some e ← time "now: the refusal as a term" (M107Read.flatten r.tbl r.ρ r.body (r.point?.map (·.1)) w) | throwError "not flat"
    let o ← time "now: the lines, worked out by reduction" (withTransparency .all (whnf e))
    discard <| time "now: all of the reason from its reduced form" (M19Confirm.readRefusal o)
    let some why := why | throwError "nothing is wrong"
    unless (← M19Confirm.readRefusal o).map (·.text) == some why.text do throwError "another reason: {why.text}"
where
  @[noinline] checked {Γ : Ctx} {a : Ty} (ns : List Nat) (e : Cleap.Source.Tm Γ a) (D : Derivation) : MetaM (Option M19Cert.Refusal) := return refusalOf ns e D .guards

/-! ## The runs -/

elab "#m224_measured" : command => do
  let some mode ← IO.getEnv "M224_MODE" | return
  let names := ((← IO.getEnv "M224_NAMES").getD "").splitOn " "
  let wanted := ((← IO.getEnv "M224_LAYOUTS").getD "one lines").splitOn " "
  let faulty := ((← IO.getEnv "M224_FAULTS").getD "right first middle last").splitOn " "
  let round := ((← IO.getEnv "M224_ROUND").getD "0").toNat!
  let h ← IO.FS.Handle.mk (← env "M224_OUT") .append
  for line in ← IO.FS.lines (← env "M224_FILE") do
    let x ← ofExcept (Asked.read line)
    unless names.contains x.name do continue
    let s ← get
    let free {α : Type} : CommandElabM α → CommandElabM α := withScope fun s => { s with opts := unlimited s.opts }
    free (declare x)
    let cases := ((layouts.filter (wanted.contains ·.1)).map fun (l, f) => ((faults x.D).filter (faulty.contains ·.1)).map fun (fault, D) => (l, fault, f (withZeros D))).flatten
    let put (l fault what : String) (us : Nat) : CommandElabM Unit := h.putStrLn s!"{x.name}\t{l}\t{fault}\t{what}\t{us}"
    match mode with
    | "text" => for (l, fault, ev) in cases do h.putStrLn s!"{x.name}\t{l}\t{fault}\t{ev.replace "\n" "\\n"}"
    | "pieces" => for (l, fault, ev) in cases do if l == "one" && fault != "right" then free (pieces (put l fault) ev)
    | "same" =>
      -- Both commands, and the copies with a clock, have to say the same words without a limit.
      for (l, fault, ev) in cases do
        let mut all := #[]
        -- No falling back here: the reason has to come from the data.
        let data : Reader := fun r w => do
          let some why ← M224Data.quick? r.tbl r.ρ r.body (r.point?.map (·.1)) w | throwError "not from data"
          return .ok (some why)
        for (_, cmd, read) in ways.take 1 ++ [("", "#logic_neg_confirm", data)] do
          all := (all.push (← free (whole (source cmd ev) cmd)).1).push (← free (stages (source "#logic_neg_confirm" ev) cmd read)).1
        unless all.all (· == all[0]!) && all[0]! != [] do throwError "{x.name}, {l}, {fault}: {all}"
        h.putStrLn s!"{x.name}\t{l}\t{fault}\t{(all[0]!.map (·.take 300)).toString.replace "\n" "\\n"}"
    | way =>
      let some (_, cmd, read) := ways.find? (·.1 == way) | throwError "no such mode: {mode}"
      for (l, fault, ev) in turned cases round do
        let one : CommandElabM (List String) := do
          let (said, us) ← whole (source cmd ev) cmd
          put l fault "whole" us
          return said
        let apart : CommandElabM (List String) := do
          let (said, took) ← stages (source "#logic_neg_confirm" ev) cmd read
          for (stage, us) in took do put l fault stage us
          return said
        let early? ← if round % 2 == 0 then some <$> one else pure none
        let b ← apart
        let a ← early?.getDM one
        unless a == b do throwError "{x.name}, {l}, {fault}: {a}\nand with the clock\n{b}"
        -- The words, without the theorem's evidence. `tables.py` compares them between the ways.
        h.putStrLn s!"{x.name}\t{l}\t{fault}\tsaid\t{(toString (a.map fun t => (t.splitOn "\nevidence: ").head!)).replace "\n" "\\n"}"
        h.flush
    set s

/-- For an editor: declares the request of this name in `M195_FILE`, as in step M195. -/
elab "#asked " name:str : command => do
  for line in ← IO.FS.lines (← env "M195_FILE") do
    let x ← ofExcept (Asked.read line)
    if x.name == name.getString then
      withScope (fun s => { s with opts := unlimited s.opts }) do declare x
      return
  throwError "no such request"

end M224Stages

open M224Stages
#m224_measured
