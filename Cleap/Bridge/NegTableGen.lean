import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTable
import Cleap.Meta.NegClaim

/-!
# Cleap.Bridge.NegTableGen: `#logic_neg_table`, a declared rule table and the reply of a query (step R1)

doc/TASK-R1.md R1.2, R1.3, R1.6, P3, P4, P5, P11; Fable's ruling 1 on R1 (items 1, 2, 5). One
command instantiates the generic layer (`Cleap.Bridge.NegTable`) at a query on the public-pair route
of step G4 (run `#logic_graph q public p` first):

```
#logic_neg_table q rules [guardAtom, guardProjAtom]
#logic_neg_table q rules [guardAtom] checker (f) sound (h) [exact (h')]
```

It emits `q.negChecker` (the library's exact checker, or the supplied one: elaborating `h` against
the *indexed* soundness statement is the only gate), `q.negQuery`, `q.negTable`, `q.negSpec` (the
specification derived from the table), `q.negRules`, `q.negRun`, the claims `q.negSound` and
`q.negCoversRules` (registered against `q.negSpec`, about `q.negRun`: P4), and `q.reply`, the reply
to a request from one run's report (P5). Refutation completeness is not registered: it is not
proved for an open table.

Refused, by name: a rule name the library does not have, a name twice, a second table for the query
(any of the names exists), a query off the pair route, and a supplied checker whose soundness does
not elaborate. For the last, the checker is evaluated on the library's sample of each rule
(`Cleap.Bridge.NegTable.sample`, by kernel reduction) and every sample where it returns another
rule's name is reported, naming both labels (T1).
-/

namespace Cleap.Bridge.NegTableGen

open Lean Meta Elab
open Cleap.Bridge.GraphGen (refuseG addGenDefT addGenClaim atomically)

/-- The command's name in its messages. -/
def tableCmd : Name := .mkSimple "#logic_neg_table"

/-- The rule names of the library, in order. -/
def libNames : List (String × Name) :=
  [("guardAtom", ``Cleap.Bridge.NEG4Absence.AbsName.guardAtom),
   ("guardProjAtom", ``Cleap.Bridge.NEG4Absence.AbsName.guardProjAtom)]

/-- The names the command emits for the query `q`. -/
def tableNames (q : Name) : List Name :=
  [`negChecker, `negQuery, `negTable, `negSpec, `negRules, `negRun, `negSound, `negCoversRules,
    `reply].map (q ++ ·)

/-- The rule name a supplied checker returns on the library's sample of the rule `nC`, by
reduction (`none` when it returns nothing or does not reduce to a name). -/
def nameOnSample (f : Term) (nC : Name) : TermElabM (Option String) := do
  try
    let e ← Term.withoutErrToSorry do
      let e ← Term.elabTermEnsuringType (← `(($f (Cleap.Bridge.NegTable.sample $(mkCIdent nC)).ρ
          (Cleap.Bridge.NegTable.sample $(mkCIdent nC)).e : Option Cleap.Bridge.NEG4Absence.AbsName)))
        (← Term.elabType (← `(Option Cleap.Bridge.NEG4Absence.AbsName)))
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let r ← withTransparency .all (whnf e)
    unless r.isAppOfArity ``Option.some 2 do return none
    let c ← withTransparency .all (whnf r.appArg!)
    return (libNames.find? fun (_, k) => c.isConstOf k).map (·.1)
  catch _ => return none

/-- **The diagnostic of a mislabelled checker** (T1): on the library's sample of each rule, the name
the supplied checker returns, where it is another rule's. -/
def mislabels (f : Term) : TermElabM (List (String × String)) := do
  let mut out := []
  for (n, nC) in libNames do
    if let some m ← nameOnSample f nC then
      if m != n then out := out ++ [(n, m)]
  return out

/-- The checker the command emits: the library's, or a supplied one with its proofs. -/
def checkerTerm (sup? : Option (Term × Term × Option Term)) : TermElabM (Term × String) := do
  match sup? with
  | none => return (← `(Cleap.Bridge.NegTable.libChecker), "the library's checker `absRule?` (exact)")
  | some (f, h, hx?) =>
    let soundStmt ← `(∀ {Γ : Cleap.Source.Ctx} {a : Cleap.Source.Ty} {ρ : Cleap.Source.Env Γ}
      {e : Cleap.Source.Tm Γ a} {n : Cleap.Bridge.NEG4Absence.AbsName},
      ($f ρ e : Option Cleap.Bridge.NEG4Absence.AbsName) = some n →
        Cleap.Bridge.NEG4Absence.AbsRuleN n ρ e)
    let ok ← do
      try
        let ty ← Term.withoutErrToSorry do
          let t ← Term.elabType soundStmt
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars t
        let v ← Term.withoutErrToSorry do
          let v ← Term.elabTermEnsuringType h ty
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars v
        pure <| if v.hasSyntheticSorry || v.hasMVar then some m!"the proof is incomplete" else none
      catch e => pure <| some e.toMessageData
    if let some why := ok then
      let bad ← mislabels f
      let diag := if bad.isEmpty then m!"" else
        m!"\nthe checker returns another rule's name on the library's sample of a rule: " ++
          m!"{", ".intercalate (bad.map fun (n, m) => s!"`{m}` on the sample of `{n}`")} \
          (P1: a name is certified only from a proof of the rule of that name)"
      refuseG tableCmd m!"the supplied checker's soundness does not elaborate against the indexed \
        statement `check ρ e = some n → AbsRuleN n ρ e`: {why}{diag}"
    match hx? with
    | none =>
      return (← `(({ check := $f, sound := $h, exact := false, exact_spec := fun h => absurd h Bool.false_ne_true } :
        Cleap.Bridge.NegTable.NamedChecker)), "a supplied checker, sound by name, not exact")
    | some hx =>
      return (← `(({ check := $f, sound := $h, exact := true, exact_spec := fun _ => $hx } :
        Cleap.Bridge.NegTable.NamedChecker)), "a supplied checker, sound by name and exact")

/-- **`#logic_neg_table q rules [r, …] [checker (f) sound (h) [exact (h')]]`.** -/
def runTable (q : Name) (rules : Array Name) (sup? : Option (Term × Term × Option Term)) :
    TermElabM MessageData := do
  unless ← Cleap.Bridge.GraphGenPair.isPairRoute q do
    refuseG tableCmd m!"`{q}` has no public pair graph: run `#logic_graph {q} public p` first (the \
      negative request of step R1 reads one public pair, the route of step G4)"
  let mut seen : List String := []
  let mut ctors : Array Ident := #[]
  for r in rules do
    let s := r.eraseMacroScopes.toString
    let some (_, c) := libNames.find? (·.1 == s)
      | refuseG tableCmd m!"unknown rule `{s}`: the library's rules are {libNames.map (·.1)}"
    if seen.contains s then
      refuseG tableCmd m!"the rule `{s}` is named twice: a table names each rule once"
    seen := seen ++ [s]
    ctors := ctors.push (mkCIdent c)
  for n in tableNames q do
    if (← getEnv).contains n then
      refuseG tableCmd m!"`{n}` already exists: one table per query, and the generator does not \
        overwrite or reuse it"
  let (chk, chkDesc) ← checkerTerm sup?
  let jp ← Cleap.Meta.PairEnvEmit.jointPartsOf q
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  addGenDefT tableCmd (q ++ `negChecker) (← `(Cleap.Bridge.NegTable.NamedChecker)) chk (bundle := true)
  addGenDefT tableCmd (q ++ `negQuery)
    (← `(Cleap.Bridge.NegTable.NegQuery (.pair .nat .nat) (.pair .nat .nat)))
    (← `({ S := $(id `ctx), X := Cleap.Bridge.Graph.iface $(id `pub), env := $(id `env),
           envReads := $(id `envReads), body := $(id `body), real := $(jp.real),
           real_typed := by decide, real_nodup := by decide, env_real := fun _ => rfl }))
    (bundle := true)
  addGenDefT tableCmd (q ++ `negTable) (← `(Cleap.Bridge.NegTable.Table))
    (← `(⟨[$ctors,*], by decide⟩)) (bundle := true)
  addGenDefT tableCmd (q ++ `negSpec)
    (← `(KicsLean.Complement.Spec (Cleap.Source.Val (.pair .nat .nat))))
    (← `($(id `negQuery).spec $(id `negTable))) (bundle := true)
  addGenDefT tableCmd (q ++ `negRules) (← `(Cleap.Bridge.NegReply.RuleSet $(id `negSpec)))
    (← `($(id `negQuery).rules $(id `negTable))) (bundle := true)
  addGenDefT tableCmd (q ++ `negRun) (← `(KicsLean.Complement.Run $(id `negSpec) false))
    (← `($(id `negQuery).run $(id `negTable))) (bundle := true)
  addGenClaim tableCmd (q ++ `negSound) (← `(KicsLean.Complement.NegSound $(id `negRun)))
    (← `($(id `negQuery).run_negSound $(id `negTable)))
  addGenClaim tableCmd (q ++ `negCoversRules) (← `(KicsLean.Complement.NegCoversRules $(id `negRun)))
    (← `($(id `negQuery).run_coversRules $(id `negTable)))
  Cleap.Meta.registerNegClaim (q ++ `negSound) (q ++ `negSpec) .negSound
  Cleap.Meta.registerNegClaim (q ++ `negCoversRules) (q ++ `negSpec) .coversRules
  addGenDefT tableCmd (q ++ `reply)
    (← `((req : Cleap.Bridge.NegTable.Request $(id `negQuery).body) →
      (rep : Cleap.Bridge.NegTable.RunReport $(id `ctx) $(id `L)) →
      Cleap.Bridge.NegTable.Answer $(id `negChecker) $(id `negQuery) $(id `negTable) req _ rep))
    (← `(fun req rep => Cleap.Bridge.NegTable.reply $(id `negChecker) $(id `negQuery) $(id `negTable)
      req rep)) (bundle := true)
  return m!"{tableCmd} {q}: rules {seen} (declared; the specification's negative evidence is \
    \"some rule of the table holds at the input\")\n\
    checker: {chkDesc}\n\
    claims: {q ++ `negSound} (negSound), {q ++ `negCoversRules} (coversRules), registered against \
    {q ++ `negSpec}, about the run {q ++ `negRun}; refComplete is not registered (not proved for \
    this table)\n\
    added: {tableNames q}"

/-- `#logic_neg_table q rules [r, …]`, optionally with a supplied checker. -/
syntax (name := logicNegTable) "#logic_neg_table " ident &" rules " "[" ident,* "]"
  (&" checker " term:max &" sound " term:max (&" exact " term:max)?)? : command

@[command_elab logicNegTable] def elabLogicNegTable : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (Cleap.Meta.PairGen.queryOf stx[1])
  let rules := stx[4].getSepArgs.map (·.getId)
  let sup? : Option (Term × Term × Option Term) :=
    if stx[6].isNone then none
    else
      let c := stx[6]
      some (⟨c[1]⟩, ⟨c[3]⟩, if c[4].isNone then none else some ⟨c[4][1]⟩)
  -- One report in both modes (step U1.3 covers the graph and claims commands only).
  atomically do
    let m ← runTable q rules sup?
    return { long := m, short := m }

/-! ## `#logic_neg_show e`: what a user reads of an answer

The generated declarations are not compiled, so an answer is not `#eval`ed. The command reads the
answer's status and cuts by the kernel (`decide +kernel`, in a dry run: nothing is kept), among the
finitely many candidates, and prints `Cleap.Bridge.NegTable.Status.render` and the cuts. -/

/-- The command's name in its messages. -/
def showCmd : Name := .mkSimple "#logic_neg_show"

/-- Whether the kernel decides `stmt` true (in a dry run: the auxiliary lemma is not kept). -/
def kernelDecides (stmt : Term) : Command.CommandElabM Bool :=
  Cleap.Meta.Atomic.dryRun do
    try
      Command.liftTermElabM do
        let ty ← Term.withoutErrToSorry do
          let t ← Term.elabType stmt
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars t
        let v ← Term.withoutErrToSorry do
          let v ← Term.elabTermEnsuringType (← `(by decide +kernel)) ty
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars v
        return !(v.hasSyntheticSorry || v.hasMVar)
    catch _ => return false

/-- The statuses, with their syntax. -/
def statusCandidates : List (Cleap.Bridge.NegTable.Status × Term) :=
  [(.certified .guardAtom, Unhygienic.run `(Cleap.Bridge.NegTable.Status.certified .guardAtom)),
   (.certified .guardProjAtom, Unhygienic.run `(Cleap.Bridge.NegTable.Status.certified .guardProjAtom)),
   (.excluded, Unhygienic.run `(Cleap.Bridge.NegTable.Status.excluded)),
   (.noRule, Unhygienic.run `(Cleap.Bridge.NegTable.Status.noRule)),
   (.noCertificate, Unhygienic.run `(Cleap.Bridge.NegTable.Status.noCertificate)),
   (.unattainable, Unhygienic.run `(Cleap.Bridge.NegTable.Status.unattainable))]

/-- `#logic_neg_show e`, for an answer `e`. -/
syntax (name := logicNegShow) "#logic_neg_show " term : command

@[command_elab logicNegShow] def elabLogicNegShow : Command.CommandElab := fun stx => do
  let e : Term := ⟨stx[1]⟩
  Cleap.Meta.Atomic.atomically do
    -- The reported round's index, read off the answer's type.
    let j? ← Command.liftTermElabM do
      let a ← Term.withoutErrToSorry do
        let a ← Term.elabTerm e none
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars a
      let ty ← whnf (← inferType a)
      unless ty.isAppOf ``Cleap.Bridge.NegTable.Answer do
        throwError m!"{showCmd}: `{a}` is not an answer (`Cleap.Bridge.NegTable.Answer`): {ty}"
      let rep := ty.appArg!
      (evalNat (← withTransparency .all (whnf (← mkAppM ``Cleap.Bridge.NegTable.RunReport.j #[rep])))).run
    let some j := j? | throwError m!"{showCmd}: the report's round index does not reduce to a numeral"
    let jT := Syntax.mkNumLit (toString j)
    let mut status? : Option Cleap.Bridge.NegTable.Status := none
    for (st, stT) in statusCandidates do
      if ← kernelDecides (← `(($e).outcome.status = $stT)) then
        status? := some st
        break
    let some st := status? | throwError m!"{showCmd}: the status does not reduce"
    let cutCands : List (String × Term) :=
      [("none", ← `(([] : List KicsLean.Graph.CutEvent))),
       (s!"fuel cut at stage {j}", ← `([⟨.fuel, $jT, none⟩])),
       (s!"budget cut at stage {j}", ← `([⟨.budget, $jT, none⟩])),
       (s!"fuel cut at stage {j}, budget cut at stage {j}", ← `([⟨.fuel, $jT, none⟩, ⟨.budget, $jT, none⟩]))]
    let mut cuts? : Option String := none
    for (txt, cT) in cutCands do
      if ← kernelDecides (← `((($e).cuts : List KicsLean.Graph.CutEvent) = $cT)) then
        cuts? := some txt
        break
    let some cuts := cuts? | throwError m!"{showCmd}: the cuts do not reduce"
    logInfo m!"{st.render}\ncuts of the round, beside the outcome: {cuts}"

end Cleap.Bridge.NegTableGen
