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

/-- The roots of the library (step A1's, `Cleap.Bridge.NegTable.libA`), with their constructors. -/
def libNames : List (String × Name) :=
  Cleap.Bridge.AbsRules.Root.all.map fun r =>
    (r.label, ``Cleap.Bridge.AbsRules.Root ++ .mkSimple r.label)

/-- The names the command emits for the query `q`. -/
def tableNames (q : Name) : List Name :=
  [`negChecker, `negQuery, `negTable, `negSpec, `negRules, `negRun, `negSound, `negCoversRules,
    `reply].map (q ++ ·)

/-- The root of the certificate a supplied checker returns on the library's sample of NEG4's rule
`nC` (a leaf), with the full table, by reduction (`none` when it returns nothing or does not
reduce to a root). -/
def rootOnSample (f : Term) (nC : Name) : TermElabM (Option String) := do
  try
    let e ← Term.withoutErrToSorry do
      let e ← Term.elabTermEnsuringType (← `(Option.map Cleap.Bridge.AbsRules.Cert.root
          ($f (⟨Cleap.Bridge.AbsRules.Root.all, by decide⟩ : Cleap.Bridge.NegTable.Table _)
            (Cleap.Bridge.NegTable.sample $(mkCIdent nC)).ρ
            (Cleap.Bridge.NegTable.sample $(mkCIdent nC)).e Cleap.Source.Val.bot)))
        (← Term.elabType (← `(Option Cleap.Bridge.AbsRules.Root)))
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let r ← withTransparency .all (whnf e)
    unless r.isAppOfArity ``Option.some 2 do return none
    let c ← withTransparency .all (whnf r.appArg!)
    return (libNames.find? fun (_, k) => c.isConstOf k).map (·.1)
  catch _ => return none

/-- **The diagnostic of a mislabelled checker** (T1 of step R1): on the library's sample of each of
NEG4's rules, the root of the tree the supplied checker returns, where it is another root. -/
def mislabels (f : Term) : TermElabM (List (String × String)) := do
  let mut out := []
  for (n, nC) in [("guardAtom", ``Cleap.Bridge.NEG4Absence.AbsName.guardAtom),
      ("guardProjAtom", ``Cleap.Bridge.NEG4Absence.AbsName.guardProjAtom)] do
    if let some m ← rootOnSample f nC then
      if m != n then out := out ++ [(n, m)]
  return out

/-- Elaborates `t` against `ty`, refusing nothing; the reason it fails, if it does. -/
def elabFails (t : Term) (ty : Term) : TermElabM (Option MessageData) := do
  try
    let ty ← Term.withoutErrToSorry do
      let t ← Term.elabType ty
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars t
    let v ← Term.withoutErrToSorry do
      let v ← Term.elabTermEnsuringType t ty
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v
    pure <| if v.hasSyntheticSorry || v.hasMVar then some m!"the proof is incomplete" else none
  catch e => pure <| some e.toMessageData

/-- The table checker the command emits: the library's, or a supplied one with its proofs. -/
def checkerTerm (sup? : Option (Term × Term × Option Term)) : TermElabM (Term × String) := do
  match sup? with
  | none => return (← `(Cleap.Bridge.NegTable.libTableChecker),
      "the library's table checker (a search by root, exact for the table at every input)")
  | some (f, h, hx?) =>
    let lib : Term ← `(Cleap.Bridge.NegTable.libA)
    let soundStmt ← `(∀ {Γ : Cleap.Source.Ctx} {a : Cleap.Source.Ty}
      {tbl : Cleap.Bridge.NegTable.Table ($lib).Root} {ρ : Cleap.Source.Env Γ}
      {e : Cleap.Source.Tm Γ a} {v : Cleap.Source.Val a} {c : ($lib).Cert},
      $f tbl ρ e v = some c → ($lib).root c ∈ tbl.names ∧ ($lib).Adm c ρ e v)
    if let some why ← elabFails h soundStmt then
      let bad ← mislabels f
      let diag := if bad.isEmpty then m!"" else
        m!"\nthe checker returns a tree with another root on the library's sample of a rule: " ++
          m!"{", ".intercalate (bad.map fun (n, m) => s!"`{m}` on the sample of `{n}`")} \
          (P1: a root is certified only from a proof of a tree with that root)"
      refuseG tableCmd m!"the supplied checker's soundness does not elaborate against the indexed \
        statement `check tbl ρ e v = some c → root c ∈ tbl.names ∧ Adm c ρ e v`: {why}{diag}"
    match hx? with
    | none =>
      return (← `(Cleap.Bridge.NegTable.TableChecker.ofCheck (L := $lib) $f $h),
        "a supplied checker, sound by root; its knowledge of the table is not supplied")
    | some hx =>
      let exactStmt ← `(∀ {Γ : Cleap.Source.Ctx} {a : Cleap.Source.Ty}
        {tbl : Cleap.Bridge.NegTable.Table ($lib).Root} {ρ : Cleap.Source.Env Γ}
        {e : Cleap.Source.Tm Γ a} {v : Cleap.Source.Val a},
        $f tbl ρ e v = none → ∀ c, ($lib).root c ∈ tbl.names → ¬ ($lib).Adm c ρ e v)
      if let some why ← elabFails hx exactStmt then
        refuseG tableCmd m!"the supplied checker's exactness does not elaborate against \
          `check tbl ρ e v = none → ∀ c, root c ∈ tbl.names → ¬ Adm c ρ e v`: {why}"
      return (← `(Cleap.Bridge.NegTable.TableChecker.ofExact (L := $lib) $f $h $hx),
        "a supplied checker, sound by root and exact for the table at every input")

/-- **`#logic_neg_table q rules [r, …] [checker (f) sound (h) [exact (h')]]`.** It reads the graph's
record (B12) and does not rebuild the joint readers. -/
def runTable (q : Name) (rules : Array Name) (sup? : Option (Term × Term × Option Term)) :
    TermElabM MessageData := do
  let route ← Cleap.Bridge.GraphGenPair.routeOf? q
  if route matches some .numbers then
    unless (← Cleap.Bridge.GraphGenPair.recordOf? q).isSome do
      refuseG tableCmd m!"`{q}`'s number graph has no record: the negative request reads one public \
        number, the query's first leading unknown and its only public binder (step M1), or one public \
        pair (step G4)"
  else if route matches some (.joint ..) then
    refuseG tableCmd m!"`{q}`'s graph is on the joint route (step G7), which writes no record: the \
      negative request reads one public number, the query's first leading unknown and its only public \
      binder (step M1), or one public pair (step G4)"
  else unless route matches some .pair do
    refuseG tableCmd m!"`{q}` has no graph: run `#logic_graph {q} public …` first (the negative \
      request reads one public pair, the route of step G4, or one public number, step M1)"
  let some rc ← Cleap.Bridge.GraphGenPair.recordOf? q
    | refuseG tableCmd m!"`{q}` has no graph record (`#logic_graph {q} public p` writes it, with the \
        declarations it names; a rolled-back request leaves none): run `#logic_graph` again"
  let named := match rc.kind with
    | .pair => [rc.ctx, rc.pub, rc.env, rc.body, rc.envReads, rc.pubTyped, rc.real, rc.realTyped,
        rc.realNodup, rc.envReal]
    | .number => [rc.ctx, rc.pub, rc.body, rc.opened, rc.pubTyped]
  for n in named do
    unless (← getEnv).contains n do
      refuseG tableCmd m!"the graph record of `{q}` names `{n}`, which does not exist"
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
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let ri (n : Name) : Ident := mkCIdent n
  addGenDefT tableCmd (q ++ `negChecker)
    (← `(Cleap.Bridge.NegTable.TableChecker Cleap.Bridge.NegTable.libA)) chk (bundle := true)
  match rc.kind with
  | .pair =>
    addGenDefT tableCmd (q ++ `negQuery)
      (← `(Cleap.Bridge.NegTable.NegQuery (.pair .nat .nat) (.pair .nat .nat)))
      (← `({ S := $(ri rc.ctx), X := Cleap.Bridge.Graph.iface $(ri rc.pub), env := $(ri rc.env),
             envReads := $(ri rc.envReads), body := $(ri rc.body), real := $(ri rc.real),
             real_typed := $(ri rc.realTyped), real_nodup := $(ri rc.realNodup),
             env_real := $(ri rc.envReal), b := Cleap.Bridge.Graph.pairB $(ri rc.pub),
             env_dec := fun _ => rfl, typed := $(ri rc.pubTyped),
             exhaustive := some ⟨Cleap.Bridge.Graph.pairB_exhaustive $(ri rc.pub)⟩ }))
      (bundle := true)
  | .number =>
    -- M1 (Fable's ruling): one free number at the public root, read by the number hole; the
    -- evidence by `decide` and `rfl` (no joint readers exist to rebuild).
    let realT ← `(Cleap.Bridge.PairEnvKit.Real.free (α := Cleap.Std.N.L)
      Cleap.Bridge.PairEnvKit.Real.nil $(ri rc.pub))
    let bT ← `(Cleap.Bridge.Graph.holeB Cleap.Std.N.L (a := .nat) $(ri rc.pub))
    addGenDefT tableCmd (q ++ `negQuery)
      (← `(Cleap.Bridge.NegTable.NegQuery .nat .nat))
      (← `({ S := $(ri rc.ctx), X := Cleap.Bridge.Graph.iface $(ri rc.pub),
             env := fun _ σ => Cleap.Source.Env.cons (($bT).dec σ) Cleap.Source.Env.nil,
             envReads := Cleap.Bridge.Graph.envReads_real $realT (by decide),
             body := $(ri rc.body), real := $realT,
             real_typed := by decide, real_nodup := by decide, env_real := fun _ => rfl,
             b := $bT, env_dec := fun _ => rfl, typed := $(ri rc.pubTyped),
             exhaustive := some ⟨Cleap.Bridge.Graph.holeB_exhaustive Cleap.Std.N.L $(ri rc.pub)⟩ }))
      (bundle := true)
  addGenDefT tableCmd (q ++ `negTable)
    (← `(Cleap.Bridge.NegTable.Table Cleap.Bridge.NegTable.libA.Root))
    (← `(⟨[$ctors,*], by decide⟩)) (bundle := true)
  addGenDefT tableCmd (q ++ `negSpec)
    (← match rc.kind with
      | .pair => `(KicsLean.Complement.Spec (Cleap.Source.Val (.pair .nat .nat)))
      | .number => `(KicsLean.Complement.Spec (Cleap.Source.Val .nat)))
    (← `($(id `negQuery).spec Cleap.Bridge.NegTable.libA $(id `negTable))) (bundle := true)
  addGenDefT tableCmd (q ++ `negRules) (← `(Cleap.Bridge.NegReply.RuleSet $(id `negSpec)))
    (← `($(id `negQuery).rules Cleap.Bridge.NegTable.libA $(id `negTable))) (bundle := true)
  addGenDefT tableCmd (q ++ `negRun) (← `(KicsLean.Complement.Run $(id `negSpec) false))
    (← `($(id `negQuery).run Cleap.Bridge.NegTable.libA $(id `negTable))) (bundle := true)
  addGenClaim tableCmd (q ++ `negSound) (← `(KicsLean.Complement.NegSound $(id `negRun)))
    (← `($(id `negQuery).run_negSound Cleap.Bridge.NegTable.libA $(id `negTable)))
  addGenClaim tableCmd (q ++ `negCoversRules) (← `(KicsLean.Complement.NegCoversRules $(id `negRun)))
    (← `($(id `negQuery).run_coversRules Cleap.Bridge.NegTable.libA $(id `negTable)))
  Cleap.Meta.registerNegClaim (q ++ `negSound) (q ++ `negSpec) .negSound
  Cleap.Meta.registerNegClaim (q ++ `negCoversRules) (q ++ `negSpec) .coversRules
  addGenDefT tableCmd (q ++ `reply)
    (← `((req : Cleap.Bridge.NegTable.Request $(id `negQuery).body) →
      (rep : Cleap.Bridge.NegTable.RunReport $(id `ctx) $(id `L)) →
      Cleap.Bridge.NegTable.Answer $(id `negChecker) $(id `negQuery) $(id `negTable) req _ rep))
    (← `(fun req rep => Cleap.Bridge.NegTable.reply $(id `negChecker) $(id `negQuery) $(id `negTable)
      req rep)) (bundle := true)
  let recLine : MessageData := match rc.kind with
    | .pair => m!"read from the graph's record: {rc.env}, {rc.real} (the joint readers are not rebuilt)"
    | .number => m!"read from the graph's record: one public number at {rc.pub}, of type {rc.pubTyped} \
        (the realisation, one free number at that root, is derived here: no joint readers exist)"
  return m!"{tableCmd} {q}: rules {seen} (declared roots; the specification's negative evidence is \
    \"an admissible certificate whose root is in the table holds at the input\")\n\
    a table selects roots: subproofs come from the library's rules ({libNames.map (·.1)}), \
    enabled or not\n\
    checker: {chkDesc}\n\
    {recLine}\n\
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
answer's status by reduction (Fable's ruling 1 on R2, item 3: a status holds a checked tree, so the
candidates can't be listed in advance), confirms the value read by the kernel (`decide +kernel`, in
a dry run: nothing is kept), reads the cuts among the finitely many candidates, and prints
`Cleap.Bridge.NegTable.Status.render` with the table's roots. -/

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

open Cleap.Bridge.AbsRules (Root Cert) in
/-- A root read off a term, by reduction. -/
def readRoot (e : Expr) : MetaM (Option Root) := do
  let e ← withTransparency .all (whnf e)
  let some n := e.constName? | return none
  return Root.all.find? fun r => n == ``Cleap.Bridge.AbsRules.Root ++ .mkSimple r.label

/-- The depth bound of the readers below: far above any table (eleven roots) or certificate a
search returns in practice; exceeding it is reported as such, never as "does not reduce". -/
def readDepth : Nat := 100000

/-- The error of a reader that reached its depth bound. -/
def depthExceeded {α : Type} : MetaM α :=
  throwError m!"{showCmd}: the status is deeper than the reader's depth bound ({readDepth}); it was not read"

open Cleap.Bridge.AbsRules (Root Cert) in
/-- A certificate read off a term, by reduction (`fuel` bounds the depth; reaching it is an error,
`depthExceeded`). -/
def readCert : Nat → Expr → MetaM (Option Cert)
  | 0, _ => depthExceeded
  | fuel + 1, e => do
    let e ← withTransparency .all (whnf e)
    let some n := e.getAppFn.constName? | return none
    let args := e.getAppArgs
    let sub (i : Nat) : MetaM (Option Cert) := readCert fuel args[i]!
    let c := ``Cleap.Bridge.AbsRules.Cert
    if n == c ++ `guardAtom then return some .guardAtom
    if n == c ++ `guardProjAtom then return some .guardProjAtom
    if n == c ++ `fail then return some .fail
    if n == c ++ `guardJoint then return some .guardJoint
    if n == c ++ `choice then
      let (some l, some r) := (← sub 0, ← sub 1) | return none
      return some (.choice l r)
    let one (k : Cert → Cert) : MetaM (Option Cert) := return (← sub 0).map k
    if n == c ++ `guardBody then return ← one .guardBody
    if n == c ++ `letFree then return ← one .letFree
    if n == c ++ `caseZero then return ← one .caseZero
    if n == c ++ `caseSucc then return ← one .caseSucc
    if n == c ++ `pairFst then return ← one .pairFst
    if n == c ++ `pairSnd then return ← one .pairSnd
    return none

/-- A list read off a term, by reduction, each element by `f`. -/
def readList {α : Type} (f : Expr → MetaM (Option α)) : Nat → Expr → MetaM (Option (List α))
  | 0, _ => depthExceeded
  | fuel + 1, e => do
    let e ← withTransparency .all (whnf e)
    if e.isAppOfArity ``List.nil 1 then return some []
    unless e.isAppOfArity ``List.cons 3 do return none
    let some x ← f e.appFn!.appArg! | return none
    let some xs ← readList f fuel e.appArg! | return none
    return some (x :: xs)

open Cleap.Bridge.AbsRules (Cert) in
/-- A certificate as syntax. -/
def certStx : Cert → Term
  | .choice l r => Unhygienic.run `(Cleap.Bridge.AbsRules.Cert.choice $(certStx l) $(certStx r))
  | .guardBody c => Unhygienic.run `(Cleap.Bridge.AbsRules.Cert.guardBody $(certStx c))
  | .letFree c => Unhygienic.run `(Cleap.Bridge.AbsRules.Cert.letFree $(certStx c))
  | .caseZero c => Unhygienic.run `(Cleap.Bridge.AbsRules.Cert.caseZero $(certStx c))
  | .caseSucc c => Unhygienic.run `(Cleap.Bridge.AbsRules.Cert.caseSucc $(certStx c))
  | .pairFst c => Unhygienic.run `(Cleap.Bridge.AbsRules.Cert.pairFst $(certStx c))
  | .pairSnd c => Unhygienic.run `(Cleap.Bridge.AbsRules.Cert.pairSnd $(certStx c))
  | .guardAtom => Unhygienic.run `(Cleap.Bridge.AbsRules.Cert.guardAtom)
  | .guardProjAtom => Unhygienic.run `(Cleap.Bridge.AbsRules.Cert.guardProjAtom)
  | .fail => Unhygienic.run `(Cleap.Bridge.AbsRules.Cert.fail)
  | .guardJoint => Unhygienic.run `(Cleap.Bridge.AbsRules.Cert.guardJoint)

open Cleap.Bridge.NegTable (Status) in
open Cleap.Bridge.AbsRules (Cert) in
/-- A status as syntax. -/
def statusStx : Status Cert → Term
  | .certified c .notAsked => Unhygienic.run
      `(Cleap.Bridge.NegTable.Status.certified $(certStx c) .notAsked)
  | .certified c (.exact all) => Unhygienic.run
      `(Cleap.Bridge.NegTable.Status.certified $(certStx c) (.exact [$((all.map certStx).toArray),*]))
  | .certified c (.inexact all) => Unhygienic.run
      `(Cleap.Bridge.NegTable.Status.certified $(certStx c) (.inexact [$((all.map certStx).toArray),*]))
  | .excluded => Unhygienic.run `(Cleap.Bridge.NegTable.Status.excluded)
  | .excludedUnknown => Unhygienic.run `(Cleap.Bridge.NegTable.Status.excludedUnknown)
  | .noRule => Unhygienic.run `(Cleap.Bridge.NegTable.Status.noRule)
  | .noCertificate => Unhygienic.run `(Cleap.Bridge.NegTable.Status.noCertificate)
  | .unattainable => Unhygienic.run `(Cleap.Bridge.NegTable.Status.unattainable)
  | .notTotal => Unhygienic.run `(Cleap.Bridge.NegTable.Status.notTotal)

open Cleap.Bridge.NegTable (Status) in
open Cleap.Bridge.AbsRules (Cert) in
/-- A status read off a term, by reduction. -/
def readStatus (e : Expr) : MetaM (Option (Status Cert)) := do
  let e ← withTransparency .all (whnf e)
  let some n := e.getAppFn.constName? | return none
  let s := ``Cleap.Bridge.NegTable.Status
  if n == s ++ `certified then
    let args := e.getAppArgs
    let some c ← readCert readDepth args[1]! | return none
    let l ← withTransparency .all (whnf args[2]!)
    let some ln := l.getAppFn.constName? | return none
    let ls := ``Cleap.Bridge.NegTable.Listing
    if ln == ls ++ `notAsked then return some (.certified c .notAsked)
    let some all ← readList (readCert readDepth) readDepth l.appArg! | return none
    if ln == ls ++ `exact then return some (.certified c (.exact all))
    if ln == ls ++ `inexact then return some (.certified c (.inexact all))
    return none
  if n == s ++ `excluded then return some .excluded
  if n == s ++ `excludedUnknown then return some .excludedUnknown
  if n == s ++ `noRule then return some .noRule
  if n == s ++ `noCertificate then return some .noCertificate
  if n == s ++ `unattainable then return some .unattainable
  if n == s ++ `notTotal then return some .notTotal
  return none

/-- `#logic_neg_show e`, for an answer `e`. -/
syntax (name := logicNegShow) "#logic_neg_show " term : command

@[command_elab logicNegShow] def elabLogicNegShow : Command.CommandElab := fun stx => do
  let e : Term := ⟨stx[1]⟩
  Cleap.Meta.Atomic.atomically do
    -- The reported round's index, the table's roots and the status, read off the answer.
    let (j?, names?, st?) ← Command.liftTermElabM do
      let a ← Term.withoutErrToSorry do
        let a ← Term.elabTerm e none
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars a
      let ty ← whnf (← inferType a)
      unless ty.isAppOf ``Cleap.Bridge.NegTable.Answer do
        throwError m!"{showCmd}: `{a}` is not an answer (`Cleap.Bridge.NegTable.Answer`): {ty}"
      let rep := ty.appArg!
      let j? ← (evalNat (← withTransparency .all
        (whnf (← mkAppM ``Cleap.Bridge.NegTable.RunReport.j #[rep])))).run
      let mut tbl? : Option Expr := none
      for x in ty.getAppArgs do
        if (← whnf (← inferType x)).isAppOf ``Cleap.Bridge.NegTable.Table then tbl? := some x
      let some tbl := tbl? | throwError m!"{showCmd}: no table in the answer's type"
      let names? ← readList readRoot readDepth (← mkAppM ``Cleap.Bridge.NegTable.Table.names #[tbl])
      let st? ← readStatus (← mkAppM ``Cleap.Bridge.NegTable.Outcome.status
        #[← mkAppM ``Cleap.Bridge.NegTable.Answer.outcome #[a]])
      return (j?, names?, st?)
    let some j := j? | throwError m!"{showCmd}: the report's round index does not reduce to a numeral"
    let some names := names? | throwError m!"{showCmd}: the table's roots do not reduce"
    let some st := st? | throwError m!"{showCmd}: the status does not reduce"
    unless ← kernelDecides (← `((($e).outcome.status : Cleap.Bridge.NegTable.Status
        Cleap.Bridge.AbsRules.Cert) = $(statusStx st))) do
      throwError m!"{showCmd}: the kernel does not confirm the status read by reduction"
    let jT := Syntax.mkNumLit (toString j)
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
    logInfo m!"{st.render Cleap.Bridge.NegTable.libA names}\ncuts of the round, beside the outcome: {cuts}"

end Cleap.Bridge.NegTableGen
