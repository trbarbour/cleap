import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.ValRule
import Cleap.Bridge.WitnessLaw
import Cleap.Bridge.M6Member
import Cleap.Bridge.M7Member
import Cleap.Bridge.NegShow
import Cleap.Meta.NegClaim

/-!
# Cleap.Bridge.NegTableGen: `#logic_neg_table`, a declared rule table and the reply of a query (step R1)

doc/TASK-R1.md R1.2, R1.3, R1.6, P3, P4, P5, P11; Fable's ruling 1 on R1 (items 1, 2, 5). One
command instantiates the generic layer (`Cleap.Bridge.NegTable`) at a query on the public-pair route
of step G4 (run `#logic_graph q public p` first):

```
#logic_neg_table q rules [guardAtom, guardProjAtom]
#logic_neg_table q rules [guardAtom] checker (f) sound (h) [exact (x) (h')]
#logic_neg_table q rules [freeN] hints ([.freeN 2 [1, 1, 1]])
```

Step A4: the library is `Cleap.Bridge.ValRule.libXV` (the extended absence library beside the value
guard) and its checker is directed by the enabled roots (`libXVChecker`). `hints` supplies
certificates, tried first at each root and admitted only where they check (K5 of step A3: a
certificate is admissible because it checks, not because a search found it).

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

/-- The roots of the extended library (`Cleap.Bridge.AbsCases.libX`), with their constructors. -/
def libXNames : List (String × Name) :=
  Cleap.Bridge.AbsCases.RootX.all.map fun r =>
    (r.label, ``Cleap.Bridge.AbsCases.RootX ++ .mkSimple r.label)

/-- **The roots of the command's library** (step A4: `Cleap.Bridge.ValRule.libXV`, the extended
absence library beside the value guard), each with the term of its root in the sum. -/
def libNames : List (String × Term) :=
  libXNames.map (fun (l, c) => (l, Unhygienic.run `(Sum.inl $(mkCIdent c)))) ++
    [("valueGuard", Unhygienic.run `(Sum.inr Cleap.Bridge.ValRule.ValRoot.valueGuard)),
      ("outsideImage", Unhygienic.run `(Sum.inr Cleap.Bridge.ValRule.ValRoot.outsideImage)),
      ("fibreCover", Unhygienic.run `(Sum.inr Cleap.Bridge.ValRule.ValRoot.fibreCover)),
      ("valueClash", Unhygienic.run `(Sum.inr Cleap.Bridge.ValRule.ValRoot.valueClash)),
      ("guardsClash", Unhygienic.run `(Sum.inr Cleap.Bridge.ValRule.ValRoot.guardsClash)),
      ("alternatives", Unhygienic.run `(Sum.inr Cleap.Bridge.ValRule.ValRoot.alternatives))]

/-- The names the command emits for the query `q`. -/
def tableNames (q : Name) : List Name :=
  [`negChecker, `negQuery, `negTable, `negSpec, `negRules, `negRun, `negSound, `negCoversRules,
    `reply, `replyAny, `witness?, `witness?_complete].map (q ++ ·)

/-- The declarations added on a selection of public numbers only (step M2; Fable's ruling 1 on M2,
Q5): the input of the public context, named by the public binders in source order, and the
environment it denotes. -/
def selectionNames (q : Name) : List Name :=
  [`input, `input_env].map (q ++ ·)

/-- The root of the certificate a supplied checker returns on the library's sample of NEG4's rule
`nC` (a leaf), with the full table, by reduction (`none` when it returns nothing or does not
reduce to a root). -/
def rootOnSample (f : Term) (nC : Name) : TermElabM (Option String) := do
  try
    let e ← Term.withoutErrToSorry do
      let e ← Term.elabTermEnsuringType (← `(Option.map Cleap.Bridge.AbsCases.CertX.root
          ($f (⟨Cleap.Bridge.AbsCases.RootX.all, by decide⟩ : Cleap.Bridge.NegTable.Table _)
            (Cleap.Bridge.NegTable.sample $(mkCIdent nC)).ρ
            (Cleap.Bridge.NegTable.sample $(mkCIdent nC)).e Cleap.Source.Val.bot)))
        (← Term.elabType (← `(Option Cleap.Bridge.AbsCases.RootX)))
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let r ← withTransparency .all (whnf e)
    unless r.isAppOfArity ``Option.some 2 do return none
    let c ← withTransparency .all (whnf r.appArg!)
    return (libXNames.find? fun (_, k) => c.isConstOf k).map (·.1)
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
def checkerTerm (sup? : Option (Term × Term × Option (Term × Term))) : TermElabM (Term × String) := do
  match sup? with
  | none => return (← `(Cleap.Bridge.ValRule.libXVChecker),
      "the extended library's search, directed by the enabled roots in table order (step A4); \
      exact for the table at an input where every enabled root's search is (guardAtom, \
      guardProjAtom, guardProj, fail, guardJoint, letFree, valueGuard, outsideImage, fibreCover; valueClash, guardsClash \
      and alternatives where no guard is shared out between two unknowns or that search ended, step M9; freeN where \
      every peeled body has at most two leading atoms, step A5); a reply names the enabled \
      searches not exact at its input")
  | some (f, h, hx?) =>
    let lib : Term ← `(Cleap.Bridge.AbsCases.libX)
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
      return (← `(Cleap.Bridge.NegTable.TableChecker.liftInl (L₂ := Cleap.Bridge.ValRule.libVal)
          (Cleap.Bridge.NegTable.TableChecker.ofCheck (L := $lib) $f $h
            (Cleap.Bridge.NegTable.AbsenceSearch.unknown _))),
        "a supplied checker over the extended library's roots, sound by root; its knowledge of the \
        table is not supplied")
    | some (x, hx) =>
      let testStmt ← `({Γ : Cleap.Source.Ctx} → {a : Cleap.Source.Ty} →
        Cleap.Bridge.NegTable.Table ($lib).Root → Cleap.Source.Env Γ → Cleap.Source.Tm Γ a →
        Cleap.Source.Val a → Bool)
      if let some why ← elabFails x testStmt then
        refuseG tableCmd m!"the supplied checker's test of exactness does not elaborate against \
          `Table → Env → Tm → Val → Bool`: {why}"
      let exactStmt ← `(∀ {Γ : Cleap.Source.Ctx} {a : Cleap.Source.Ty}
        {tbl : Cleap.Bridge.NegTable.Table ($lib).Root} {ρ : Cleap.Source.Env Γ}
        {e : Cleap.Source.Tm Γ a} {v : Cleap.Source.Val a},
        $x tbl ρ e v = true → $f tbl ρ e v = none → ∀ c, ($lib).root c ∈ tbl.names → ¬ ($lib).Adm c ρ e v)
      if let some why ← elabFails hx exactStmt then
        refuseG tableCmd m!"the supplied checker's exactness does not elaborate against \
          `exact tbl ρ e v = true → check tbl ρ e v = none → ∀ c, root c ∈ tbl.names → ¬ Adm c ρ e v`: {why}"
      return (← `(Cleap.Bridge.NegTable.TableChecker.liftInl (L₂ := Cleap.Bridge.ValRule.libVal)
          (Cleap.Bridge.NegTable.TableChecker.ofExact (L := $lib) $f $h $x $hx
            (Cleap.Bridge.NegTable.AbsenceSearch.unknown _))),
        "a supplied checker over the extended library's roots, sound by root, exact where its test \
        says so and the table enables no value rule")

/-- **`#logic_neg_table q rules [r, …] [checker (f) sound (h) [exact (x) (h')]]`.** It reads the graph's
record (B12) and does not rebuild the joint readers. -/
def runTable (q : Name) (rules : Array Name) (sup? : Option (Term × Term × Option (Term × Term)))
    (hints? : Option Term := none) : TermElabM MessageData := do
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
    | .selection => [rc.ctx, rc.pubs, rc.body, rc.opened, rc.pubsTyped, rc.pubsNodup]
  for n in named do
    unless (← getEnv).contains n do
      refuseG tableCmd m!"the graph record of `{q}` names `{n}`, which does not exist"
  let mut seen : List String := []
  let mut ctors : Array Term := #[]
  for r in rules do
    let s := r.eraseMacroScopes.toString
    let some (_, c) := libNames.find? (·.1 == s)
      | refuseG tableCmd m!"unknown rule `{s}`: the library's rules are {libNames.map (·.1)}"
    if seen.contains s then
      refuseG tableCmd m!"the rule `{s}` is named twice: a table names each rule once"
    seen := seen ++ [s]
    ctors := ctors.push c
  for n in tableNames q ++ (if rc.kind matches .selection then selectionNames q else []) do
    if (← getEnv).contains n then
      refuseG tableCmd m!"`{n}` already exists: one table per query, and the generator does not \
        overwrite or reuse it"
  let (chk, chkDesc) ← match hints?, sup? with
    | some _, some _ => refuseG tableCmd m!"supplied certificates (`hints`) are read by the \
        library's checker; a supplied checker takes none"
    | some h, none =>
      if let some why ← elabFails h (← `(List Cleap.Bridge.AbsCases.CertX)) then
        refuseG tableCmd m!"the supplied certificates (`hints`) are not a list of certificates of the \
          extended library: {why}"
      pure ((← `({ Cleap.Bridge.NegTable.TableChecker.ofRootSearch
          (Cleap.Bridge.ValRule.rsXV Cleap.Bridge.AbsCases.pairProposer $h Cleap.Bridge.AbsCases.pairTwo)
          with name := "libXVChecker with supplied certificates" })),
        "the extended library's search, directed by the enabled roots in table order (step A4), \
        the supplied certificates tried first at each root and admitted only if they check; exact \
        for the table at an input where every enabled root's search is (guardAtom, guardProjAtom, \
        guardProj, fail, guardJoint, letFree, valueGuard, outsideImage, fibreCover; valueClash, guardsClash and \
        alternatives where no guard is shared out between two unknowns or that search ended, step M9; freeN where every peeled \
        body has at most two leading atoms, step A5); a reply names the enabled searches not exact \
        at its input")
    | none, _ => checkerTerm sup?
  let id (n : Name) : Ident := mkCIdent (q ++ n)
  let ri (n : Name) : Ident := mkCIdent n
  addGenDefT tableCmd (q ++ `negChecker)
    (← `(Cleap.Bridge.NegTable.TableChecker Cleap.Bridge.ValRule.libXV)) chk (bundle := true)
  match rc.kind with
  | .pair =>
    addGenDefT tableCmd (q ++ `negQuery)
      (← `(Cleap.Bridge.NegTable.NegQuery [.pair .nat .nat] (.pair .nat .nat)))
      (← `(Cleap.Bridge.NegTable.NegQuery.ofBinder
           { S := $(ri rc.ctx), X := Cleap.Bridge.Graph.iface $(ri rc.pub), env := $(ri rc.env),
             envReads := $(ri rc.envReads), body := $(ri rc.body), real := $(ri rc.real),
             real_typed := $(ri rc.realTyped), real_nodup := $(ri rc.realNodup),
             env_real := $(ri rc.envReal), b := Cleap.Bridge.Graph.pairB $(ri rc.pub),
             env_dec := fun _ => rfl, typed := $(ri rc.pubTyped),
             exhaustive := some ⟨Cleap.Bridge.Graph.pairB_exhaustive $(ri rc.pub)⟩ }))
      (bundle := true)
  | .selection =>
    -- M2 (Fable's ruling 1 on M2, Q2): the query from the selection and the opened body alone; the
    -- environment is the positive side's, so both read one graph record (N9).
    let pubs ← Cleap.Bridge.GraphGen.readPubs q
    let ctxT ← `([$((List.replicate pubs.length (← `(Cleap.Source.Ty.nat))).toArray),*])
    addGenDefT tableCmd (q ++ `negQuery)
      (← `(Cleap.Bridge.NegTable.NegQuery $ctxT .nat))
      (← `(Cleap.Bridge.NegTable.NegQuery.ofNumSel $(ri rc.ctx) $(ri rc.pubs) $(ri rc.body)
        $(ri rc.pubsTyped) $(ri rc.pubsNodup)))
      (bundle := true)
    -- Q5: the input, one `Nat` per public binder, named and ordered as in the source.
    let xs : Array Ident := pubs.toArray.map fun pb => mkIdent pb.name.eraseMacroScopes
    let penv ← Cleap.Bridge.GraphGen.numInput xs.toList
    -- The environment literal (the last public binder first, as `Sel.extend` pushes them), so the
    -- input is compiled: a client's request is a definition that runs.
    let mut inpVal : Term ← `(Cleap.Source.Env.nil)
    for x in xs do inpVal ← `(Cleap.Source.Env.cons (Cleap.Source.Val.ofNat $x) $inpVal)
    if let #[x] := xs then inpVal ← `(Cleap.Source.Val.ofNat $x)
    let binders ← xs.mapM fun x => `(Lean.Parser.Term.bracketedBinderF| ($x : Nat))
    addGenDefT tableCmd (q ++ `input)
      (← `(∀ $binders*, Cleap.Bridge.NegTable.Inp $ctxT)) (← `(fun $xs* => $inpVal))
    compileDecls #[q ++ `input]
    addGenClaim tableCmd (q ++ `input_env)
      (← `(∀ $binders*, Cleap.Bridge.NegTable.Inp.env ($(id `input) $xs*) =
        Cleap.Bridge.Graph.Sel.extend $(id `sel) $penv Cleap.Source.Env.nil))
      (← `(fun $xs* => rfl))
  -- R4.3 (Fable's ruling 1 on R4): value roots read the result through the image reader; where it
  -- reads nothing of the body they certify no value. The ruling's refusal by name tripped step A4's
  -- tables (value guard enabled over bodies with several private unknowns), so it is downgraded to
  -- a message line, as the ruling allows.
  let valueRules := seen.filter (· ∈ ["valueGuard", "outsideImage"])
  let mut valueNote : Option MessageData := none
  -- Step M5.3: a sum of two private numbers is read by the fibre reader.
  let fibreE ← instantiateMVars (← Term.elabTerm
    (← `(Cleap.Bridge.ValRule.readsFibre ($(id `negQuery)).body)) none)
  let fibre := (← withTransparency .all (whnf fibreE)).isConstOf ``Bool.true
  if seen.contains "fibreCover" then
    unless fibre do
      valueNote := some m!"value rules: fibreCover reads the line of preimages of a sum of two private \
        numbers (`let a := free; let b := free; atoms; R`, with R a sum that reads each of a and b \
        once, beside public variables and a constant); the body of `{q}` has another shape, so it \
        certifies no value here"
  -- Step M7.1: a sum that reads exactly one of two private numbers or more.
  let fixedE ← instantiateMVars (← Term.elabTerm
    (← `(Cleap.Bridge.ValRule.readsFixed ($(id `negQuery)).body)) none)
  let fixed := (← withTransparency .all (whnf fixedE)).isConstOf ``Bool.true
  if seen.contains "valueClash" && !fixed then
    let first := match valueNote with | some n => m!"{n}\n" | none => m!""
    valueNote := some m!"{first}value rules: valueClash reads a sum that reads exactly one of two private \
      numbers or more (`let a := free; let b := free; atoms; R`); the body of `{q}` has another shape, so it \
      certifies no value here"
  unless valueRules.isEmpty || fibre || fixed do
    let shape ← instantiateMVars (← Term.elabTerm (← `(Cleap.Bridge.ValRule.readsImage ($(id `negQuery)).body)) none)
    unless (← withTransparency .all (whnf shape)).isConstOf ``Bool.true do
      let first := match valueNote with | some n => m!"{n}\n" | none => m!""
      valueNote := some m!"{first}value rules: {valueRules} read the result through the image of the \
        private unknown (`let y := free; guards; R`, with R the unknown, a public variable, zero, \
        a successor of such, or such plus a public variable, or a sum of numbers that reads the unknown; or, with no private unknown, R alone); \
        the body of `{q}` has another shape, so they certify no value here"
  -- Step M7.3: the alternatives, and the other value rules beside them.
  let altsE ← instantiateMVars (← Term.elabTerm
    (← `(Nat.blt 1 (Cleap.Bridge.Alts.alts ($(id `negQuery)).body).length)) none)
  let choices := (← withTransparency .all (whnf altsE)).isConstOf ``Bool.true
  if seen.contains "alternatives" then
    if choices then
      if let some n := valueNote then valueNote := some m!"{n}\nvalue rules: alternatives reads each \
        alternative of `{q}` by itself, with the value rules for a body without choices"
    else
      let first := match valueNote with | some n => m!"{n}\n" | none => m!""
      valueNote := some m!"{first}value rules: alternatives reads a body with choices; the body of `{q}` has \
        none, so it certifies no value here"
  addGenDefT tableCmd (q ++ `negTable)
    (← `(Cleap.Bridge.NegTable.Table Cleap.Bridge.ValRule.libXV.Root))
    (← `(⟨[$ctors,*], by decide⟩)) (bundle := true)
  addGenDefT tableCmd (q ++ `negSpec)
    (← match rc.kind with
      | .pair => `(KicsLean.Complement.Spec (Cleap.Source.Val (.pair .nat .nat)))
      | .selection => `(KicsLean.Complement.Spec (Cleap.Source.Val .nat)))
    (← `($(id `negQuery).spec Cleap.Bridge.ValRule.libXV $(id `negTable))) (bundle := true)
  addGenDefT tableCmd (q ++ `negRules) (← `(Cleap.Bridge.NegReply.RuleSet $(id `negSpec)))
    (← `($(id `negQuery).rules Cleap.Bridge.ValRule.libXV $(id `negTable))) (bundle := true)
  addGenDefT tableCmd (q ++ `negRun) (← `(KicsLean.Complement.Run $(id `negSpec) false))
    (← `($(id `negQuery).run Cleap.Bridge.ValRule.libXV $(id `negTable))) (bundle := true)
  addGenClaim tableCmd (q ++ `negSound) (← `(KicsLean.Complement.NegSound $(id `negRun)))
    (← `($(id `negQuery).run_negSound Cleap.Bridge.ValRule.libXV $(id `negTable)))
  addGenClaim tableCmd (q ++ `negCoversRules) (← `(KicsLean.Complement.NegCoversRules $(id `negRun)))
    (← `($(id `negQuery).run_coversRules Cleap.Bridge.ValRule.libXV $(id `negTable)))
  Cleap.Meta.registerNegClaim (q ++ `negSound) (q ++ `negSpec) .negSound
  Cleap.Meta.registerNegClaim (q ++ `negCoversRules) (q ++ `negSpec) .coversRules
  addGenDefT tableCmd (q ++ `reply)
    (← `((req : Cleap.Bridge.NegTable.Request $(id `negQuery).body) →
      (rep : Cleap.Bridge.NegTable.RunReport $(id `ctx) $(id `L)) →
      Cleap.Bridge.NegTable.Answer $(id `negChecker) $(id `negQuery) $(id `negTable) req _ rep))
    -- Step M6.1 (X1): a value that is a result is answered with a member of its preimages.
    (← `(fun req rep => Cleap.Bridge.NegTable.reply $(id `negChecker) $(id `negQuery) $(id `negTable)
      req rep (Cleap.Bridge.LineMember.source $(id `negQuery).body))) (bundle := true)
  -- R4.4 (S8, S9; Fable's ruling 1 on R4 §2): the source of generated witnesses, from the
  -- selection law read off the opened body; its completeness lemma where the law applies.
  addGenDefT tableCmd (q ++ `witness?)
    (← `(Cleap.Bridge.NegTable.WitnessSource $(id `negQuery).body))
    (← `(Cleap.Bridge.LineMember.anySource $(id `negQuery).body)) (bundle := true)
  let lawE ← instantiateMVars (← Term.elabTerm
    (← `(Cleap.Bridge.WitnessLaw.applies ($(id `negQuery)).body)) none)
  let lawApplies := (← withTransparency .all (whnf lawE)).isConstOf ``Bool.true
  if lawApplies then
    addGenClaim tableCmd (q ++ `witness?_complete)
      (← `(∀ (input : Cleap.Bridge.NegTable.Inp _),
        Cleap.Bridge.NegTable.EnvTotal (Cleap.Bridge.NegTable.Inp.env input) →
        ($(id `witness?) input = none ↔
          ¬ ∃ v, Cleap.Source.Total v ∧
            Cleap.Source.Derives (Cleap.Bridge.NegTable.Inp.env input) $(id `negQuery).body v)))
      (← `(fun _ h => Cleap.Bridge.LineMember.anySource_complete (by decide) (by decide) h))
  addGenDefT tableCmd (q ++ `replyAny)
    (← `((req : Cleap.Bridge.NegTable.AnyRequest $(id `negQuery).body) →
      (rep : Cleap.Bridge.NegTable.RunReport $(id `ctx) $(id `L)) →
      Cleap.Bridge.NegTable.AnyAnswer $(id `negChecker) $(id `negQuery) $(id `negTable) req _ rep))
    (← `(fun req rep => Cleap.Bridge.NegTable.replyAny $(id `negChecker) $(id `negQuery)
      $(id `negTable) req rep $(id `witness?))) (bundle := true)
  let env ← getEnv
  let added := (tableNames q ++ (if rc.kind matches .selection then selectionNames q else [])).filter
    env.contains
  let lawTwoE ← instantiateMVars (← Term.elabTerm
    (← `(Cleap.Bridge.WitnessLaw.appliesTwo ($(id `negQuery)).body)) none)
  let two := (← withTransparency .all (whnf lawTwoE)).isConstOf ``Bool.true
  -- Step M7.2 (X3): elsewhere, the least numbers that satisfy the guards, where the result is a sum.
  let leastE ← instantiateMVars (← Term.elabTerm
    (← `(Cleap.Bridge.AnyWitness.sumBody ($(id `negQuery)).body)) none)
  let leastApplies := (← withTransparency .all (whnf leastE)).isConstOf ``Bool.true
  -- Step M5.5 (X9): the readable existence theorem of the same selection, beside the executable
  -- witness.
  let exLine : MessageData := if env.contains (q ++ `exists_iff) then
      m!"; readable, on the same selection: {.ofConstName (q ++ `exists_iff)}, \
        {.ofConstName (q ++ `endpoint_mem)}" else m!""
  let witLine : MessageData := if two then
      m!"witness: {q ++ `witness?}, generated from the source's selection law for two private unknowns \
        that no guard relates (the result at the lower endpoint of each one's interval, checked), \
        passed to {q ++ `replyAny} after a supplied one; {q ++ `witness?_complete}: at a total input it \
        returns nothing exactly when there is no result"
    else if lawApplies then
      m!"witness: {q ++ `witness?}, generated from the source's selection law (the result at the lower \
        endpoint of the private unknown's interval, checked), passed to {q ++ `replyAny} after a supplied one; \
        {q ++ `witness?_complete}: at a total input it returns nothing exactly when there is no result{exLine}"
    else if choices then
      m!"witness: {q ++ `witness?}, the result of the first alternative whose guards have \
        a least solution, at those private numbers (found by raising them from zero, then checked), passed to \
        {q ++ `replyAny} after a supplied one; nothing found says nothing by itself, so \
        {q ++ `witness?_complete} is not emitted"
    else if leastApplies then
      m!"witness: {q ++ `witness?}, the result at the least private numbers that satisfy the guards \
        (found by raising them from zero, then checked), passed to {q ++ `replyAny} after a supplied one; \
        nothing found says nothing by itself, so {q ++ `witness?_complete} is not emitted"
    else
      m!"witness: {q ++ `witness?}, from the source's selection law, which does not apply to this body \
        (it reads `let y := free; atoms; R` over one private number, or over two that no atom \
        relates); generates nothing, so \
        {q ++ `witness?_complete} is not emitted"
  let recLine : MessageData := match rc.kind with
    | .pair => m!"read from the graph's record: {rc.env}, {rc.real} (the joint readers are not rebuilt)"
    | .selection => m!"read from the graph's record: the selection {rc.pubs} and the opened body \
        {rc.body} (the query is built from them, NegQuery.ofNumSel: each public value on its root, \
        the environment the positive side's)"
  return m!"{tableCmd} {q}: rules {seen} (declared roots; the specification's negative evidence is \
    \"an admissible certificate whose root is in the table holds at the input\")\n\
    a table selects roots: subproofs come from the library's rules ({libNames.map (·.1)}), \
    enabled or not\n\
    checker: {chkDesc}\n\
    {recLine}\n\
    {witLine}\n\
    {match valueNote with | some n => m!"{n}\n" | none => m!""}claims: {q ++ `negSound} (negSound), {q ++ `negCoversRules} (coversRules), registered against \
    {q ++ `negSpec}, about the run {q ++ `negRun}; refComplete is not registered (not proved for \
    this table)\n\
    added: {added}"

/-- `#logic_neg_table q rules [r, …]`, optionally with a supplied checker. -/
syntax (name := logicNegTable) "#logic_neg_table " ident &" rules " "[" ident,* "]"
  (&" hints " term:max)?
  (&" checker " term:max &" sound " term:max (&" exact " term:max term:max)?)? : command

@[command_elab logicNegTable] def elabLogicNegTable : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (Cleap.Meta.PairGen.queryOf stx[1])
  let rules := stx[4].getSepArgs.map (·.getId)
  let hints? : Option Term := if stx[6].isNone then none else some ⟨stx[6][1]⟩
  let sup? : Option (Term × Term × Option (Term × Term)) :=
    if stx[7].isNone then none
    else
      let c := stx[7]
      some (⟨c[1]⟩, ⟨c[3]⟩, if c[4].isNone then none else some (⟨c[4][1]⟩, ⟨c[4][2]⟩))
  -- One report in both modes (step U1.3 covers the graph and claims commands only).
  atomically do
    let m ← runTable q rules sup? hints?
    return { long := m, short := m }

/-! ## `#logic_neg_show e`: what a user reads of an answer

The generated declarations are not compiled, so an answer is not `#eval`ed. The command reads the
whole reply by reduction, as one record, and the kernel confirms it by an equation and evidence (step M81A,
`Cleap.Bridge.NegShow`). Nothing is kept.

The readers and the syntax of single parts below serve `#logic_neg_confirm` (`M19Confirm`), `M48Read`,
and the scripts that time this command as it was before. -/

/-- Whether the kernel decides `stmt` true (in a dry run: the auxiliary lemma is not kept). -/
def kernelDecides (stmt : Term) : Command.CommandElabM Bool :=
  Cleap.Meta.Atomic.dryRun do
    try
      Command.liftTermElabM do
        let ty ← Term.withoutErrToSorry do
          let t ← Term.elabType stmt
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars t
        if ty.hasSyntheticSorry || ty.hasMVar then return false
        -- An equation is decided by its type's instance. Asking for `Decidable (a = b)` itself makes
        -- Lean 4.36 compare the types of `a` and `b` without unfolding, and a certificate's type is
        -- `L.Cert` in the one and the sum it stands for in the other.
        -- A list of tuples needs a larger instance than Lean's default size (128) allows on that way.
        let inst ← withOptions (synthInstance.maxSize.set · 1024) do match ty.eq? with
          | some (T, a, b) => pure <| mkApp2 (← synthInstance (← mkAppM ``DecidableEq #[T])) a b
          | none => synthInstance (← mkAppM ``Decidable #[ty])
        let v := mkApp3 (.const ``of_decide_eq_true []) ty inst (← mkEqRefl (.const ``true []))
        addDecl (.thmDecl { name := `_kernelDecides, levelParams := [], type := ty, value := v })
        return true
    catch _ => return false

open Cleap.Bridge.AbsCases (RootX) in
/-- A root of the extended library read off a term, by reduction. -/
def readRootX (e : Expr) : MetaM (Option RootX) := do
  let e ← withTransparency .all (whnf e)
  let some n := e.constName? | return none
  return RootX.all.find? fun r => n == ``Cleap.Bridge.AbsCases.RootX ++ .mkSimple r.label

open Cleap.Bridge.AbsCases (RootX) in
open Cleap.Bridge.ValRule (ValRoot) in
/-- A root of the command's library (`libXV`) read off a term, by reduction. -/
def readRoot (e : Expr) : MetaM (Option (RootX ⊕ ValRoot)) := do
  let e ← withTransparency .all (whnf e)
  if e.isAppOfArity ``Sum.inl 3 then return (← readRootX e.appArg!).map .inl
  if e.isAppOfArity ``Sum.inr 3 then
    let x ← withTransparency .all (whnf e.appArg!)
    if x.isConstOf ``Cleap.Bridge.ValRule.ValRoot.valueGuard then return some (.inr .valueGuard)
    if x.isConstOf ``Cleap.Bridge.ValRule.ValRoot.outsideImage then return some (.inr .outsideImage)
    if x.isConstOf ``Cleap.Bridge.ValRule.ValRoot.fibreCover then return some (.inr .fibreCover)
    if x.isConstOf ``Cleap.Bridge.ValRule.ValRoot.valueClash then return some (.inr .valueClash)
    if x.isConstOf ``Cleap.Bridge.ValRule.ValRoot.guardsClash then return some (.inr .guardsClash)
    if x.isConstOf ``Cleap.Bridge.ValRule.ValRoot.alternatives then return some (.inr .alternatives)
  return none

/-- An integer read off a term, by reduction. -/
def readInt (e : Expr) : MetaM (Option Int) := do
  let e ← withTransparency .all (whnf e)
  if e.isAppOfArity ``Int.ofNat 1 then return (← readNat e.appArg!).map Int.ofNat
  if e.isAppOfArity ``Int.negSucc 1 then return (← readNat e.appArg!).map Int.negSucc
  return none

/-- A list of integers read off a term, by reduction (`fuel` bounds its length). -/
def readInts : Nat → Expr → MetaM (Option (List Int))
  | 0, _ => depthExceeded
  | fuel + 1, e => do
    let e ← withTransparency .all (whnf e)
    if e.isAppOfArity ``List.nil 1 then return some []
    unless e.isAppOfArity ``List.cons 3 do return none
    let some x ← readInt e.appFn!.appArg! | return none
    let some xs ← readInts fuel e.appArg! | return none
    return some (x :: xs)

open Cleap.Bridge.AbsCases (CertX) in
/-- A certificate of the extended library read off a term, by reduction (`fuel` bounds the depth;
reaching it is an error, `depthExceeded`). -/
def readCertX : Nat → Expr → MetaM (Option CertX)
  | 0, _ => depthExceeded
  | fuel + 1, e => do
    let e ← withTransparency .all (whnf e)
    let some n := e.getAppFn.constName? | return none
    let args := e.getAppArgs
    let sub (i : Nat) : MetaM (Option CertX) := readCertX fuel args[i]!
    let c := ``Cleap.Bridge.AbsCases.CertX
    if n == c ++ `guardAtom then return some .guardAtom
    if n == c ++ `guardProjAtom then return some .guardProjAtom
    if n == c ++ `guardProj then return some .guardProj
    if n == c ++ `fail then return some .fail
    if n == c ++ `guardJoint then return some .guardJoint
    if n == c ++ `choice then
      let (some l, some r) := (← sub 0, ← sub 1) | return none
      return some (.choice l r)
    if n == c ++ `letCases then
      let (some l, some r) := (← sub 0, ← sub 1) | return none
      return some (.letCases l r)
    let one (k : CertX → CertX) : MetaM (Option CertX) := return (← sub 0).map k
    if n == c ++ `guardBody then return ← one .guardBody
    if n == c ++ `letFree then return ← one .letFree
    if n == c ++ `caseZero then return ← one .caseZero
    if n == c ++ `caseSucc then return ← one .caseSucc
    if n == c ++ `pairFst then return ← one .pairFst
    if n == c ++ `pairSnd then return ← one .pairSnd
    if n == c ++ `freeN then
      let (some k, some ls) := (← readNat args[0]!, ← readInts readDepth args[1]!) | return none
      return some (.freeN k ls)
    if n == c ++ `parity then
      let (some k, some i, some d) := (← readNat args[0]!, ← readNat args[1]!, ← readInt args[2]!)
        | return none
      return some (.parity k i d)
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

/-- An end of a piece read off a term, by reduction (step M5). -/
def readEnd (e : Expr) : MetaM (Option Cleap.Bridge.SumFibre.End) := do
  let e ← withTransparency .all (whnf e)
  unless e.isAppOfArity ``Cleap.Bridge.SumFibre.End.mk 3 do return none
  let args := e.getAppArgs
  let term (p : Expr) : MetaM (Option (Int × Nat)) := do
    let p ← withTransparency .all (whnf p)
    unless p.isAppOfArity ``Prod.mk 4 do return none
    let (some c, some i) := (← readInt p.appFn!.appArg!, ← readNat p.appArg!) | return none
    return some (c, i)
  let some cv ← readInt args[0]! | return none
  let some ts ← readList term readDepth args[1]! | return none
  let some k ← readInt args[2]! | return none
  return some ⟨cv, ts, k⟩

/-- A piece of a cover read off a term, by reduction (step M5). -/
def readPiece (e : Expr) : MetaM (Option Cleap.Bridge.SumFibre.Piece) := do
  let e ← withTransparency .all (whnf e)
  unless e.isAppOfArity ``Cleap.Bridge.SumFibre.Piece.mk 3 do return none
  let args := e.getAppArgs
  let (some lo, some hi, some g) := (← readEnd args[0]!, ← readEnd args[1]!, ← readNat args[2]!)
    | return none
  return some ⟨lo, hi, g⟩

/-- A truth value read off a term, by reduction. -/
def readBool (e : Expr) : MetaM (Option Bool) := do
  let e ← withTransparency .all (whnf e)
  if e.isConstOf ``Bool.true then return some true
  if e.isConstOf ``Bool.false then return some false
  return none

/-- A list of numbers read off a term, by reduction. -/
def readNats (e : Expr) : MetaM (Option (List Nat)) := readList readNat readDepth e

open Cleap.Bridge.LeastPoint (Step) in
/-- A node of a tree of cases read off a term, by reduction (step M9.2). -/
def readStep (e : Expr) : MetaM (Option Step) := do
  let x ← withTransparency .all (whnf e)
  if x.isConstOf ``Step.climb then return some .climb
  let args := x.getAppArgs
  if x.isAppOfArity ``Step.cycle 2 then
    let (some b, some is) := (← readNat args[0]!, ← readNats args[1]!) | return none
    return some (.cycle b is)
  unless x.isAppOfArity ``Step.split 2 do return none
  let (some i, some b) := (← readNat args[0]!, ← readBool args[1]!) | return none
  return some (.split i b)

/-- The nodes of a tree of cases read off a term, by reduction. -/
def readSteps (e : Expr) : MetaM (Option (List Cleap.Bridge.LeastPoint.Step)) := readList readStep readDepth e

open Cleap.Bridge.ValRule (LineCert) in
/-- A line's certificate read off a term, by reduction (step M7.3). -/
def readLineCert (e : Expr) : MetaM (Option LineCert) := do
  let x ← withTransparency .all (whnf e)
  let c := ``Cleap.Bridge.ValRule.LineCert
  if x.isConstOf (c ++ `valueGuard) then return some .valueGuard
  if x.isConstOf (c ++ `outsideImage) then return some .outsideImage
  if x.isAppOfArity (c ++ `fibreCover) 1 then
    return (← readList readPiece readDepth x.appArg!).map .fibreCover
  if x.isAppOfArity (c ++ `guardsTree) 1 then return (← readSteps x.appArg!).map .guardsTree
  if x.isAppOfArity (c ++ `valueTree) 1 then return (← readSteps x.appArg!).map .valueTree
  let atValue := x.isAppOfArity (c ++ `valueClash) 2
  let cycle := x.isAppOfArity (c ++ `guardsCycle) 2
  unless atValue || cycle || x.isAppOfArity (c ++ `guardsClash) 2 do return none
  let (some g, some us) := (← readNat x.appFn!.appArg!, ← readList readNat readDepth x.appArg!) | return none
  return some (if atValue then .valueClash g us else if cycle then .guardsCycle g us else .guardsClash g us)

open Cleap.Bridge.AbsCases (CertX) in
open Cleap.Bridge.ValRule (ValCert) in
/-- A certificate of the command's library read off a term, by reduction. -/
def readCert (fuel : Nat) (e : Expr) : MetaM (Option (CertX ⊕ ValCert)) := do
  let e ← withTransparency .all (whnf e)
  if e.isAppOfArity ``Sum.inl 3 then return (← readCertX fuel e.appArg!).map .inl
  if e.isAppOfArity ``Sum.inr 3 then
    let x ← withTransparency .all (whnf e.appArg!)
    if x.isConstOf ``Cleap.Bridge.ValRule.ValCert.valueGuard then return some (.inr .valueGuard)
    if x.isConstOf ``Cleap.Bridge.ValRule.ValCert.outsideImage then return some (.inr .outsideImage)
    if x.isAppOfArity ``Cleap.Bridge.ValRule.ValCert.fibreCover 1 then
      return (← readList readPiece readDepth x.appArg!).map fun ps => .inr (.fibreCover ps)
    if x.isAppOfArity ``Cleap.Bridge.ValRule.ValCert.guardsTree 1 then
      return (← readSteps x.appArg!).map fun ss => .inr (.guardsTree ss)
    if x.isAppOfArity ``Cleap.Bridge.ValRule.ValCert.valueTree 1 then
      return (← readSteps x.appArg!).map fun ss => .inr (.valueTree ss)
    let atValue := x.isAppOfArity ``Cleap.Bridge.ValRule.ValCert.valueClash 2
    let cycle := x.isAppOfArity ``Cleap.Bridge.ValRule.ValCert.guardsCycle 2
    if atValue || cycle || x.isAppOfArity ``Cleap.Bridge.ValRule.ValCert.guardsClash 2 then
      let (some g, some us) := (← readNat x.appFn!.appArg!, ← readList readNat readDepth x.appArg!)
        | return none
      return some (.inr (if atValue then .valueClash g us else if cycle then .guardsCycle g us
        else .guardsClash g us))
    if x.isAppOfArity ``Cleap.Bridge.ValRule.ValCert.alternatives 1 then
      return (← readList readLineCert readDepth x.appArg!).map fun cs => .inr (.alternatives cs)
  return none

/-- A value read off a term, by reduction: its syntax and its text (`valText`). -/
def readVal : Nat → Expr → MetaM (Option (Term × String))
  | 0, _ => depthExceeded
  | fuel + 1, e => do
    let e ← withTransparency .all (whnf e)
    let some n := e.getAppFn.constName? | return none
    let args := e.getAppArgs
    let v := ``Cleap.Source.Val
    if n == v ++ `bot then return some (← `(Cleap.Source.Val.bot), "⊥")
    if n == v ++ `zero then return some (← `(Cleap.Source.Val.zero), "0b")
    if n == v ++ `one then return some (← `(Cleap.Source.Val.one), "1b")
    if n == v ++ `nzero then return some (← `(Cleap.Source.Val.nzero), "0")
    if n == v ++ `succ then
      let some (t, txt) ← readVal fuel args[0]! | return none
      -- the text of `valText`: a numeral, or `⊥ + k` above an undefined number
      let txt' := match txt.toNat?, txt == "⊥", (txt.drop 4).toNat? with
        | some k, _, _ => toString (k + 1)
        | none, true, _ => "⊥ + 1"
        | none, false, some k => s!"⊥ + {k + 1}"
        | none, false, none => s!"{txt} + 1"
      return some (← `(Cleap.Source.Val.succ $t), txt')
    if n == v ++ `pair then
      let (some (l, lt), some (r, rt)) := (← readVal fuel args[2]!, ← readVal fuel args[3]!)
        | return none
      return some (← `(Cleap.Source.Val.pair $l $r), s!"({lt}, {rt})")
    return none

/-- An integer as syntax. -/
def intStx (i : Int) : Term :=
  if 0 ≤ i then Unhygienic.run `(($(Syntax.mkNumLit (toString i.toNat)) : Int))
  else Unhygienic.run `((-$(Syntax.mkNumLit (toString i.natAbs)) : Int))

/-- A natural number as syntax. -/
def natStx (n : Nat) : Term := Syntax.mkNumLit (toString n)

/-- An end as syntax (step M5). -/
def endStx (e : Cleap.Bridge.SumFibre.End) : Term :=
  let ts := e.ts.map fun (c, i) => Unhygienic.run `(($(intStx c), $(natStx i)))
  Unhygienic.run `(Cleap.Bridge.SumFibre.End.mk $(intStx e.cv) [$(ts.toArray),*] $(intStx e.k))

/-- A piece as syntax (step M5). -/
def pieceStx (p : Cleap.Bridge.SumFibre.Piece) : Term :=
  Unhygienic.run `(Cleap.Bridge.SumFibre.Piece.mk $(endStx p.lo) $(endStx p.hi) $(natStx p.guard))

open Cleap.Bridge.AbsCases (CertX) in
/-- A certificate of the extended library as syntax. -/
def certStxX : CertX → Term
  | .choice l r => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.choice $(certStxX l) $(certStxX r))
  | .letCases l r => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.letCases $(certStxX l) $(certStxX r))
  | .guardBody c => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.guardBody $(certStxX c))
  | .letFree c => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.letFree $(certStxX c))
  | .caseZero c => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.caseZero $(certStxX c))
  | .caseSucc c => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.caseSucc $(certStxX c))
  | .pairFst c => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.pairFst $(certStxX c))
  | .pairSnd c => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.pairSnd $(certStxX c))
  | .guardAtom => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.guardAtom)
  | .guardProjAtom => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.guardProjAtom)
  | .guardProj => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.guardProj)
  | .fail => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.fail)
  | .guardJoint => Unhygienic.run `(Cleap.Bridge.AbsCases.CertX.guardJoint)
  | .freeN n ls => Unhygienic.run
      `(Cleap.Bridge.AbsCases.CertX.freeN $(Syntax.mkNumLit (toString n)) [$((ls.map intStx).toArray),*])
  | .parity n i d => Unhygienic.run
      `(Cleap.Bridge.AbsCases.CertX.parity $(Syntax.mkNumLit (toString n))
        $(Syntax.mkNumLit (toString i)) $(intStx d))

/-- A truth value as syntax. -/
def boolStx (b : Bool) : Term := if b then mkCIdent ``Bool.true else mkCIdent ``Bool.false

/-- A list of numbers as syntax. -/
def natsStx (us : List Nat) : Term := Unhygienic.run `([$((us.map natStx).toArray),*])

/-- The nodes of a tree of cases as syntax (step M9.2). -/
def stepsStx (ss : List Cleap.Bridge.LeastPoint.Step) : Term :=
  let one : Cleap.Bridge.LeastPoint.Step → Term
    | .climb => mkCIdent ``Cleap.Bridge.LeastPoint.Step.climb
    | .cycle b is => Unhygienic.run `(Cleap.Bridge.LeastPoint.Step.cycle $(natStx b) $(natsStx is))
    | .split i b => Unhygienic.run `(Cleap.Bridge.LeastPoint.Step.split $(natStx i) $(boolStx b))
  Unhygienic.run `(([$((ss.map one).toArray),*] : List Cleap.Bridge.LeastPoint.Step))

/-- A line's certificate as syntax (step M7.3). -/
def lineCertStx : Cleap.Bridge.ValRule.LineCert → Term
  | .valueGuard => Unhygienic.run `(Cleap.Bridge.ValRule.LineCert.valueGuard)
  | .outsideImage => Unhygienic.run `(Cleap.Bridge.ValRule.LineCert.outsideImage)
  | .fibreCover ps => Unhygienic.run `(Cleap.Bridge.ValRule.LineCert.fibreCover [$((ps.map pieceStx).toArray),*])
  | .valueClash g us => Unhygienic.run
      `(Cleap.Bridge.ValRule.LineCert.valueClash $(natStx g) [$((us.map natStx).toArray),*])
  | .guardsClash g us => Unhygienic.run
      `(Cleap.Bridge.ValRule.LineCert.guardsClash $(natStx g) [$((us.map natStx).toArray),*])
  | .guardsCycle b is => Unhygienic.run
      `(Cleap.Bridge.ValRule.LineCert.guardsCycle $(natStx b) [$((is.map natStx).toArray),*])
  | .guardsTree ss => Unhygienic.run `(Cleap.Bridge.ValRule.LineCert.guardsTree $(stepsStx ss))
  | .valueTree ss => Unhygienic.run `(Cleap.Bridge.ValRule.LineCert.valueTree $(stepsStx ss))

open Cleap.Bridge.AbsCases (CertX) in
open Cleap.Bridge.ValRule (ValCert) in
/-- A certificate of the command's library as syntax. -/
def certStx : CertX ⊕ ValCert → Term
  | .inl c => Unhygienic.run `((Sum.inl $(certStxX c) : Cleap.Bridge.ValRule.libXV.Cert))
  | .inr .valueGuard => Unhygienic.run
      `((Sum.inr Cleap.Bridge.ValRule.ValCert.valueGuard : Cleap.Bridge.ValRule.libXV.Cert))
  | .inr .outsideImage => Unhygienic.run
      `((Sum.inr Cleap.Bridge.ValRule.ValCert.outsideImage : Cleap.Bridge.ValRule.libXV.Cert))
  | .inr (.fibreCover ps) => Unhygienic.run
      `((Sum.inr (Cleap.Bridge.ValRule.ValCert.fibreCover [$((ps.map pieceStx).toArray),*]) :
        Cleap.Bridge.ValRule.libXV.Cert))
  | .inr (.valueClash g us) => Unhygienic.run
      `((Sum.inr (Cleap.Bridge.ValRule.ValCert.valueClash $(natStx g) [$((us.map natStx).toArray),*]) :
        Cleap.Bridge.ValRule.libXV.Cert))
  | .inr (.guardsClash g us) => Unhygienic.run
      `((Sum.inr (Cleap.Bridge.ValRule.ValCert.guardsClash $(natStx g) [$((us.map natStx).toArray),*]) :
        Cleap.Bridge.ValRule.libXV.Cert))
  | .inr (.guardsCycle b is) => Unhygienic.run
      `((Sum.inr (Cleap.Bridge.ValRule.ValCert.guardsCycle $(natStx b) [$((is.map natStx).toArray),*]) :
        Cleap.Bridge.ValRule.libXV.Cert))
  | .inr (.guardsTree ss) => Unhygienic.run
      `((Sum.inr (Cleap.Bridge.ValRule.ValCert.guardsTree $(stepsStx ss)) : Cleap.Bridge.ValRule.libXV.Cert))
  | .inr (.valueTree ss) => Unhygienic.run
      `((Sum.inr (Cleap.Bridge.ValRule.ValCert.valueTree $(stepsStx ss)) : Cleap.Bridge.ValRule.libXV.Cert))
  | .inr (.alternatives cs) => Unhygienic.run
      `((Sum.inr (Cleap.Bridge.ValRule.ValCert.alternatives [$((cs.map lineCertStx).toArray),*]) :
        Cleap.Bridge.ValRule.libXV.Cert))

open Cleap.Bridge.AbsCases (RootX) in
open Cleap.Bridge.ValRule (ValRoot) in
/-- A root of the command's library as syntax. -/
def rootStx : RootX ⊕ ValRoot → Term
  | .inl r => Unhygienic.run
      `((Sum.inl $(mkIdent (``Cleap.Bridge.AbsCases.RootX ++ .mkSimple r.label)) : Cleap.Bridge.ValRule.libXV.Root))
  | .inr .valueGuard => Unhygienic.run
      `((Sum.inr Cleap.Bridge.ValRule.ValRoot.valueGuard : Cleap.Bridge.ValRule.libXV.Root))
  | .inr .outsideImage => Unhygienic.run
      `((Sum.inr Cleap.Bridge.ValRule.ValRoot.outsideImage : Cleap.Bridge.ValRule.libXV.Root))
  | .inr .fibreCover => Unhygienic.run
      `((Sum.inr Cleap.Bridge.ValRule.ValRoot.fibreCover : Cleap.Bridge.ValRule.libXV.Root))
  | .inr .valueClash => Unhygienic.run
      `((Sum.inr Cleap.Bridge.ValRule.ValRoot.valueClash : Cleap.Bridge.ValRule.libXV.Root))
  | .inr .guardsClash => Unhygienic.run
      `((Sum.inr Cleap.Bridge.ValRule.ValRoot.guardsClash : Cleap.Bridge.ValRule.libXV.Root))
  | .inr .alternatives => Unhygienic.run
      `((Sum.inr Cleap.Bridge.ValRule.ValRoot.alternatives : Cleap.Bridge.ValRule.libXV.Root))

open Cleap.Bridge.NegTable (Gaps) in
open Cleap.Bridge.AbsCases (RootX) in
open Cleap.Bridge.ValRule (ValRoot) in
/-- The searches inexact here (Z2) as syntax. -/
def gapsStx (g : Gaps (RootX ⊕ ValRoot)) : Term :=
  let roots : Term := match g.roots with
    | none => Unhygienic.run `(none)
    | some rs => Unhygienic.run `(some [$((rs.map rootStx).toArray),*])
  Unhygienic.run `((⟨$(Syntax.mkStrLit g.checker), $roots⟩ : Cleap.Bridge.NegTable.Gaps Cleap.Bridge.ValRule.libXV.Root))

open Cleap.Bridge.NegTable (Status) in
open Cleap.Bridge.AbsCases (CertX RootX) in
open Cleap.Bridge.ValRule (ValCert ValRoot) in
/-- A status as syntax. -/
def statusStx : Status (CertX ⊕ ValCert) (RootX ⊕ ValRoot) → Term
  | .hasResult v us => Unhygienic.run
      `(Cleap.Bridge.NegTable.Status.hasResult $(natStx v) [$((us.map natStx).toArray),*])
  | .certified c .notAsked => Unhygienic.run
      `(Cleap.Bridge.NegTable.Status.certified $(certStx c) .notAsked)
  | .certified c (.exact all) => Unhygienic.run
      `(Cleap.Bridge.NegTable.Status.certified $(certStx c) (.exact [$((all.map certStx).toArray),*]))
  | .certified c (.inexact all) => Unhygienic.run
      `(Cleap.Bridge.NegTable.Status.certified $(certStx c) (.inexact [$((all.map certStx).toArray),*]))
  | .excluded => Unhygienic.run `(Cleap.Bridge.NegTable.Status.excluded)
  | .excludedUnknown g => Unhygienic.run `(Cleap.Bridge.NegTable.Status.excludedUnknown $(gapsStx g))
  | .noRule => Unhygienic.run `(Cleap.Bridge.NegTable.Status.noRule)
  | .noCertificate g => Unhygienic.run `(Cleap.Bridge.NegTable.Status.noCertificate $(gapsStx g))
  | .unattainable => Unhygienic.run `(Cleap.Bridge.NegTable.Status.unattainable)
  | .notTotal => Unhygienic.run `(Cleap.Bridge.NegTable.Status.notTotal)

open Cleap.Bridge.NegTable (AnyStatus) in
open Cleap.Bridge.AbsCases (CertX RootX) in
open Cleap.Bridge.ValRule (ValCert ValRoot) in
/-- An absence status as syntax (a value as its syntax). -/
def anyStatusStx : AnyStatus (CertX ⊕ ValCert) (RootX ⊕ ValRoot) (Term × String) → Term
  | .absent c => Unhygienic.run `(Cleap.Bridge.NegTable.AnyStatus.absent $(certStx c))
  | .hasResult (v, _) .supplied => Unhygienic.run `(Cleap.Bridge.NegTable.AnyStatus.hasResult $v .supplied)
  | .hasResult (v, _) (.generated .oneUnknown) =>
    Unhygienic.run `(Cleap.Bridge.NegTable.AnyStatus.hasResult $v (.generated .oneUnknown))
  | .hasResult (v, _) (.generated .twoUnknowns) =>
    Unhygienic.run `(Cleap.Bridge.NegTable.AnyStatus.hasResult $v (.generated .twoUnknowns))
  | .hasResult (v, _) (.generated (.leastNumbers us)) =>
    Unhygienic.run `(Cleap.Bridge.NegTable.AnyStatus.hasResult $v
      (.generated (.leastNumbers [$((us.map natStx).toArray),*])))
  | .hasResult (v, _) (.generated (.sharedNumbers us)) =>
    Unhygienic.run `(Cleap.Bridge.NegTable.AnyStatus.hasResult $v
      (.generated (.sharedNumbers [$((us.map natStx).toArray),*])))
  | .noRule => Unhygienic.run `(Cleap.Bridge.NegTable.AnyStatus.noRule)
  | .noCertificate g => Unhygienic.run `(Cleap.Bridge.NegTable.AnyStatus.noCertificate $(gapsStx g))
  | .unattainable => Unhygienic.run `(Cleap.Bridge.NegTable.AnyStatus.unattainable)
  | .notTotal => Unhygienic.run `(Cleap.Bridge.NegTable.AnyStatus.notTotal)

/-- A string read off a term, by reduction: a literal. -/
def readString (e : Expr) : MetaM (Option String) := do
  let e ← withTransparency .all (whnf e)
  if let .lit (.strVal s) := e then return some s
  return none

open Cleap.Bridge.NegTable (Gaps) in
open Cleap.Bridge.AbsCases (RootX) in
open Cleap.Bridge.ValRule (ValRoot) in
/-- The searches inexact here (Z2) read off a term, by reduction. -/
def readGaps (e : Expr) : MetaM (Option (Gaps (RootX ⊕ ValRoot))) := do
  let e ← withTransparency .all (whnf e)
  unless e.isAppOfArity ``Cleap.Bridge.NegTable.Gaps.mk 3 do return none
  let args := e.getAppArgs
  let some checker ← readString args[1]! | return none
  let o ← withTransparency .all (whnf args[2]!)
  if o.isAppOfArity ``Option.none 1 then return some ⟨checker, none⟩
  unless o.isAppOfArity ``Option.some 2 do return none
  let some rs ← readList readRoot readDepth o.appArg! | return none
  return some ⟨checker, some rs⟩

open Cleap.Bridge.NegTable (Status) in
open Cleap.Bridge.AbsCases (CertX RootX) in
open Cleap.Bridge.ValRule (ValCert ValRoot) in
/-- A status read off a term, by reduction. -/
def readStatus (e : Expr) : MetaM (Option (Status (CertX ⊕ ValCert) (RootX ⊕ ValRoot))) := do
  let e ← withTransparency .all (whnf e)
  let some n := e.getAppFn.constName? | return none
  let s := ``Cleap.Bridge.NegTable.Status
  if n == s ++ `hasResult then
    let args := e.getAppArgs
    let (some v, some us) := (← readNat args[2]!, ← readList readNat readDepth args[3]!) | return none
    return some (.hasResult v us)
  if n == s ++ `certified then
    let args := e.getAppArgs
    let some c ← readCert readDepth args[2]! | return none
    let l ← withTransparency .all (whnf args[3]!)
    let some ln := l.getAppFn.constName? | return none
    let ls := ``Cleap.Bridge.NegTable.Listing
    if ln == ls ++ `notAsked then return some (.certified c .notAsked)
    let some all ← readList (readCert readDepth) readDepth l.appArg! | return none
    if ln == ls ++ `exact then return some (.certified c (.exact all))
    if ln == ls ++ `inexact then return some (.certified c (.inexact all))
    return none
  if n == s ++ `excluded then return some .excluded
  if n == s ++ `excludedUnknown then return (← readGaps e.appArg!).map .excludedUnknown
  if n == s ++ `noRule then return some .noRule
  if n == s ++ `noCertificate then return (← readGaps e.appArg!).map .noCertificate
  if n == s ++ `unattainable then return some .unattainable
  if n == s ++ `notTotal then return some .notTotal
  return none

open Cleap.Bridge.NegTable (AnyStatus) in
open Cleap.Bridge.AbsCases (CertX RootX) in
open Cleap.Bridge.ValRule (ValCert ValRoot) in
/-- An absence status read off a term, by reduction (a value as its syntax and text). -/
def readAnyStatus (e : Expr) : MetaM (Option (AnyStatus (CertX ⊕ ValCert) (RootX ⊕ ValRoot) (Term × String))) := do
  let e ← withTransparency .all (whnf e)
  let some n := e.getAppFn.constName? | return none
  let s := ``Cleap.Bridge.NegTable.AnyStatus
  let args := e.getAppArgs
  if n == s ++ `absent then return (← readCert readDepth args[3]!).map .absent
  if n == s ++ `hasResult then
    let p ← withTransparency .all (whnf args[4]!)
    let prov : Option Cleap.Bridge.NegTable.Provenance ←
      if p.isConstOf ``Cleap.Bridge.NegTable.Provenance.supplied then pure (some .supplied)
      else if p.isAppOfArity ``Cleap.Bridge.NegTable.Provenance.generated 1 then
        -- The law is the witness's own (step M6.4, X5).
        let l ← withTransparency .all (whnf p.appArg!)
        if l.isConstOf ``Cleap.Bridge.NegTable.SelectionLaw.oneUnknown then
          pure (some (.generated .oneUnknown))
        else if l.isConstOf ``Cleap.Bridge.NegTable.SelectionLaw.twoUnknowns then
          pure (some (.generated .twoUnknowns))
        else if l.isAppOfArity ``Cleap.Bridge.NegTable.SelectionLaw.leastNumbers 1 then
          pure ((← readList readNat readDepth l.appArg!).map fun us => .generated (.leastNumbers us))
        else if l.isAppOfArity ``Cleap.Bridge.NegTable.SelectionLaw.sharedNumbers 1 then
          pure ((← readList readNat readDepth l.appArg!).map fun us => .generated (.sharedNumbers us))
        else pure none
      else pure none
    let some prov := prov | return none
    return (← readVal readDepth args[3]!).map (.hasResult · prov)
  if n == s ++ `noRule then return some .noRule
  if n == s ++ `noCertificate then return (← readGaps e.appArg!).map .noCertificate
  if n == s ++ `unattainable then return some .unattainable
  if n == s ++ `notTotal then return some .notTotal
  return none

/-- An atom at an environment read off a term, by reduction: its syntax and its data (M4.1). -/
def readAtomAt (e : Expr) : MetaM (Option (Term × Cleap.Bridge.ValRule.AtomAt)) := do
  let e ← withTransparency .all (whnf e)
  unless e.isAppOfArity ``Cleap.Bridge.ValRule.AtomAt.mk 4 do return none
  let args := e.getAppArgs
  let r ← withTransparency .all (whnf args[0]!)
  let rel? : Option Cleap.Source.Rel :=
    if r.isConstOf ``Cleap.Source.Rel.le then some .le
    else if r.isConstOf ``Cleap.Source.Rel.eq then some .eq else none
  let some rel := rel? | return none
  let readTerm (p : Expr) : MetaM (Option (Int × Option Nat)) := do
    let p ← withTransparency .all (whnf p)
    unless p.isAppOfArity ``Prod.mk 4 do return none
    let some c ← readInt p.appFn!.appArg! | return none
    let o ← withTransparency .all (whnf p.appArg!)
    if o.isAppOfArity ``Option.none 1 then return some (c, none)
    if o.isAppOfArity ``Option.some 2 then return (← readNat o.appArg!).map fun n => (c, some n)
    return none
  let some ts ← readList readTerm readDepth args[1]! | return none
  let some ops ← readList readNat readDepth args[2]! | return none
  let some k ← readInt args[3]! | return none
  let relT ← match rel with
    | .le => `(Cleap.Source.Rel.le)
    | .eq => `(Cleap.Source.Rel.eq)
  let tsT ← ts.mapM fun (c, o) => match o with
    | some n => `(($(intStx c), some $(Syntax.mkNumLit (toString n))))
    | none => `(($(intStx c), none))
  return some (← `(Cleap.Bridge.ValRule.AtomAt.mk $relT [$(tsT.toArray),*]
    [$((ops.map natStx).toArray),*] $(intStx k)), ⟨rel, ts, ops, k⟩)

/-- A piece at an environment read off a term, by reduction: its syntax and its data (step M5). -/
def readPieceAt (e : Expr) : MetaM (Option (Term × Cleap.Bridge.ValRule.PieceAt)) := do
  let e ← withTransparency .all (whnf e)
  unless e.isAppOfArity ``Cleap.Bridge.ValRule.PieceAt.mk 7 do return none
  let args := e.getAppArgs
  let range (p : Expr) : MetaM (Option (Int × Int)) := do
    let p ← withTransparency .all (whnf p)
    unless p.isAppOfArity ``Prod.mk 4 do return none
    let (some a, some b) := (← readInt p.appFn!.appArg!, ← readInt p.appArg!) | return none
    return some (a, b)
  let (some lo, some hi, some us) := (← readInt args[0]!, ← readInt args[1]!,
    ← readList range readDepth args[2]!) | return none
  let (some loE, some hiE, some g, some (aT, a)) := (← readEnd args[3]!, ← readEnd args[4]!,
    ← readNat args[5]!, ← readAtomAt args[6]!) | return none
  let usT ← us.mapM fun (x, y) => `(($(intStx x), $(intStx y)))
  return some (← `(Cleap.Bridge.ValRule.PieceAt.mk $(intStx lo) $(intStx hi) [$(usT.toArray),*]
    $(endStx loE) $(endStx hiE) $(natStx g) $aT), ⟨lo, hi, us, loE, hiE, g, a⟩)

/-- The reason of a value exclusion read off a term, by reduction: its syntax and its text, from the
templates `Cleap.Bridge.ValRule.Reason.render` uses (step M4.1, X2, X3), with the operands' names
(step M5.5, X8). -/
def readReason (names : List String) (e : Expr) : MetaM (Option (Term × String)) := do
  let e ← withTransparency .all (whnf e)
  let some n := e.getAppFn.constName? | return none
  let args := e.getAppArgs
  let r := ``Cleap.Bridge.ValRule.Reason
  if n == r ++ `noPreimage then
    let w ← withTransparency .all (whnf args[1]!)
    if w.isAppOfArity ``Cleap.Bridge.ValRule.OutWhy.below 1 then
      let some k ← readNat w.appArg! | return none
      return some (← `(Cleap.Bridge.ValRule.Reason.noPreimage
        (Cleap.Bridge.ValRule.OutWhy.below $(Syntax.mkNumLit (toString k)))),
        Cleap.Bridge.ValRule.textBelow k)
    if w.isAppOfArity ``Cleap.Bridge.ValRule.OutWhy.only 2 then
      let some (vT, vTxt) ← readVal readDepth w.appArg! | return none
      return some (← `(Cleap.Bridge.ValRule.Reason.noPreimage (Cleap.Bridge.ValRule.OutWhy.only $vT)),
        Cleap.Bridge.ValRule.textOnly vTxt)
    if w.isAppOfArity ``Cleap.Bridge.ValRule.OutWhy.grid 2 then
      let (some l, some s) := (← readNat w.appFn!.appArg!, ← readNat w.appArg!) | return none
      return some (← `(Cleap.Bridge.ValRule.Reason.noPreimage
        (Cleap.Bridge.ValRule.OutWhy.grid $(natStx l) $(natStx s))), Cleap.Bridge.ValRule.textGrid l s)
    return none
  if n == r ++ `preimageFails then
    let some (uT, uTxt) ← readVal readDepth args[1]! | return none
    let some g ← readNat args[2]! | return none
    let some (aT, a) ← readAtomAt args[3]! | return none
    return some (← `(Cleap.Bridge.ValRule.Reason.preimageFails $uT $(Syntax.mkNumLit (toString g)) $aT),
      Cleap.Bridge.ValRule.textFails uTxt g (a.render names))
  if n == r ++ `preimagesFail then
    let (some lo, some hi, some ps) := (← readInt args[0]!, ← readInt args[1]!,
      ← readList readPieceAt readDepth args[2]!) | return none
    return some (← `(Cleap.Bridge.ValRule.Reason.preimagesFail $(intStx lo) $(intStx hi)
      [$((ps.map (·.1)).toArray),*]), Cleap.Bridge.ValRule.textCover names lo hi (ps.map (·.2)))
  if n == r ++ `valueClash then
    let (some g, some us) := (← readNat args[0]!, ← readList readNat readDepth args[1]!) | return none
    return some (← `(Cleap.Bridge.ValRule.Reason.valueClash $(natStx g) [$((us.map natStx).toArray),*]),
      Cleap.Bridge.ValRule.textClash names g us)
  return none

/-- Why a value has no answer, read off a term by reduction: its syntax and its data (step M6, X3). -/
def readUnread (e : Expr) : MetaM (Option (Term × Cleap.Bridge.ValueAnswer.Unread)) := do
  let e ← withTransparency .all (whnf e)
  let u := ``Cleap.Bridge.ValueAnswer.Unread
  if e.isConstOf (u ++ `value) then
    return some (← `(Cleap.Bridge.ValueAnswer.Unread.value), .value)
  if e.isConstOf (u ++ `result) then
    return some (← `(Cleap.Bridge.ValueAnswer.Unread.result), .result)
  if e.isAppOfArity (u ++ `guard) 1 then
    let some g ← readNat e.appArg! | return none
    return some (← `(Cleap.Bridge.ValueAnswer.Unread.guard $(natStx g)), .guard g)
  return none

/-- Where an edge comes from, read off a term by reduction (step M9). -/
def readOrigin (e : Expr) : MetaM (Option (Term × Cleap.Bridge.Diff.Origin)) := do
  let e ← withTransparency .all (whnf e)
  let o := ``Cleap.Bridge.Diff.Origin
  if e.isConstOf (o ++ `value) then return some (← `(Cleap.Bridge.Diff.Origin.value), .value)
  if e.isConstOf (o ++ `natural) then return some (← `(Cleap.Bridge.Diff.Origin.natural), .natural)
  if e.isConstOf (o ++ `bound) then return some (← `(Cleap.Bridge.Diff.Origin.bound), .bound)
  if e.isAppOfArity (o ++ `lowered) 1 then
    let some g ← readNat e.appArg! | return none
    return some (← `(Cleap.Bridge.Diff.Origin.lowered $(natStx g)), .lowered g)
  if e.isAppOfArity (o ++ `divided) 2 then
    let #[g, f] := e.getAppArgs | return none
    let (some g, some f) := (← readNat g, ← readNat f) | return none
    return some (← `(Cleap.Bridge.Diff.Origin.divided $(natStx g) $(natStx f)), .divided g f)
  if e.isAppOfArity (o ++ `reached) 3 then
    let #[g, f, k] := e.getAppArgs | return none
    let (some g, some f, some k) := (← readNat g, ← readNat f, ← readNat k) | return none
    return some (← `(Cleap.Bridge.Diff.Origin.reached $(natStx g) $(natStx f) $(natStx k)), .reached g f k)
  unless e.isAppOfArity (o ++ `guard) 1 do return none
  let some g ← readNat e.appArg! | return none
  return some (← `(Cleap.Bridge.Diff.Origin.guard $(natStx g)), .guard g)

/-- The edges of a cycle read off a term, by reduction (step M8.2): their syntax and data. -/
def readEdges (e : Expr) : MetaM (Option (Term × List Cleap.Bridge.Diff.Edge)) := do
  let one (e : Expr) : MetaM (Option (Term × Cleap.Bridge.Diff.Edge)) := do
    let e ← withTransparency .all (whnf e)
    unless e.isAppOfArity ``Cleap.Bridge.Diff.Edge.mk 4 do return none
    let args := e.getAppArgs
    let (some (gT, g), some d, some s, some w) := (← readOrigin args[0]!, ← readNat args[1]!, ← readNat args[2]!,
      ← readInt args[3]!) | return none
    return some (← `(Cleap.Bridge.Diff.Edge.mk $gT $(natStx d) $(natStx s) $(intStx w)), ⟨g, d, s, w⟩)
  let some es ← readList one readDepth e | return none
  return some (← `(([$((es.map (·.1)).toArray),*] : List Cleap.Bridge.Diff.Edge)), es.map (·.2))

open Cleap.Bridge.LeastPoint (Open) in
/-- Why a case was left open, read off a term by reduction (step M9.1). -/
def readOpen (e : Expr) : MetaM (Option (Term × Open)) := do
  let e ← withTransparency .all (whnf e)
  let args := e.getAppArgs
  if e.isConstOf ``Open.spent then return some (← `(Cleap.Bridge.LeastPoint.Open.spent), .spent)
  if e.isAppOfArity ``Open.climbing 1 then
    let some us ← readNats args[0]! | return none
    return some (← `(Cleap.Bridge.LeastPoint.Open.climbing $(natsStx us)), .climbing us)
  if e.isAppOfArity ``Open.pushesMore 2 then
    let (some g, some us) := (← readNat args[0]!, ← readNats args[1]!) | return none
    return some (← `(Cleap.Bridge.LeastPoint.Open.pushesMore $(natStx g) $(natsStx us)), .pushesMore g us)
  unless e.isAppOfArity ``Open.tooWide 5 do return none
  let (some g, some l, some m, some w, some us) := (← readNat args[0]!, ← readNat args[1]!, ← readNat args[2]!,
    ← readNat args[3]!, ← readNats args[4]!) | return none
  return some (← `(Cleap.Bridge.LeastPoint.Open.tooWide $(natStx g) $(natStx l) $(natStx m) $(natStx w) $(natsStx us)),
    .tooWide g l m w us)

open Cleap.Bridge.LeastPoint (Row) in
/-- The nodes of a tree as a message shows them, read off a term by reduction (step M9.2). -/
def readRows (e : Expr) : MetaM (Option (Term × List Row)) := do
  let one (e : Expr) : MetaM (Option (Term × Row)) := do
    let e ← withTransparency .all (whnf e)
    let args := e.getAppArgs
    if e.isAppOfArity ``Row.clash 3 then
      let (some d, some g, some us) := (← readNat args[0]!, ← readNat args[1]!, ← readNats args[2]!) | return none
      return some (← `(Cleap.Bridge.LeastPoint.Row.clash $(natStx d) $(natStx g) $(natsStx us)), .clash d g us)
    if e.isAppOfArity ``Row.cycle 3 then
      let (some d, some (esT, es), some us) := (← readNat args[0]!, ← readEdges args[1]!, ← readNats args[2]!) | return none
      return some (← `(Cleap.Bridge.LeastPoint.Row.cycle $(natStx d) $esT $(natsStx us)), .cycle d es us)
    unless e.isAppOfArity ``Row.split 5 do return none
    let (some d, some g, some l, some w, some us) := (← readNat args[0]!, ← readNat args[1]!, ← readNat args[2]!,
      ← readNat args[3]!, ← readNats args[4]!) | return none
    return some (← `(Cleap.Bridge.LeastPoint.Row.split $(natStx d) $(natStx g) $(natStx l) $(natStx w) $(natsStx us)),
      .split d g l w us)
  let some rs ← readList one readDepth e | return none
  return some (← `(([$((rs.map (·.1)).toArray),*] : List Cleap.Bridge.LeastPoint.Row)), rs.map (·.2))

/-- Why an absence request has no answer, read off a term by reduction (step M7.2, X5). -/
def readWhy (e : Expr) : MetaM (Option (Term × Cleap.Bridge.AnyWitness.Why)) := do
  let e ← withTransparency .all (whnf e)
  let w := ``Cleap.Bridge.AnyWitness.Why
  if e.isConstOf (w ++ `result) then return some (← `(Cleap.Bridge.AnyWitness.Why.result), .result)
  if e.isConstOf (w ++ `climbing) then return some (← `(Cleap.Bridge.AnyWitness.Why.climbing), .climbing)
  let args := e.getAppArgs
  if e.isAppOfArity (w ++ `cycle) 1 then
    let some (esT, es) ← readEdges args[0]! | return none
    return some (← `(Cleap.Bridge.AnyWitness.Why.cycle $esT), .cycle es)
  if e.isAppOfArity (w ++ `tree) 1 then
    let some ss ← readSteps args[0]! | return none
    return some (← `(Cleap.Bridge.AnyWitness.Why.tree $(stepsStx ss)), .tree ss)
  if e.isAppOfArity (w ++ `operand) 1 then
    let some g ← readNat args[0]! | return none
    return some (← `(Cleap.Bridge.AnyWitness.Why.operand $(natStx g)), .operand g)
  if e.isAppOfArity (w ++ `clash) 2 then
    let (some g, some us) := (← readNat args[0]!, ← readNats args[1]!) | return none
    return some (← `(Cleap.Bridge.AnyWitness.Why.clash $(natStx g) $(natsStx us)), .clash g us)
  unless e.isAppOfArity (w ++ `shared) 2 do return none
  let (some (xT, x), some k) := (← readOpen args[0]!, ← readNat args[1]!) | return none
  return some (← `(Cleap.Bridge.AnyWitness.Why.shared $xT $(natStx k)), .shared x k)

/-- A pair read off a term, by reduction. -/
def readPair (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← withTransparency .all (whnf e)
  if e.isAppOfArity ``Prod.mk 4 then return some (e.appFn!.appArg!, e.appArg!) else return none

/-- A path as syntax. -/
def pathStx (p : List Bool) : Term :=
  Unhygienic.run `([$((p.map fun b => if b then mkCIdent ``Bool.true else mkCIdent ``Bool.false).toArray),*])

open Cleap.Bridge.ValRule (LineCert) in
/-- **The reasons of "no result" by alternatives** (step M8.1), read off `LineMember.outcomeCycles`. -/
def readCycles (names : List String) (cs : List LineCert) (e : Expr) : MetaM (Option (Term × List String)) := do
  let one (e : Expr) : MetaM (Option (Term × List Bool × Nat × List Cleap.Bridge.Diff.Edge)) := do
    let some (p, e) ← readPair e | return none
    let some (k, r) ← readPair e | return none
    let (some p, some k, some (esT, es)) := (← readList readBool readDepth p, ← readNat k, ← readEdges r)
      | return none
    return some (← `(($(pathStx p), $(natStx k), $esT)), p, k, es)
  let some ls ← readList one readDepth e | return none
  let txts := (ls.zip cs).zipIdx.map fun (((_, p, k, es), c), i) =>
    lineText (i + 1) p (lineNames names k) c none es
  return some (← `([$((ls.map (·.1)).toArray),*]), txts)

open Cleap.Bridge.ValRule (LineCert) in
/-- **The reasons of an exclusion by alternatives** (step M7.3), read off `LineMember.outcomeLines` by
reduction: the list as syntax, and a line of text for each alternative. A clash of an alternative's guards has
its text from the certificate. -/
def readLines (names : List String) (cs : List LineCert) (e : Expr) : MetaM (Option (Term × List String)) := do
  let one (e : Expr) : MetaM (Option (Term × List Bool × List String × Option String × List Cleap.Bridge.Diff.Edge)) := do
    let some (p, e) ← readPair e | return none
    let some p ← readList readBool readDepth p | return none
    let some (k, r) ← readPair e | return none
    let some k ← readNat k | return none
    let some (r, es) ← readPair r | return none
    let some (esT, es) ← readEdges es | return none
    let names := lineNames names k
    let r ← withTransparency .all (whnf r)
    if r.isAppOfArity ``Option.some 2 then
      let some (rT, txt) ← readReason names r.appArg! | return none
      return some (← `(($(pathStx p), $(natStx k), some $rT, $esT)), p, names, some txt, es)
    return some (← `(($(pathStx p), $(natStx k), none, $esT)), p, names, none, es)
  let some ls ← readList one readDepth e | return none
  let txts := (ls.zip cs).zipIdx.map fun (((_, p, names, txt, es), c), i) => lineText (i + 1) p names c txt es
  return some (← `([$((ls.map (·.1)).toArray),*]), txts)

/-- `#logic_neg_show e`, for an answer `e`. It evaluates the answer by reduction with a recursion depth of
at least `showDepth`, for itself only: no limit is changed for the client's other commands. -/
syntax (name := logicNegShow) "#logic_neg_show " term : command

@[command_elab logicNegShow] def elabLogicNegShow : Command.CommandElab := fun stx => do
  let e : Term := ⟨stx[1]⟩
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    logInfo (← Command.liftTermElabM (NegShow.answerText e))

/-- `#logic_neg_show (explaining) e` prints the reply of `#logic_neg_show e`, and then how much the evidence excludes. What says it needs the finders' reader, which is built on this file. So the form is
declared here, where every client of a table sees it, and `Cleap.Bridge.M184Explain` gives it its meaning. -/
syntax (name := logicNegShowExplaining) (priority := high) "#logic_neg_show " atomic("(" &"explaining" ") ") term : command

/-- What the form says where nothing explains. Lean asks the newest elaborator first, so this one is asked only in a file that doesn't import the other. -/
@[command_elab logicNegShowExplaining] def elabNotImported : Command.CommandElab := fun _ =>
  throwError m!"{showCmd} (explaining): the explanation isn't imported here; add `import Cleap.Bridge.NegFind` to the imports of this file"

/-! ## A5.1: the published rule inventory (Z1)

`#logic_rule_inventory` checks the inventory of the command's library (`ValRule.inventoryXV`)
against the constructors of the two certificate types (`CertX`, `ValCert`): a constructor without a
row, or a row naming no constructor, is an error, so a new rule without a row fails the build where
the inventory is printed (`Cleap/Bridge/A5Tests.lean`, whose `#guard_msgs` holds the checked-in
copy). `#logic_rule_inventory_check T [c, …]` runs the same check for any inductive type and list of
covered constructors (the injected-failure test T1). Neither emits a declaration. -/

/-- The name of the inventory command, for messages. -/
def inventoryCmd : Name := .mkSimple "#logic_rule_inventory"

/-- **The coverage check** (Z1): the constructors of `ind` that no row covers, and the covered names
that are not constructors of `ind`. -/
def inventoryMismatch (ind : Name) (covered : List Name) : MetaM (List Name × List Name) := do
  let some (.inductInfo info) := (← getEnv).find? ind
    | throwError m!"{inventoryCmd}: `{ind}` is not an inductive type"
  let missing := info.ctors.filter (· ∉ covered)
  let stale := covered.eraseDups.filter (· ∉ info.ctors)
  return (missing, stale)

/-- Throw unless every constructor of `ind` is covered and every covered name is a constructor. -/
def requireCovered (ind : Name) (covered : List Name) : MetaM Unit := do
  let (missing, stale) ← inventoryMismatch ind covered
  unless missing.isEmpty do
    throwError m!"{inventoryCmd}: constructor(s) of `{ind}` without an inventory row: {missing}"
  unless stale.isEmpty do
    throwError m!"{inventoryCmd}: inventory row(s) naming no constructor of `{ind}`: {stale}"

/-- A table cell: `|` escaped. -/
def cell (t : String) : String := t.replace "|" "\\|"

/-- `#logic_rule_inventory`: check, then print, the inventory of `#logic_neg_table`'s library. -/
syntax (name := logicRuleInventory) "#logic_rule_inventory" : command

/-- `#logic_rule_inventory_check T [c, …]`: the coverage check alone, for `T` and the listed
constructors. -/
syntax (name := logicRuleInventoryCheck) "#logic_rule_inventory_check " ident " [" ident,* "]" : command

open Cleap.Bridge.ValRule (inventoryXV libXV inventoryWorkedCase) in
@[command_elab logicRuleInventory] def elabLogicRuleInventory : Command.CommandElab := fun _ =>
  Cleap.Meta.Atomic.atomically do
  let txt ← Command.liftTermElabM do
    let rows := inventoryXV
    let cX := rows.filterMap fun x => match x.root with | .inl _ => some x.ctor | .inr _ => none
    let cV := rows.filterMap fun x => match x.root with | .inr _ => some x.ctor | .inl _ => none
    requireCovered ``Cleap.Bridge.AbsCases.CertX cX
    requireCovered ``Cleap.Bridge.ValRule.ValCert cV
    let text : Cleap.Bridge.NegTable.Scope → String
      | .noResult => "no result"
      | .valueExcluded => "this value"
    let answers (r : libXV.Root) : String := match r with
      | .inl _ => text .noResult
      | .inr r => ", or ".intercalate (r.answers.map text)
    let line (x : Cleap.Bridge.NegTable.RuleRow libXV.Root) : String :=
      s!"| {libXV.label x.root} | {cell x.applies} | {cell x.printed} | {cell x.demand} | " ++
        s!"{cell x.evidence} | {cell x.exact} | {answers x.root} |"
    let hdr := "| Rule | Applies | Printed tree | Demand | Change of evidence | Exactness | Answers |\n" ++
      "| --- | --- | --- | --- | --- | --- | --- |"
    return s!"{inventoryCmd}: {rows.length} rules over {cX.eraseDups.length} constructors of " ++
      s!"CertX and {cV.eraseDups.length} of ValCert, each constructor covered\n" ++
      "\n".intercalate (hdr :: rows.map line) ++ s!"\n\n{inventoryWorkedCase}"
  logInfo m!"{txt}"

@[command_elab logicRuleInventoryCheck] def elabLogicRuleInventoryCheck : Command.CommandElab :=
  fun stx => Cleap.Meta.Atomic.atomically do
  Command.liftTermElabM do
    let ind ← realizeGlobalConstNoOverloadWithInfo stx[1]
    let covered ← (stx[3].getSepArgs.toList).mapM fun c => realizeGlobalConstNoOverloadWithInfo c
    requireCovered ind covered
    logInfo m!"{inventoryCmd}: every constructor of `{ind}` has a row ({covered.eraseDups.length})"

end Cleap.Bridge.NegTableGen
