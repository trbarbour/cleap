import Cleap.Bridge.NegTableGen

/-! `#logic_neg_show` with a clock (step M47). The command as it was until step M81A: its text stood in `NegTableGen`, and a program copied it from there. -/

namespace Cleap.Bridge.NegTableGen
open Lean Meta Elab
open Cleap.Bridge.GraphGen (refuseG addGenDefT addGenClaim atomically)

/-- Microseconds: reading the reply; everything after it; and of that the kernel, with how many checks it made. -/
structure Spent where
  read : Nat := 0
  confirm : Nat := 0
  kernel : Nat := 0
  checks : Nat := 0
  deriving Inhabited

initialize spent : IO.Ref Spent ← IO.mkRef {}

syntax (name := m47Today) "m47_today " term : command

def timedDecides (stmt : Term) : Command.CommandElabM Bool :=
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
        let t0 ← IO.monoNanosNow
        try addDecl (.thmDecl { name := `_kernelDecides, levelParams := [], type := ty, value := v })
        finally let t1 ← IO.monoNanosNow; spent.modify fun s => { s with kernel := s.kernel + (t1 - t0) / 1000, checks := s.checks + 1 }
        return true
    catch _ => return false

open Cleap.Bridge.NegTable (Status AnyStatus) in
open Cleap.Bridge.AbsCases (CertX RootX) in
open Cleap.Bridge.ValRule (ValCert ValRoot) in
/-- What the command read: a value status, or an absence status. -/
inductive ReadStatus where
  | value (st : Status (CertX ⊕ ValCert) (RootX ⊕ ValRoot))
  | any (st : AnyStatus (CertX ⊕ ValCert) (RootX ⊕ ValRoot) (Term × String))

@[command_elab m47Today] def elabToday : Command.CommandElab := fun stx => do
  let e : Term := ⟨stx[1]⟩
  let depth (o : Options) : Options := maxRecDepth.set o (max (maxRecDepth.get o) showDepth)
  Command.withScope (fun s => { s with opts := depth s.opts }) do
  Cleap.Meta.Atomic.atomically do
    -- The reported round's index, the table's roots and the status, read off the answer.
    spent.set {}
    let t0 ← IO.monoNanosNow
    let (j?, names?, st?, reason?, unread?, why?, privs, extra, leftOut?) ← Command.liftTermElabM do
      let a ← Term.withoutErrToSorry do
        let a ← Term.elabTerm e none
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars a
      -- The request's kind is the head of the answer's type (two types, step R3).
      let ty := (← instantiateMVars (← inferType a)).headBeta
      let isValue := ty.isAppOf ``Cleap.Bridge.NegTable.Answer
      unless isValue || ty.isAppOf ``Cleap.Bridge.NegTable.AnyAnswer do
        throwError m!"{showCmd}: `{a}` is not an answer (`Cleap.Bridge.NegTable.Answer` or \
          `Cleap.Bridge.NegTable.AnyAnswer`): {ty}"
      let rep := ty.appArg!
      let j? ← (evalNat (← withTransparency .all
        (whnf (← mkAppM ``Cleap.Bridge.NegTable.RunReport.j #[rep])))).run
      let mut tbl? : Option Expr := none
      for x in ty.getAppArgs do
        if (← whnf (← inferType x)).isAppOf ``Cleap.Bridge.NegTable.Table then tbl? := some x
      let some tbl := tbl? | throwError m!"{showCmd}: no table in the answer's type"
      let names? ← readList readRoot readDepth (← mkAppM ``Cleap.Bridge.NegTable.Table.names #[tbl])
      let stE ← mkAppM ``Cleap.Bridge.NegTable.OutcomeG.status
        #[← mkAppM ``Cleap.Bridge.NegTable.AnswerG.outcome #[a]]
      let st? : Option ReadStatus ← if isValue then pure ((← readStatus stE).map ReadStatus.value)
        else pure ((← readAnyStatus stE).map ReadStatus.any)
      -- Step M4.1 (X2, X3): a value excluded by a value rule shows its reason, read from the
      -- evidence by the rules' own reader.
      let reason? : Option (Term × String) ← match st? with
        | some (ReadStatus.value (.certified (.inr (.alternatives _)) _))
        | some (ReadStatus.value (.certified (.inr (.guardsCycle ..)) _))
        | some (ReadStatus.value (.certified (.inr (.guardsTree _)) _))
        | some (ReadStatus.value (.certified (.inr (.valueTree _)) _)) => pure none
        | some (ReadStatus.value (.certified (.inr _) _)) => do
          let rE ← mkAppM ``Cleap.Bridge.ValRule.outcomeReason
            #[← mkAppM ``Cleap.Bridge.NegTable.AnswerG.outcome #[a]]
          let rE ← withTransparency .all (whnf rE)
          if rE.isAppOfArity ``Option.some 2 then
            readReason (← operandNames ty.getAppArgs) rE.appArg! else pure none
        | _ => pure none
      -- Step M7.3: what a reply about a term with choices says beside its status. Each entry is a term
      -- that the kernel confirms, and its text; the text of a member's alternative stands in its line.
      let outE ← mkAppM ``Cleap.Bridge.NegTable.AnswerG.outcome #[a]
      let someOf (f : Name) : MetaM (Option Expr) := do
        let x ← withTransparency .all (whnf (← mkAppM f #[outE]))
        return if x.isAppOfArity ``Option.some 2 then some x.appArg! else none
      -- The private unknowns' names, outermost first, as many as a tree's numbers.
      let privNames (rs : List Cleap.Bridge.LeastPoint.Row) : MetaM (List String) := do
        let n := match rs with
          | .split _ _ _ _ us :: _ => us.length
          | _ => 0
        return ((← operandNames ty.getAppArgs).take n).reverse
      let extra : Option (Name × Term × String) ← match st? with
        | some (ReadStatus.value (.hasResult ..)) => do
          let some x ← someOf ``Cleap.Bridge.LineMember.outcomePath | pure none
          let some (i, x) ← readPair x | pure none
          let some (n, p) ← readPair x | pure none
          let (some i, some n, some p) := (← readNat i, ← readNat n, ← readList readBool readDepth p) | pure none
          pure (some (``Cleap.Bridge.LineMember.outcomePath, ← `(some ($(natStx i), $(natStx n), $(pathStx p))),
            s!"the result is alternative {i} of {n} ({Cleap.Bridge.LineMember.pathText p})"))
        | some (ReadStatus.value (.certified (.inr (.alternatives cs)) _)) => do
          let e ← mkAppM ``Cleap.Bridge.LineMember.outcomeLines #[outE]
          let some (t, txts) ← readLines (← operandNames ty.getAppArgs) cs e | pure none
          pure (some (``Cleap.Bridge.LineMember.outcomeLines, t,
            s!"reason: each of the {cs.length} alternatives excludes it:\n{"\n".intercalate txts}"))
        | some (ReadStatus.any (.absent (.inr (.alternatives cs)))) => do
          let e ← mkAppM ``Cleap.Bridge.LineMember.outcomeCycles #[outE]
          let some (t, txts) ← readCycles (← operandNames ty.getAppArgs) cs e | pure none
          pure (some (``Cleap.Bridge.LineMember.outcomeCycles, t,
            s!"reason: none of the {cs.length} alternatives has a result:\n{"\n".intercalate txts}"))
        | some (ReadStatus.any (.absent (.inr (.guardsCycle ..))))
        | some (ReadStatus.value (.certified (.inr (.guardsCycle ..)) _)) => do
          let e ← mkAppM ``Cleap.Bridge.LineMember.outcomeCycle #[outE]
          let some (t, es) ← readEdges e | pure none
          pure (some (``Cleap.Bridge.LineMember.outcomeCycle, t,
            s!"reason: the guards contradict one another: {Cleap.Bridge.Diff.cycleText (← operandNames ty.getAppArgs) es}"))
        | some (ReadStatus.any (.absent (.inr (.guardsTree ss))))
        | some (ReadStatus.value (.certified (.inr (.guardsTree ss)) _)) => do
          let e ← mkAppM ``Cleap.Bridge.LineMember.outcomeTree #[outE]
          let some (t, rs) ← readRows e | pure none
          pure (some (``Cleap.Bridge.LineMember.outcomeTree, t,
            s!"reason: every case is refuted:\n{treeRowsText (← privNames rs) ss.length rs}"))
        | some (ReadStatus.value (.certified (.inr (.valueTree ss)) _)) => do
          let e ← mkAppM ``Cleap.Bridge.LineMember.outcomeValueTree #[outE]
          let some (t, rs) ← readRows e | pure none
          pure (some (``Cleap.Bridge.LineMember.outcomeValueTree, t,
            s!"reason: with the value for the result, every case is refuted:\n{treeRowsText (← privNames rs) ss.length rs}"))
        | some (ReadStatus.value .noRule) | some (ReadStatus.value (.noCertificate _)) => do
          let some x ← someOf ``Cleap.Bridge.LineMember.outcomeUndecided | pure none
          let some (i, u) ← readPair x | pure none
          let some i ← readNat i | pure none
          let u ← withTransparency .all (whnf u)
          if u.isAppOfArity ``Option.some 2 then
            let some (uT, u) ← readUnread u.appArg! | pure none
            pure (some (``Cleap.Bridge.LineMember.outcomeUndecided, ← `(some ($(natStx i), some $uT)),
              s!"reason: alternative {i} is {u.render}"))
          else pure (some (``Cleap.Bridge.LineMember.outcomeUndecided, ← `(some ($(natStx i), none)),
              s!"reason: alternative {i} is undecided"))
        | some (ReadStatus.any .noRule) | some (ReadStatus.any (.noCertificate _)) => do
          let some x ← someOf ``Cleap.Bridge.LineMember.outcomeAnyWhy | pure none
          let some (i, w) ← readPair x | pure none
          let (some i, some (wT, w)) := (← readNat i, ← readWhy w) | pure none
          let txt := match w with
            | .clash .. | .cycle .. | .tree _ => "no result: on every alternative the guards clash; the rule alternatives, which certifies this, is not in the table"
            | w => s!"alternative {i} is {w.render []}"
          pure (some (``Cleap.Bridge.LineMember.outcomeAnyWhy, ← `(some ($(natStx i), $wT)), s!"reason: {txt}"))
        | _ => pure none
      -- Step M6 (X3): an unanswered value shows which hypothesis of the decision fails, if one does.
      let unread? : Option (Term × Cleap.Bridge.ValueAnswer.Unread) ←
        if extra.isSome then pure none else match st? with
        | some (ReadStatus.value .noRule) | some (ReadStatus.value (.noCertificate _)) => do
          let uE ← mkAppM ``Cleap.Bridge.ValueAnswer.outcomeUnread
            #[← mkAppM ``Cleap.Bridge.NegTable.AnswerG.outcome #[a]]
          let uE ← withTransparency .all (whnf uE)
          if uE.isAppOfArity ``Option.some 2 then readUnread uE.appArg! else pure none
        | _ => pure none
      -- Step M7.2 (X5): an unanswered request for any result shows why.
      let why? : Option (Term × Cleap.Bridge.AnyWitness.Why) ←
        if extra.isSome then pure none else match st? with
        | some (ReadStatus.any .noRule) | some (ReadStatus.any (.noCertificate _)) => do
          let wE ← mkAppM ``Cleap.Bridge.AnyWitness.outcomeWhy
            #[← mkAppM ``Cleap.Bridge.NegTable.AnswerG.outcome #[a]]
          let wE ← withTransparency .all (whnf wE)
          if wE.isAppOfArity ``Option.some 2 then readWhy wE.appArg! else pure none
        | _ => pure none
      -- Step M6.4 (X5): a member's unknowns by the source's names, outermost binder first.
      let privs : List String ← match st? with
        | some (ReadStatus.value (.hasResult _ us))
        | some (ReadStatus.any (.hasResult _ (.generated (.leastNumbers us))))
        | some (ReadStatus.any (.hasResult _ (.generated (.sharedNumbers us)))) =>
          pure ((← operandNames ty.getAppArgs).take us.length).reverse
        | _ => match why? with
          | some (_, .clash _ us) => pure ((← operandNames ty.getAppArgs).take us.length).reverse
          | some (_, .shared w _) =>
            pure ((← operandNames ty.getAppArgs).take (Cleap.Bridge.AnyWitness.openReached w).length).reverse
          -- A cycle's vertices are the names by position, so all of them, in the same order.
          | some (_, .cycle _) => pure (← operandNames ty.getAppArgs).reverse
          | _ => pure []
      -- Step M9.4: where no reason is a refutation, a rule that the table leaves out and that answers.
      let undecided := match st?, why? with
        | some (ReadStatus.any .noRule), some (_, w) | some (ReadStatus.any (.noCertificate _)), some (_, w) => !w.refuted
        | some (ReadStatus.any .noRule), none | some (ReadStatus.any (.noCertificate _)), none
        | some (ReadStatus.value .noRule), _ | some (ReadStatus.value (.noCertificate _)), _ => true
        | _, _ => false
      let leftF := if isValue then ``Cleap.Bridge.AnyWitness.outcomeLeftOut else ``Cleap.Bridge.AnyWitness.outcomeAnyLeftOut
      let leftOut? : Option Cleap.Bridge.AbsCases.RootX ← if !undecided then pure none else do
        let some x ← someOf leftF | pure none
        readRootX x
      return (j?, names?, st?, reason?, unread?, why?, privs, extra, leftOut?.map (leftF, ·))
    let t1 ← IO.monoNanosNow
    let some j := j? | throwError m!"{showCmd}: the report's round index does not reduce to a numeral"
    let some names := names? | throwError m!"{showCmd}: the table's roots do not reduce"
    let some st := st? | throwError m!"{showCmd}: the status does not reduce"
    let stT := match (st : ReadStatus) with
      | .value s => statusStx s
      | .any s => anyStatusStx s
    unless ← timedDecides (← `(($e).outcome.status = $stT)) do
      throwError m!"{showCmd}: the kernel does not confirm the status read by reduction"
    let jT := Syntax.mkNumLit (toString j)
    let cutCands : List (String × Term) :=
      [("none", ← `(([] : List KicsLean.Graph.CutEvent))),
       (s!"fuel cut at stage {j}", ← `([⟨.fuel, $jT, none⟩])),
       (s!"budget cut at stage {j}", ← `([⟨.budget, $jT, none⟩])),
       (s!"fuel cut at stage {j}, budget cut at stage {j}", ← `([⟨.fuel, $jT, none⟩, ⟨.budget, $jT, none⟩]))]
    let mut cuts? : Option String := none
    for (txt, cT) in cutCands do
      if ← timedDecides (← `((($e).cuts : List KicsLean.Graph.CutEvent) = $cT)) then
        cuts? := some txt
        break
    let some cuts := cuts? | throwError m!"{showCmd}: the cuts do not reduce"
    let mut reasonTxt := ""
    if let some (rT, rTxt) := reason? then
      unless ← timedDecides (← `(Cleap.Bridge.ValRule.outcomeReason ($e).outcome = some $rT)) do
        throwError m!"{showCmd}: the kernel does not confirm the reason read by reduction"
      reasonTxt := s!"\nreason: {rTxt}"
    if let some (uT, u) := unread? then
      unless ← timedDecides (← `(Cleap.Bridge.ValueAnswer.outcomeUnread ($e).outcome = some $uT)) do
        throwError m!"{showCmd}: the kernel does not confirm the missing hypothesis read by reduction"
      reasonTxt := s!"{reasonTxt}\nreason: {u.render}"
    if let some (wT, w) := why? then
      unless ← timedDecides (← `(Cleap.Bridge.AnyWitness.outcomeWhy ($e).outcome = some $wT)) do
        throwError m!"{showCmd}: the kernel does not confirm the missing answer read by reduction"
      reasonTxt := s!"{reasonTxt}\nreason: {w.render privs}"
    if let some (f, t, x) := extra then
      unless ← timedDecides (← `($(mkCIdent f) ($e).outcome = $t)) do
        throwError m!"{showCmd}: the kernel does not confirm what `{f}` says, read by reduction"
      reasonTxt := s!"{reasonTxt}\n{x}"
    if let some (leftF, r) := leftOut? then
      let rT := mkCIdent (``Cleap.Bridge.AbsCases.RootX ++ .mkSimple r.label)
      unless ← timedDecides (← `($(mkCIdent leftF) ($e).outcome = some $rT)) do
        throwError m!"{showCmd}: the kernel does not confirm the rule left out, read by reduction"
      reasonTxt := s!"{reasonTxt}\nbeside the table: {Cleap.Bridge.AnyWitness.leftOutText r.label}"
    let txt := match (st : ReadStatus) with
      | .value s => s.render Cleap.Bridge.ValRule.libXV names (privs := privs)
      | .any s => s.render Cleap.Bridge.ValRule.libXV names Prod.snd privs
    let t2 ← IO.monoNanosNow
    spent.modify fun s => { s with read := (t1 - t0) / 1000, confirm := (t2 - t1) / 1000 }
    logInfo m!"{txt}{reasonTxt}\ncuts of the round, beside the outcome: {cuts}"


end Cleap.Bridge.NegTableGen
