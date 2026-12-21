import Cleap.Bridge.P18Tests
import Cleap.Tests.Capability
import Cleap.Tests.P19Fixtures

/-!
# Cleap.Bridge.P19Tests: typed reasons for the other connections (step P19)

doc/TASK-P19.md T1, T2, T4, T6, with Fable's ruling (`/mnt/project-files/p19/fable-ruling.md`,
tests A1–A4, A6). Test module.

* **T1.** P18's key tests, unchanged after the extraction (`Cleap.Bridge.P18Tests`, imported and
  built unchanged): the shared machinery (`Cleap.Meta.Reason`) behaves as P18's did, as data.
* **A1.** The laws of every connection's `ConnReason` instance: `kind` of a limit and of a fault,
  `kind` and `cause` unchanged by `withDetail`, and `decode? (encode r) = r` for every constructor.
* **A2 (R3, D2).** A reason of another connection, or a tag that doesn't decode, is a fault at
  each connection's classifier, never an ordinary unsupported case.
* **T2.** For each of the four connections, every constructor of its reason type is reached: by a
  program of the corpus (the typed records of the imported modules), by a fixture
  (`Cleap.Tests.P19Fixtures`), or at its construction site directly (the shared emitter's
  `incomplete` and `nameTaken`, Lean's two limits, the two faults). The corpus meets no fault.
* **T4 (R4).** Classification reads the tag, never the words: a reason tagged onto any other text
  classifies the same. (The report records the scratch run that reworded a generator's message.)
* **T6.** For each connection, an injected failure in its proof's attempt (`cleap.test.injectFailureAt`
  naming the attempt's label) is rolled back, recorded as an injected fault, and the retry proves it.
* **A4.** Monotonicity, goodness, legality and typing make one attempt per lift: an earlier fault
  beside a success arises in key consistency only (P18's T2, `P16Tests.e5aInj`).
* **T3 (R5; Fable's rulings D14, D19, D20).** A binder's identity is a coordinate in the lifted
  form (`MonoTac.BinderRef`), carried by a reserved name given at introduction: same-named
  parameters at different positions, and a shadowed parameter, are told apart; a renamed parameter
  keeps its identity and cause; an anonymous local of a generated script carries its case, phase
  and ordinal; a function the source binds with a lambda, applied under it, is a local the walk
  introduced (an ordinary failure, not a fault). These are lifted-form coordinates, not source
  indices (the report says what is not delivered).
* **A5.** The codec round-trips (`MonoTac.binderOfIntro?`, examples in `Cleap.Meta.MonoTac`), and
  no ordinary name decodes.
* **A6.** `typingSource`'s outputs are unchanged on its fixtures (`Cleap.Tests.Capability` and the
  typing tests, built unchanged); typing turned off is read from the record's state.
-/

namespace Cleap.Bridge.P19Tests

open Lean Elab Command Meta Cleap.Meta
open Cleap.Std (N)

/-! ## A1: the laws of each instance -/

/-- The laws of a connection's reasons, over samples covering every constructor. -/
def lawsHold {ρ : Type} [ConnReason ρ] [ToJson ρ] [FromJson ρ] [DecidableEq ρ] (samples : List ρ) :
    Bool :=
  samples.all (fun r =>
    (match ConnReason.decode? (ρ := ρ) (ConnReason.encode r) with
      | some (.ok r') => r' == r
      | _ => false) &&
    ConnReason.kind (ConnReason.withDetail r "x") == ConnReason.kind r &&
    ConnReason.cause (ConnReason.withDetail r "x") == ConnReason.cause r) &&
  [Limit.heartbeats, .recDepth].all (fun l => ConnReason.kind (ConnReason.limit (ρ := ρ) l "d") == .limit l) &&
  [Fault.injected, .unexpected].all (fun f => ConnReason.kind (ConnReason.fault (ρ := ρ) f "d") == .fault f)

/-- Samples of every constructor of each connection's reasons. -/
def monoSamples : List MonoReason :=
  [.callee `c "d", .notConnected .arg (.head `T.L) "d", .notConnected .result .sort "d",
    .pairUnconnected .contArg "d", .walk (.localApp (.stmt 0)) "d", .walk .other "d", .incomplete "d",
    .nameTaken `n "d", .limit .heartbeats "d", .limit .recDepth "d", .fault .injected "d",
    .fault .unexpected "d"]
def goodSamples : List GoodReason :=
  [.scope (.callee `c) "d", .scope (.noLemmas .scrutinee (.head `List.L)) "d",
    .scope (.walk (.const `Cleap.choice2)) "d", .incomplete "d", .nameTaken `n "d",
    .limit .heartbeats "d", .limit .recDepth "d", .fault .injected "d", .fault .unexpected "d"]
def legalSamples : List LegalReason :=
  [.scope (.callee `c) "d", .scope (.noLemmas .contArg .function) "d", .scope (.walk .other) "d",
    .declined .rigid, .declined .embed, .declined .product, .noContext, .incomplete "d",
    .nameTaken `n "d", .limit .heartbeats "d", .limit .recDepth "d", .fault .injected "d",
    .fault .unexpected "d"]
def typedSamples : List TypedReason :=
  [.noContext, .pairResult, .noTypeCode, .callee `c "d", .noLemmas .arg .typeParam "d",
    .upstream .good `q.L "d", .noGoodBridge (.head `Prod.L) "d", .pairNoConserves,
    .walk (.const `List.cons) "d", .incomplete "d", .nameTaken `n "d", .limit .heartbeats "d",
    .limit .recDepth "d", .fault .injected "d", .fault .unexpected "d"]

#guard lawsHold monoSamples
#guard lawsHold goodSamples
#guard lawsHold legalSamples
#guard lawsHold typedSamples
#guard lawsHold [KeysReason.noSupply, .callee `c, .walk .other "d", .incomplete "d",
  .limit .recDepth "d", .fault .injected "d"]

/-! ## A2: another connection's reason, or an undecodable tag, is a fault -/

/-- Whether `msg` classifies as an unexpected fault at `ρ`'s classifier. -/
def faultAt (ρ : Type) [ConnReason ρ] [ToJson ρ] [FromJson ρ] (msg : MessageData) : Bool :=
  match ConnReason.kind (ConnReason.classify (ρ := ρ) msg "" true false) with
  | .fault .unexpected => true
  | _ => false

/-- One reason of each connection, encoded. -/
def oneOfEach : List (String × MessageData) :=
  [("keys", ConnReason.encode KeysReason.noSupply), ("mono", ConnReason.encode (MonoReason.incomplete "")),
    ("good", ConnReason.encode (GoodReason.incomplete "")),
    ("legal", ConnReason.encode LegalReason.noContext), ("typed", ConnReason.encode TypedReason.noContext)]

#guard (oneOfEach.filter (·.1 != "mono")).all fun (_, m) => faultAt MonoReason m
#guard (oneOfEach.filter (·.1 != "good")).all fun (_, m) => faultAt GoodReason m
#guard (oneOfEach.filter (·.1 != "legal")).all fun (_, m) => faultAt LegalReason m
#guard (oneOfEach.filter (·.1 != "typed")).all fun (_, m) => faultAt TypedReason m
#guard (oneOfEach.filter (·.1 != "keys")).all fun (_, m) => faultAt KeysReason m
-- A malformed tag under each connection's own prefix.
#guard faultAt MonoReason (.tagged (monoReasonTag ++ `nope) m!"x") &&
  faultAt GoodReason (.tagged (goodReasonTag ++ `nope) m!"x") &&
  faultAt LegalReason (.tagged (legalReasonTag ++ `nope) m!"x") &&
  faultAt TypedReason (.tagged (typedReasonTag ++ `nope) m!"x") &&
  faultAt KeysReason (.tagged (keysReasonTag ++ `nope) m!"x")
-- The shared walk's and emitter's tags, malformed.
#guard faultAt MonoReason (.tagged (MonoTac.walkStuckTag ++ `nope) m!"x") &&
  faultAt GoodReason (.tagged (proofFailureTag ++ `nope) m!"x")
-- Key consistency keeps step P18's rule: a name taken by its emitter is a fault.
#guard faultAt KeysReason (.tagged (proofFailureTag ++ Name.mkSimple (toJson (ProofFailure.nameTaken `n)).compress) m!"x")

/-! ## T4: classification reads the tag, never the words -/

#guard ConnReason.classify (ρ := MonoReason)
    (ConnReason.encodeWith (MonoReason.notConnected .arg .sort "") m!"entirely different words")
    "shown" false false == .notConnected .arg .sort "shown"
#guard ConnReason.classify (ρ := LegalReason) (ConnReason.encodeWith LegalReason.noContext m!"reworded")
    "shown" false false == .noContext
#guard ConnReason.classify (ρ := TypedReason)
    (.tagged (MonoTac.walkStuckTag ++ Name.mkSimple (toJson (MonoTac.WalkStuck.const `List.cons)).compress)
      m!"any text") "shown" false false == .walk (.const `List.cons) "shown"

/-! ## T2: every constructor reached -/

/-- Constructor names (sub-values aside: those are the shared types', tested in `Cleap.Bridge.P18Tests`). -/
def monoKind : MonoReason → String
  | .callee .. => "callee" | .notConnected .. => "notConnected" | .pairUnconnected .. => "pairUnconnected"
  | .walk .. => "walk" | .incomplete _ => "incomplete" | .nameTaken .. => "nameTaken"
  | .limit .heartbeats _ => "limit.heartbeats" | .limit .recDepth _ => "limit.recDepth"
  | .fault .injected _ => "fault.injected" | .fault .unexpected _ => "fault.unexpected"
def scopeKind : ScopeReason → String
  | .callee _ => "scope.callee" | .noLemmas .. => "scope.noLemmas" | .walk _ => "scope.walk"
def goodKind : GoodReason → String
  | .scope s _ => scopeKind s | .incomplete _ => "incomplete" | .nameTaken .. => "nameTaken"
  | .limit .heartbeats _ => "limit.heartbeats" | .limit .recDepth _ => "limit.recDepth"
  | .fault .injected _ => "fault.injected" | .fault .unexpected _ => "fault.unexpected"
def legalKind : LegalReason → String
  | .scope s _ => scopeKind s | .declined .rigid => "declined.rigid" | .declined .embed => "declined.embed"
  | .declined .product => "declined.product" | .noContext => "noContext"
  | .incomplete _ => "incomplete" | .nameTaken .. => "nameTaken"
  | .limit .heartbeats _ => "limit.heartbeats" | .limit .recDepth _ => "limit.recDepth"
  | .fault .injected _ => "fault.injected" | .fault .unexpected _ => "fault.unexpected"
def typedKind : TypedReason → String
  | .noContext => "noContext" | .pairResult => "pairResult" | .noTypeCode => "noTypeCode"
  | .callee .. => "callee" | .noLemmas .. => "noLemmas" | .upstream .. => "upstream"
  | .noGoodBridge .. => "noGoodBridge" | .pairNoConserves => "pairNoConserves" | .walk .. => "walk"
  | .incomplete _ => "incomplete" | .nameTaken .. => "nameTaken"
  | .limit .heartbeats _ => "limit.heartbeats" | .limit .recDepth _ => "limit.recDepth"
  | .fault .injected _ => "fault.injected" | .fault .unexpected _ => "fault.unexpected"

/-- The kinds a connection's records reach here (every attempt's outcome). -/
def recordKinds {ρ : Type} (kind : ρ → String) (st : NameMap (ConnRecord ConnForm ρ)) : List String :=
  (st.toList.flatMap fun (_, r) => (r.attempts.toList.filterMap (·.outcome)).map kind).eraseDups

/-- The reasons a connection's classifier gives at the shared construction sites: the emitter's
`incomplete` and `nameTaken` (`addTheorem`), Lean's recursion and heartbeat limits, a failure
injected into a completed attempt, and an untagged failure. -/
def siteReasons (ρ : Type) [ConnReason ρ] [ToJson ρ] [FromJson ρ] (label : Name) :
    CommandElabM (List ρ) := do
  let classify (x : CommandElabM Unit) (completed injected : Bool) : CommandElabM (Option ρ) := do
    match ← Atomic.attempt .anonymous x with
    | .ok () => return none
    | .error e => return some (ConnReason.classify e "" completed injected)
  let inc ← classify (liftTermElabM <| addTheorem (label ++ `inc) (mkConst ``True)
    (← `(Parser.Tactic.tacticSeq| skip))) true false
  let taken ← classify (liftTermElabM <| addTheorem ``Nat (mkConst ``True)
    (← `(Parser.Tactic.tacticSeq| trivial))) false false
  let walk ← classify (liftTermElabM <| addTheorem (label ++ `walk) (mkConst ``False)
    (← `(Parser.Tactic.tacticSeq| cleap_mono [])))  false false
  let rd ← classify (throwMaxRecDepthAt .missing) false false
  let hb ← classify (throwError (.tagged `runtime.maxHeartbeats m!"heartbeats")) false false
  let injected ← withScope (fun sc =>
      { sc with opts := Atomic.cleap.test.injectFailureAt.set sc.opts label.toString }) <|
    attemptTyped (ρ := ρ) label (pure ())
  let unx ← attemptTyped (ρ := ρ) (label ++ `unx) (throwError "an untagged failure")
  return [inc, taken, walk, rd, hb, injected, unx].filterMap id

/-- Checks that `all` is covered by the corpus's kinds and the sites'. -/
def covered (what : String) (all corpus sites : List String) : CommandElabM Unit := do
  for k in all do
    unless corpus.contains k || sites.contains k do throwError "T2 ({what}): nothing reaches {k}"

run_cmd do
  let env ← getEnv
  let common := ["incomplete", "nameTaken", "limit.recDepth", "limit.heartbeats", "fault.injected",
    "fault.unexpected"]
  -- The shared walk's site (a goal no lemma closes), at each classifier under its own name.
  let sites := ["incomplete", "nameTaken", "walk", "limit.recDepth", "limit.heartbeats",
    "fault.injected", "fault.unexpected"]
  let scopeSites := sites.map fun k => if k == "walk" then "scope.walk" else k
  -- The sites give exactly those kinds, at each classifier.
  unless ((← siteReasons MonoReason `p19.mono).map monoKind) == sites do throwError "T2: mono sites"
  unless ((← siteReasons GoodReason `p19.good).map goodKind) == scopeSites do throwError "T2: good sites"
  unless ((← siteReasons LegalReason `p19.legal).map legalKind) == scopeSites do throwError "T2: legal sites"
  unless ((← siteReasons TypedReason `p19.typed).map typedKind) == sites do throwError "T2: typed sites"
  covered "mono" (["callee", "notConnected", "pairUnconnected", "walk"] ++ common)
    (recordKinds monoKind (monoRecordExt.getState env)) sites
  covered "good" (["scope.callee", "scope.noLemmas", "scope.walk"] ++ common)
    (recordKinds goodKind (goodRecordExt.getState env)) sites
  covered "legal" (["scope.callee", "scope.noLemmas", "scope.walk", "declined.rigid",
      "declined.embed", "declined.product", "noContext"] ++ common)
    (recordKinds legalKind (legalRecordExt.getState env)) sites
  covered "typed" (["noContext", "pairResult", "noTypeCode", "callee", "noLemmas", "upstream",
      "noGoodBridge", "pairNoConserves", "walk"] ++ common)
    (recordKinds typedKind (typedRecordExt.getState env)) sites

-- The corpus here meets no fault, in any connection.
run_cmd do
  let env ← getEnv
  let check {ρ : Type} [ConnReason ρ] (what : String) (st : NameMap (ConnRecord ConnForm ρ)) :
      CommandElabM Unit := do
    for (n, r) in st do
      for w in r.attempts.filterMap (·.outcome) do
        if ConnReason.isFault w then throwError "T2: {what} of {n} meets a fault: {ConnReason.message w}"
  check "monotonicity" (monoRecordExt.getState env)
  check "goodness" (goodRecordExt.getState env)
  check "legality" (legalRecordExt.getState env)
  check "typing" (typedRecordExt.getState env)

-- The fixtures' reasons, by name.
run_cmd do
  let env ← getEnv
  let some r := (typedRecordExt.getState env).find? ``Cleap.Tests.P19Fixtures.pq.L | throwError "T2: pq"
  unless r.final == some .pairResult do throwError "T2: pq typing {repr r.final}"
  let some r := (legalRecordExt.getState env).find? ``Cleap.Tests.P19Fixtures.pq.L | throwError "T2: pq"
  unless r.final == some (.declined .product) do throwError "T2: pq legality {repr r.final}"
  let some r := (typedRecordExt.getState env).find? ``Cleap.Tests.P19Fixtures.xq.L | throwError "T2: xq"
  unless r.final == some .noTypeCode do throwError "T2: xq typing {repr r.final}"

/-! ## T6: an injected failure, rolled back and recorded; the retry proves it -/

set_option cleap.test.injectFailureAt "Cleap.Bridge.P19Tests.injM.L.mono" in
@[logic] def injM (k : N) : N := k

set_option cleap.test.injectFailureAt "Cleap.Bridge.P19Tests.injG.L.good" in
@[logic] def injG (k : N) : N := k

set_option cleap.test.injectFailureAt "Cleap.Bridge.P19Tests.injL.L.legal" in
@[logic] def injL : N := N.zero

set_option cleap.test.injectFailureAt "Cleap.Bridge.P19Tests.injT.L.typed" in
@[logic] def injT : N := N.zero

run_cmd do
  let env ← getEnv
  -- Recorded as injected faults, and nothing of the failed attempt is left (no proof, no axiom).
  let injected {ρ : Type} [ConnReason ρ] (what : String) (st : NameMap (ConnRecord ConnForm ρ))
      (l thm : Name) : CommandElabM Unit := do
    let some r := st.find? l | throwError "T6: {what}: no record for {l}"
    unless (r.final.map ConnReason.kind) == some (.fault .injected) do
      throwError "T6: {what}: {l} is not recorded as an injected fault"
    if env.contains thm then throwError "T6: {what}: {thm} survived the rollback"
  injected "monotonicity" (monoRecordExt.getState env) ``injM.L (``injM.L ++ `mono)
  injected "goodness" (goodRecordExt.getState env) ``injG.L (``injG.L ++ `good)
  injected "legality" (legalRecordExt.getState env) ``injL.L ((``injL.L).getPrefix ++ `legal)
  injected "typing" (typedRecordExt.getState env) ``injT.L ((``injT.L).getPrefix ++ `typed)

-- The retries, without the injection: each proof is generated and the record says so.
run_cmd emitEvidence #[] (some ``injM.L) #[``injM.L]
run_cmd emitGoodness #[] (some ``injG.L) #[``injG.L]
run_cmd emitLegality #[] (some ``injL.L) #[``injL.L]
run_cmd emitTyping ``injT.L

run_cmd do
  let env ← getEnv
  let proved {ρ : Type} (what : String) (st : NameMap (ConnRecord ConnForm ρ)) (l thm : Name) :
      CommandElabM Unit := do
    unless (st.find? l).any (·.succeeded.isSome) do throwError "T6: {what}: the retry of {l} failed"
    unless env.contains thm do throwError "T6: {what}: the retry added no {thm}"
  proved "monotonicity" (monoRecordExt.getState env) ``injM.L (``injM.L ++ `mono)
  proved "goodness" (goodRecordExt.getState env) ``injG.L (``injG.L ++ `good)
  proved "legality" (legalRecordExt.getState env) ``injL.L ((``injL.L).getPrefix ++ `legal)
  proved "typing" (typedRecordExt.getState env) ``injT.L ((``injT.L).getPrefix ++ `typed)

/-! ## A4: one attempt per lift outside key consistency -/

run_cmd do
  let env ← getEnv
  let one {ρ : Type} (what : String) (st : NameMap (ConnRecord ConnForm ρ)) : CommandElabM Unit := do
    for (n, r) in st do
      if r.attempts.size > 1 then throwError "A4: {what} of {n} made {r.attempts.size} attempts"
  one "monotonicity" (monoRecordExt.getState env)
  one "goodness" (goodRecordExt.getState env)
  one "legality" (legalRecordExt.getState env)
  one "typing" (typedRecordExt.getState env)

/-! ## T3: a binder's identity (step P19.4) -/

@[logic] def t3a (f : N → N) (x : N) : N := f (f x)
@[logic] def t3b (x : N) (f : N → N) : N := f (f x)
set_option linter.unusedVariables false in
@[logic] def t3c (f : N → N) (f : N → N) (x : N) : N := f (f x)
@[logic] def t3r (g : N → N) (x : N) : N := g (g x)
@[logic] def t3w (g : ((N → N) → N) → N) : N := g (fun h => h (h N.zero))

/-- The construct where the key walk of `n`'s first attempt got stuck. -/
def stuckAt (env : Environment) (n : Name) : Option MonoTac.WalkStuck :=
  match (keysRecordOf env n).bind (·.attempts[0]?) |>.bind (·.outcome) with
  | some (KeysReason.walk c _) => some c
  | _ => none

/-- The cause of `n`'s key reason. -/
def keysCause (env : Environment) (n : Name) : String :=
  ((keysReasonOf env n).map ConnReason.cause).getD ""

run_cmd do
  let env ← getEnv
  -- The keys statement's leading binders: the supply, the frame, then the lift's parameters.
  unless stuckAt env ``t3a.L == some (.localApp (.stmt 2)) do throwError "T3: t3a {repr (stuckAt env ``t3a.L)}"
  unless stuckAt env ``t3b.L == some (.localApp (.stmt 3)) do throwError "T3: t3b {repr (stuckAt env ``t3b.L)}"
  -- Two parameters named `f`: the inner one is applied, told apart from the outer by position.
  unless stuckAt env ``t3c.L == some (.localApp (.stmt 3)) do throwError "T3: t3c {repr (stuckAt env ``t3c.L)}"
  -- Renamed: the same identity and cause.
  unless stuckAt env ``t3r.L == stuckAt env ``t3a.L do throwError "T3: renamed parameter"
  unless keysCause env ``t3r.L == keysCause env ``t3a.L do throwError "T3: renamed cause"
  -- A lambda-bound function applied under the lambda: a local the walk introduced, ordinary.
  unless stuckAt env ``t3w.L matches some (.localApp (.walk _)) do
    throwError "T3: t3w {repr (stuckAt env ``t3w.L)}"
  unless (keysReasonOf env ``t3w.L).all (!ConnReason.isFault ·) do throwError "T3: t3w is a fault"
  -- An anonymous local of a generated script: the continuation of `P17Tests.rf` at a fixed frame,
  -- a local the group proof's first phase introduced in the case `succ`.
  match (keysRecordOf env ``Cleap.Bridge.P17Tests.rf.L).bind (·.attempts[0]?) |>.bind (·.outcome) with
  | some (KeysReason.fixedFrame (.intro `succ 0 _) _) => pure ()
  | o => throwError "T3: rf {repr o}"

-- A5: the codec.
#guard MonoTac.binderOfIntro? (MonoTac.introName 7) == some (.stmt 7)
#guard MonoTac.binderOfIntro? (MonoTac.carrierName `succ.left 1 3) == some (.intro `succ.left 1 3)
#guard MonoTac.binderOfIntro? (MonoTac.walkName 0) == some (.walk 0)
#guard [`f, `b0, `_b, `_i, `_w, `x.«0»].all (MonoTac.binderOfIntro? · == none)

/-! ## A6: typing turned off is a state -/

set_option cleap.typing false in
@[logic] def offQ : N := N.zero

run_cmd do
  let env ← getEnv
  let some r := (typedRecordExt.getState env).find? ``offQ.L | throwError "A6: no record"
  unless r.off && r.attempts.isEmpty && r.final.isNone do throwError "A6: {repr r.off}"

/-- info: offQ: not typed: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.P19Tests.offQ.typed`; not conserving: not typed -/
#guard_msgs in #logic_typing offQ

end Cleap.Bridge.P19Tests
