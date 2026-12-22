import Lean
import Cleap.Meta.Atomic
import Cleap.Meta.MonoTac
library_module generator

/-!
# Cleap.Meta.Reason: typed reasons for a missing connection proof, shared (step P19.1)

Metaprogram module. doc/TASK-P19.md R1–R4, with Fable's ruling (D1, D2, D13). Step P18 gave key
consistency typed reasons (`Cleap.Meta.Keys`); this module is the part of that machinery every
connection shares, extracted without changing its behaviour:

* **Transport** (R1): a reason travels through an exception as `MessageData.tagged (tag ++ json)`,
  the tag one per connection (`ConnReason.tag`, D2). The throw site leaves the reason's display
  detail empty; the catch site renders Lean's message once and fills it in (`withDetail`).
* **Classification** (R3, R4): `classify` reads the reason a failed attempt's message carries, as
  data: Lean's resource limits by their own tags, a walk that got stuck by the walk's tag
  (`MonoTac.walkStuckTag`), the connection's own reasons by its tag. Closed world: an untagged
  message is a generator fault (`injected` when the attempt's own work completed and a test
  injected a failure at its label, else `unexpected`); a tag that doesn't decode, or a reason of
  another connection, is an unexpected fault, never an ordinary unsupported case.
* **Attempts** (R1, R3): `Attempt φ ρ` is one attempt (its form, its outcome); `Attempts.final`
  prefers a fault met by any attempt, then a limit, then the connection's preferred attempt, then
  the last; `Attempts.earlier` keeps what failed before a success, so a fault stays visible beside
  the success that followed it.
* **Presentation**: `message` (the full text, detail included) and `cause` (constructors and
  names only: what a pin and the totals show, never the detail).

The reasons themselves are per connection (R2): an inductive type each, with no catch-all
constructor carrying text (`KeysReason`, `MonoReason`, `GoodReason`, `LegalReason`,
`TypedReason`). `ConnReason.kind` says, totally, whether a reason is ordinary, a limit or a fault;
the generic functions use nothing else (D1).
-/

open Lean Elab Command

namespace Cleap.Meta

/-- Which resource ran out: told apart by Lean's own tags (`runtime.maxHeartbeats`,
`runtime.maxRecDepth`), never by text (step P18.1). -/
inductive Limit where
  | heartbeats
  | recDepth
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- What kind of generator fault (step P18.1, Fable's ruling D2.3): a failure a test injected into a
completed attempt (the injection option naming its label), or any other failure the generator did
not classify at its source (closed world: an untagged error is a fault). -/
inductive Fault where
  | injected
  | unexpected
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- What a reason is, for the generic functions (Fable's ruling D1): a fact about the program, a
resource limit, or a generator fault. -/
inductive ReasonKind where
  | ordinary
  | limit (l : Limit)
  | fault (f : Fault)
  deriving DecidableEq, Repr, Inhabited

/-- How a construct is shown in a cause. -/
def MonoTac.WalkStuck.render : MonoTac.WalkStuck → String
  -- A local's identity (`BinderRef`, step P19.4) is kept out of the cause (Fable's addendum F2,
  -- D8): the constructor only.
  | .localApp _ => "an application of a local"
  | .const n => s!"`{n}`"
  | .other => "another term"

/-- **The shape of a type**, as a cause shows it (step P19.2): its head's name, never its
arguments (they are display detail). -/
inductive TypeShape where
  /-- A type headed by a constant (`List.L`, `Cleap.Std.N.L`, `Prod.L`). -/
  | head (n : Name)
  /-- A type parameter (a local). -/
  | typeParam
  /-- A function type. -/
  | function
  /-- A universe (`Type`). -/
  | sort
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The shape of `ty` (already in weak head form where the caller needs it). -/
def TypeShape.of (ty : Expr) : TypeShape :=
  match ty.consumeMData.getAppFn with
  | .const n _ => .head n
  | .sort _ => .sort
  | .forallE .. => .function
  | _ => .typeParam

/-- How a type shape is shown in a cause. -/
def TypeShape.render : TypeShape → String
  | .head n => s!"`{n}`"
  | .typeParam => "a type parameter"
  | .function => "a function type"
  | .sort => "a universe"

/-- **Where a type without lemmas occurs** in a generated statement (step P19.2). -/
inductive TypeRole where
  /-- An argument's type. -/
  | arg
  /-- A continuation argument's type. -/
  | contArg
  /-- A continuation's result type. -/
  | contResult
  /-- The result type. -/
  | result
  /-- A match site's scrutinee type. -/
  | scrutinee
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- How a role is shown in a cause. -/
def TypeRole.render : TypeRole → String
  | .arg => "an argument type"
  | .contArg => "a continuation argument type"
  | .contResult => "a continuation result type"
  | .result => "the result type"
  | .scrutinee => "a scrutinee type"

/-- **Why the shared theorem emitter failed** (`Cleap.Meta.addTheorem`, step P19.2): its tactic left
goals or metavariables, or the name it adds is already taken (by a declaration of the user's). -/
inductive ProofFailure where
  | incomplete
  | nameTaken (n : Name)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The tag prefix of the shared emitter's failures, decoded by each connection's classifier. -/
def proofFailureTag : Name := `cleap.proofFailure

/-- Throws a shared emitter failure, tagged onto `msg`. -/
def throwProofFailure {α : Type} {m : Type → Type} [Monad m] [MonadError m] (f : ProofFailure)
    (msg : MessageData) : m α :=
  throwError (.tagged (proofFailureTag ++ Name.mkSimple (toJson f).compress) msg)

/-- **A connection's reason type** (step P19.1, D1). Laws, tested per instance: `kind (limit l d)
= .limit l`, `kind (fault f d) = .fault f`, `kind (withDetail r d) = kind r`, `cause (withDetail r d)
= cause r`, and `decode? (encode r) = some (.ok r)` for every constructor. -/
class ConnReason (ρ : Type) where
  /-- The tag prefix of this connection's reasons (D2: one per connection). -/
  tag : Name
  /-- A resource limit. -/
  limit : Limit → String → ρ
  /-- A generator fault. -/
  fault : Fault → String → ρ
  /-- The walk got stuck at a construct, where the connection's proofs use the shared walk;
  `none` where they don't (then the walk's tag is a fault). -/
  walk? : MonoTac.WalkStuck → Option ρ
  /-- A failure of the shared theorem emitter, where the connection's proofs use it; `none` where
  they don't (then its tag is a fault). -/
  proof? : ProofFailure → Option ρ
  /-- Ordinary, a limit or a fault (total). -/
  kind : ρ → ReasonKind
  /-- The reason with its display detail set, where it has one. -/
  withDetail : ρ → String → ρ
  /-- The full message, for display. -/
  message : ρ → String
  /-- The cause a pin and the totals show: constructors and names only. -/
  cause : ρ → String

/-- The reason tags of every connection: a well-formed tag of one connection is a fault at
another's classifier (D2). -/
def isReasonTag (p : Name) : Bool :=
  match p with
  | .str `cleap s => s.endsWith "Reason"
  | _ => false

/-- The node of a message that carries its tag: below the contexts Lean adds when it records or
reports one. Never inside a composition, so a wrapped inner reason isn't taken for the outer. -/
def peelContext : MessageData → MessageData
  | .withContext _ m | .withNamingContext _ m => peelContext m
  | m => m

section
variable {ρ : Type} [ConnReason ρ] [ToJson ρ] [FromJson ρ]

/-- The reason as a message to throw: the rendered text, tagged with the encoded reason. -/
def ConnReason.encode (r : ρ) : MessageData :=
  .tagged (ConnReason.tag ρ ++ Name.mkSimple (toJson r).compress) (ConnReason.message r : MessageData)

/-- The reason tagged onto a message of the throw site's own, shown in the user's naming context.
The throw site leaves the detail empty: the catch site renders the message once and fills it in, so a
failure caught and retried inside the generator costs no rendering. -/
def ConnReason.encodeWith (r : ρ) (msg : MessageData) : MessageData :=
  .tagged (ConnReason.tag ρ ++ Name.mkSimple (toJson r).compress) msg

/-- Throws a typed reason. -/
def throwReason {α : Type} {m : Type → Type} [Monad m] [MonadError m] (r : ρ) : m α :=
  throwError (ConnReason.encode r)

/-- **Decodes** the reason a message carries, if it carries one: `some (.ok r)`; `some (.error _)`
for a tag that doesn't decode or that belongs to another connection (a fault, never a fall-back
to text); `none` for an untagged message. Lean's resource limits are tagged too, and so is a walk
that got stuck (`MonoTac.walkStuckTag`). -/
def ConnReason.decode? (msg : MessageData) : Option (Except String ρ) :=
  match peelContext msg with
  | .tagged t _ =>
    if t == `runtime.maxHeartbeats then some (.ok (ConnReason.limit .heartbeats ""))
    else if t == `runtime.maxRecDepth then some (.ok (ConnReason.limit .recDepth ""))
    else match t with
      | .str p j =>
        if p == ConnReason.tag ρ then
          some (match Json.parse j >>= fromJson? with
            | .ok r => .ok r
            | .error e => .error s!"undecodable reason tag: {e}")
        else if p == MonoTac.walkStuckTag then
          some (match Json.parse j >>= fromJson? with
            | .ok c => match ConnReason.walk? (ρ := ρ) c with
              | some r => .ok r
              | none => .error "a walk's reason where this connection uses no walk"
            | .error e => .error s!"undecodable walk tag: {e}")
        else if p == proofFailureTag then
          some (match Json.parse j >>= fromJson? with
            | .ok f => match ConnReason.proof? (ρ := ρ) f with
              | some r => .ok r
              | none => .error "a theorem emitter's failure where this connection uses none"
            | .error e => .error s!"undecodable emitter tag: {e}")
        else if isReasonTag p then some (.error s!"a reason of another connection ({p})")
        else none
      | _ => none
  | _ => none

/-- **The reason of a failed attempt, at the catch site** (steps P18.1, P19.1): the reason the
message carries, or Lean's resource limit by its tag. Closed world: an untagged message is a
generator fault, `injected` when the attempt's own work completed and a test injected a failure
at its label, else `unexpected`; a tag that doesn't decode is an unexpected fault. -/
def ConnReason.classify (msg : MessageData) (detail : String) (completed injectedHere : Bool) : ρ :=
  match ConnReason.decode? (ρ := ρ) msg with
  | some (.ok r) => ConnReason.withDetail r detail
  | some (.error e) => ConnReason.fault .unexpected s!"{e}: {detail}"
  | none => ConnReason.fault (if completed && injectedHere then .injected else .unexpected) detail

/-- Whether a reason is a fault. -/
def ConnReason.isFault (r : ρ) : Bool :=
  match ConnReason.kind r with
  | .fault _ => true
  | _ => false

/-- Whether a reason is a resource limit. -/
def ConnReason.isLimit (r : ρ) : Bool :=
  match ConnReason.kind r with
  | .limit _ => true
  | _ => false

end

/-- **One attempt** (steps P18.2, P19.1): the form tried and its outcome, `none` when it
succeeded. -/
structure Attempt (φ ρ : Type) where
  form : φ
  outcome : Option ρ := none
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

namespace Attempts
variable {φ ρ : Type}

/-- The form that succeeded, if one did: the last attempt, when its outcome is a success. -/
def succeeded (as : Array (Attempt φ ρ)) : Option φ :=
  match as.back? with
  | some { form, outcome := none } => some form
  | _ => none

/-- **The reason recorded for a failed lift** (P17's rule): a fault met by any attempt, else a limit,
else the outcome of the first attempt `prefer` picks, else the last attempt's. A generator bug is
never pinned as an ordinary limitation, nor hidden behind a limit. -/
def final [ConnReason ρ] (as : Array (Attempt φ ρ)) (prefer : φ → Bool := fun _ => false) :
    Option ρ :=
  if (succeeded as).isSome then none else
  let rs := as.filterMap (·.outcome)
  (rs.find? ConnReason.isFault) <|> (rs.find? ConnReason.isLimit) <|>
  ((as.find? (prefer ·.form)).bind (·.outcome)) <|> rs.back?

/-- The reasons of the attempts that failed before the one that succeeded (R3: an unexpected
failure stays a fault, reported beside the success). -/
def earlier (as : Array (Attempt φ ρ)) : Array ρ :=
  if (succeeded as).isSome then as.pop.filterMap (·.outcome) else #[]

end Attempts

/-- **The connections** whose proofs a reason can refer to (Fable's ruling D4: an upstream cause is
a reference, looked up in that connection's record, never a copy). -/
inductive ConnKind where
  | keys
  | mono
  | good
  | legal
  | typed
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The name of a connection, as a cause shows it. -/
def ConnKind.render : ConnKind → String
  | .keys => "key consistency"
  | .mono => "monotonicity"
  | .good => "goodness"
  | .legal => "legality"
  | .typed => "typing"

/-- **Which statement a connection's attempt tried** (step P19.2), for the connections with one
statement per lift (keys has its own forms, `KeysForm`). -/
inductive ConnForm where
  /-- A plain function's statement. -/
  | plain
  /-- A group of match-site units, by induction. -/
  | group
  /-- A query's statement at every fuel. -/
  | query
  /-- A definition with parameters: its bundle (`f.R`). -/
  | bundle
  /-- A query's conservation (`q.wellTyped_iff_raw`). -/
  | conservation
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- **The record of one lift's proof of a connection** (step P19.2, D13): every attempt, in order,
with its outcome. `off` is a state, not a reason (Fable's ruling D6): the generator was turned off
here, so nothing was attempted. -/
structure ConnRecord (φ ρ : Type) where
  attempts : Array (Attempt φ ρ) := #[]
  off : Bool := false
  deriving Repr, Inhabited, ToJson, FromJson

namespace ConnRecord
variable {φ ρ : Type}

/-- The form that succeeded, if one did. -/
def succeeded (r : ConnRecord φ ρ) : Option φ := Attempts.succeeded r.attempts

/-- The reason recorded for a failed lift (`Attempts.final`). -/
def final [ConnReason ρ] (r : ConnRecord φ ρ) : Option ρ := Attempts.final r.attempts

/-- The reasons that failed before a success. -/
def earlier (r : ConnRecord φ ρ) : Array ρ := Attempts.earlier r.attempts

/-- A record of one attempt of `form`, with its outcome. -/
def single (form : φ) (outcome : Option ρ) : ConnRecord φ ρ := { attempts := #[{ form, outcome }] }

end ConnRecord

/-- **One typed attempt** (step P19.1): `x` run as one all-or-nothing unit (`Atomic.attempt`, with
the injection label `label`), its failure classified. -/
def attemptTyped {ρ : Type} [ConnReason ρ] [ToJson ρ] [FromJson ρ] (label : Name)
    (x : CommandElabM Unit) : CommandElabM (Option ρ) := do
  let completed ← IO.mkRef false
  let injectedHere := label != .anonymous &&
    Atomic.cleap.test.injectFailureAt.get (← getOptions) == label.toString
  match ← Atomic.attempt label (do x; completed.set true) (onError := (·.data)) with
  | .ok () => return none
  | .error e =>
    let detail ← (← addMessageContext e).toString
    -- Step P20.2 (R5): the source of the binder the reason is about, where one is known. Shown only.
    let detail := match (MonoTac.binderNote? e).bind (·.render?) with
      | some n => s!"{n}\n{detail}"
      | none => detail
    return some (ConnReason.classify e detail (← completed.get) injectedHere)

end Cleap.Meta
