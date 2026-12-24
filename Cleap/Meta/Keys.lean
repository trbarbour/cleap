import Cleap.Meta.Legal
import Cleap.Meta.Reason
import KicsLean.KeyShape
library_module generator

/-!
# Cleap.Meta.Keys: generated pathwise key consistency (step S5.2, C3)

Metaprogram module. doc/TASK-S5.md, S5.2, with Fable's design (REPORT-S5). The derivation's key
premise (`KicsLean.KeyCons σ t`: on the σ-path, one key carries one payload) follows from key
consistency in a frame and a region (`KicsLean.KeyS`, `KicsLean/KeyShape.lean`) with the empty
frame (`KicsLean.KeyS.keyCons`). The generator proves, for a lifted function `f.L`,

  `f.L.keys : ∀ args σ K (U), (hyps) → KicsLean.KeyS σ K R (f.L args)`

where the region `R` is `Region.under s` for a function with a supply `s` (the keys of the IDs
allocated below it), and a quantified `U` otherwise (a match site's unit, a function without
atoms of its own). Hypotheses: a connected argument is in the frame (`KeyS σ K ⊥ a`: every post
is the frame's, the posts of a shared value); a continuation maps frame values into its own
region (`under s'` for one with a supply `s'`, else `R`). The frame `K` is quantified, so a call
can share a value by `KeyS.bind`: where the plain walk fails, a guarded value passed into a call
is shared at its binding (`KeyS.share`, step P14; `shareGoal`, `cleap_keys_shared`).

Proofs are syntax-directed by `cleap_keys` (the walker of `Cleap.Meta.MonoTac`): the composition
lemmas keep sites' regions apart (`Disj`, closed by the generated site literals), a lemma's
region weakens to the goal's (`KeyS.weak`). A match site: all units at once by structural
induction on the scrutinee, the scrutinee in the frame; a choice and a guard of the scrutinee are
copied (`KeyS.choice_cong`, `KeyS.guard_cong`), a constructor's field is in the frame by its
inversion (`cleap_keys_inv`). Fuel wrappers by induction on the fuel.

A query `q` also gets

  `q.keyCons : ∀ n σ, KicsLean.KeyCons σ (q.L n Supply.root)`

pathwise key consistency at every fuel: no check at a fixed fuel (A10). A failure is recorded
(`#logic_keys`) and changes nothing else (K11).
-/

open Lean Elab Command Meta Term

namespace Cleap

/-- **`<|>`**: one alternative is on the σ-path, in the site's region. -/
theorem choice2_keys {α : Type} [KicsLean.NonDet α] [KicsLean.KeyShape α] {σ : KicsLean.Valuation}
    {K : KicsLean.ID → Option KicsLean.LinAtom} {U : KicsLean.Region} {i : KicsLean.ID}
    {a b : Unit → α} (ha : ∀ u, KicsLean.KeyS σ K U (a u)) (hb : ∀ u, KicsLean.KeyS σ K U (b u)) :
    KicsLean.KeyS σ K U (choice2 i a b) :=
  KicsLean.KeyS.choice fun
    | 0, _ => ha ()
    | 1, _ => hb ()
    | _ + 2, _ => KicsLean.KeyS.fail

/-- **`<|>` whose sides have guards** (step P23.1): each side with its own region, under its own
decision (doc/TASK-P23.md K1). The regions needn't be disjoint: only one side is on the σ-path, so
one key with two payloads on two sides is no fault (K3). -/
theorem choice2_keys_sides {α : Type} [KicsLean.NonDet α] [KicsLean.KeyShape α]
    {σ : KicsLean.Valuation} {K : KicsLean.ID → Option KicsLean.LinAtom} {U V : KicsLean.Region}
    {i : KicsLean.ID} {a b : Unit → α}
    (ha : ∀ u, KicsLean.choose σ i [0, 0] = some 0 → KicsLean.KeyS σ K U (a u))
    (hb : ∀ u, KicsLean.choose σ i [0, 0] = some 1 → KicsLean.KeyS σ K V (b u)) :
    KicsLean.KeyS σ K (KicsLean.Region.union U V) (choice2 i a b) :=
  KicsLean.KeyS.choice fun
    | 0, h => KicsLean.KeyS.sub (.inl (.refl U)) (ha () h)
    | 1, h => KicsLean.KeyS.sub (.inr (.refl V)) (hb () h)
    | _ + 2, _ => KicsLean.KeyS.fail

end Cleap

namespace Cleap.Meta

/-- The prefix of a rendered generator fault (step P17, S2): display only (step P18.1). -/
def faultPrefix : String := "key generator fault: "

/-- The prefix of a rendered resource limit (step P17, S2): display only (step P18.1). -/
def limitPrefix : String := "resource limit: "

/-- The beginning of a rendered reason in the fixed-parameter class (steps P16, P17.2): display
only (step P18.1). -/
def fixedFrameMsg : String := "key consistency: continuation hypothesis is stated at the fixed frame"

/-- Key-consistency proofs: `f.L ↦ f.L.keys`. -/
initialize keysExt : MapExt Name ← registerMapExt `Cleap.Meta.keysExt

/-- Why a lifted function has no key-consistency proof, **as text, for display only** (step
P18.1): rendered from the typed reason of its record (`keysFormExt`), which is what every check
reads. -/
initialize noKeysExt : MapExt String ← registerMapExt `Cleap.Meta.noKeysExt

/-! ## Typed reasons (step P18.1, doc/TASK-P18.md G1) -/

/-- **A type without key lemmas**, read off the type where the failure happens (step P18.1). -/
inductive KeysType where
  /-- A type with a head constant that has no key lemmas (`List.L`, a user type). -/
  | head (n : Name)
  /-- A type parameter: a sort (`α : Type`) or a type that is a local. -/
  | typeParam
  /-- A pair one of whose fields is a pair. -/
  | pairWithPairField
  /-- A pair of types, not both with key lemmas. -/
  | pairOfUnkeyed
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The class of a type without key lemmas, from the type itself (`ty` in weak head normal form). -/
def KeysType.of (ty : Expr) : KeysType :=
  match ty.getAppFn with
  | .const `Prod.L _ =>
    if ty.getAppArgs.any (·.isAppOf `Prod.L) then .pairWithPairField else .pairOfUnkeyed
  | .const n _ => .head n
  | _ => .typeParam

/-- How a type without key lemmas is shown in a cause (the text of step P15). -/
def KeysType.render : KeysType → String
  | .head n => s!"type `{n}`"
  | .typeParam => "a type parameter (`α : Type`)"
  | .pairWithPairField => "a pair with a pair field"
  | .pairOfUnkeyed => "a pair of types without key lemmas"

/-- Which resource ran out (step P18.1): the shared `Cleap.Meta.Limit` (step P19.1). -/
abbrev KeysLimit := Limit

/-- What kind of generator fault (step P18.1): the shared `Cleap.Meta.Fault` (step P19.1). -/
abbrev KeysFault := Fault

/-- The construct at which a key-consistency walk got stuck (`Cleap.Meta.WalkStuck`). -/
abbrev KeysConstruct := MonoTac.WalkStuck

/-- **Why a key-consistency proof is missing** (step P18.1, doc/TASK-P18.md G1), constructed where
the failure happens. `detail` is display text only (Lean's own message, a goal): no check reads it.
The class of a program (`KeysGap`) and its pinned cause are computed from the constructor and its
names (`KeysReason.gap`, `KeysReason.cause`); a dependent's class is recomputed from its callee's
record, never stored. -/
inductive KeysReason where
  /-- A query without a supply: no root region, so no `keyCons` is owed (*inapplicable*). -/
  | noSupply
  /-- It calls `c`, which has no key-consistency proof (*dependent*). -/
  | callee (c : Name)
  /-- A type it needs has no key lemmas. -/
  | noKeyLemmas (ty : KeysType) (detail : String)
  /-- The walk found no lemma; `construct` is where it got stuck. -/
  | walk (construct : KeysConstruct) (detail : String)
  /-- A continuation `f` whose hypothesis is at a fixed frame is used after a sharing step (P16). -/
  | fixedFrame (b : MonoTac.BinderRef) (detail : String)
  /-- A caller of the captured-form group `c` cannot give its captured parameter's hypothesis over
  future frames (the caller check of step P17.2); the walk got stuck at `construct`. -/
  | callerOfCaptured (c : Name) (construct : KeysConstruct) (detail : String)
  /-- The tactic left goals or metavariables: an ordinary missing proof, not a fault. -/
  | incomplete (detail : String)
  /-- A resource limit. -/
  | limit (kind : KeysLimit) (detail : String)
  /-- A generator fault: a bug, not a fact about the program. -/
  | fault (kind : KeysFault) (detail : String)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The tag prefix that carries a reason through an exception's message (D2). -/
def keysReasonTag : Name := `cleap.keysReason

/-- **The full message** of a reason, with its detail (display only: `noKeysExt`, diagnostics). -/
def KeysReason.message : KeysReason → String
  | .noSupply => "key consistency: a query without a supply has no root region"
  | .callee c => s!"it calls `{c}`, which has no key consistency proof"
  | .noKeyLemmas _ d | .walk _ d | .fixedFrame _ d | .incomplete d => d
  | .callerOfCaptured c _ d =>
    s!"{fixedFrameMsg}: a caller of `{c}` cannot give its captured parameter's hypothesis over future frames\n{d}"
  | .limit _ d => limitPrefix ++ d
  | .fault _ d => faultPrefix ++ d

/-- **The cause** a pin and the totals show (Fable's ruling D1.2): constructors and names only,
never `detail`. Empty for a dependent, whose cause is its root's. -/
def KeysReason.cause : KeysReason → String
  | .noSupply => "a query without a supply"
  | .callee _ => ""
  | .noKeyLemmas ty _ => s!"no key lemmas: {ty.render}"
  | .walk c _ => s!"the walk fails at {c.render}"
  | .fixedFrame _ _ => "a continuation hypothesis at a fixed frame (used after a sharing step)"
  | .callerOfCaptured c k _ =>
    s!"a continuation hypothesis at a fixed frame (a caller of `{c}`; the walk fails at {k.render})"
  | .incomplete _ => "a group's proof incomplete"
  | .limit .heartbeats _ => "a resource limit (heartbeats)"
  | .limit .recDepth _ => "a resource limit (recursion depth)"
  | .fault .injected _ => "a generator fault (injected by a test)"
  | .fault .unexpected _ => "a generator fault"

/-- The reason with its detail set (where it has one): the catch site's rendering. -/
def KeysReason.withDetail (r : KeysReason) (d : String) : KeysReason :=
  match r with
  | .noKeyLemmas ty _ => .noKeyLemmas ty d
  | .walk c _ => .walk c d
  | .fixedFrame f _ => .fixedFrame f d
  | .callerOfCaptured c k _ => .callerOfCaptured c k d
  | .incomplete _ => .incomplete d
  | .limit k _ => .limit k d
  | .fault k _ => .fault k d
  | r => r

/-- Ordinary, a limit or a fault (step P19.1, D1). -/
def KeysReason.kind : KeysReason → ReasonKind
  | .limit l _ => .limit l
  | .fault f _ => .fault f
  | _ => .ordinary

/-- Key consistency's reasons, in the shared machinery (step P19.1): the tag of step P18,
unchanged (D2). -/
instance : ConnReason KeysReason where
  tag := keysReasonTag
  limit := .limit
  fault := .fault
  walk? c := some (.walk c "")
  -- The shared emitter (`addKeysTheorem`): goals left are `incomplete`; a name taken stays a
  -- generator fault, as in step P18.
  proof?
    | .incomplete => some (.incomplete "")
    | .nameTaken _ => none
  kind := KeysReason.kind
  withDetail := KeysReason.withDetail
  message := KeysReason.message
  cause := KeysReason.cause

/-- The reason as a message to throw: the rendered text, tagged with the encoded reason (D2). -/
def KeysReason.encode (r : KeysReason) : MessageData := ConnReason.encode r

/-- The reason tagged onto a message of the throw site's own (`ConnReason.encodeWith`). -/
def KeysReason.encodeWith (r : KeysReason) (msg : MessageData) : MessageData :=
  ConnReason.encodeWith r msg

/-- Throws a typed reason (step P18.1). -/
def throwKeys {α : Type} {m : Type → Type} [Monad m] [MonadError m] (r : KeysReason) : m α :=
  throwReason r

/-- **Decodes** the reason a message carries, if it carries one (`ConnReason.decode?`). -/
def KeysReason.decode? (msg : MessageData) : Option (Except String KeysReason) :=
  ConnReason.decode? msg

-- Round trip over every constructor (Fable's ruling D2.1).
#guard [KeysReason.noSupply, .callee `a.L, .noKeyLemmas (.head `List.L) "d", .noKeyLemmas .typeParam "d",
    .noKeyLemmas .pairWithPairField "d", .noKeyLemmas .pairOfUnkeyed "d", .walk (.localApp (.stmt 0)) "d",
    .walk (.const `KicsLean.rigid2) "d", .walk .other "d", .fixedFrame (.stmt 2) "d",
    .callerOfCaptured `rf.L (.localApp (.intro `succ 1 0)) "d", .incomplete "d", .limit .heartbeats "d",
    .limit .recDepth "d", .fault .injected "d", .fault .unexpected "d"].all fun r =>
  match KeysReason.decode? r.encode with
  | some (.ok r') => r' == r
  | _ => false
#guard (KeysReason.decode? (m!"plain text")).isNone
#guard match KeysReason.decode? (.tagged (keysReasonTag ++ `bogus) m!"x") with
  | some (.error _) => true
  | _ => false

/-- **Which statement a generated key proof has** (step P17.1, doc/TASK-P17.md S1). -/
inductive KeysForm where
  /-- A plain function: every hypothesis at the frame of the call (the statement of step P14). -/
  | fixed
  /-- A group: its continuations' hypotheses over every frame extending the starting one (P16). -/
  | future
  /-- A group whose future-frame statement failed: the statement before P16, every hypothesis at
  the fixed frame. -/
  | fallback
  /-- A group whose units' captured parameters also carry the future-frame hypothesis, inside the
  group (step P17.2, S3). -/
  | captured
  /-- A query's key consistency at every fuel, `q.keyCons` (step P18.2: its record too). -/
  | query
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The name of a form, as the records and messages show it. -/
def KeysForm.label : KeysForm → String
  | .fixed => "fixed frame"
  | .future => "future frames"
  | .fallback => "fallback"
  | .captured => "future frames, captured parameters included"
  | .query => "query"

/-- Where a caller-supplied hypothesis is stated (step P18.3, G3). -/
inductive KeysFrame where
  /-- At the frame of the call. -/
  | fixed
  /-- Over every frame extending the starting one (`∀ K', FrameExt K K' → …`). -/
  | future
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- **One attempt** (step P18.2, G2): the form tried and its outcome, `none` when it succeeded. -/
abbrev KeysAttempt := Attempt KeysForm KeysReason

/-- **The record of one lift's key proof** (steps P17.1, P18.2, P18.3): every attempt, in the order
tried, each with its outcome, so a fault or a limit an earlier attempt met stays visible when a
later form succeeds. For a successful proof: whether it used a frame extension at all (`extended`:
a continuation, a recursive call or a captured parameter used after a sharing step,
`FrameExt.of_ext`, `.trans` or `.comp` in the proof); how many hypotheses of the group's statement
are over future frames (`futureHyps`, those a caller of the group's bodies supplies); and the
public statement's obligation, per hypothesis a caller supplies (`obligation`). A failed lift has a
record too (its attempts). -/
structure KeysRecord where
  attempts : Array KeysAttempt := #[]
  extended : Bool := false
  futureHyps : Nat := 0
  obligation : Array KeysFrame := #[]
  deriving Inhabited, Repr, ToJson, FromJson

/-- The form that succeeded, if one did: the last attempt, when its outcome is a success. -/
def KeysRecord.succeeded (r : KeysRecord) : Option KeysForm := Attempts.succeeded r.attempts

/-- **The reason recorded for a lift without keys** (P17's rule, kept): a fault met by any attempt,
else a limit, else the fallback's (the statement before P16), else the last attempt's. A generator
bug is never pinned as an ordinary limitation, nor hidden behind a limit. -/
def KeysRecord.final (r : KeysRecord) : Option KeysReason :=
  Attempts.final r.attempts (prefer := (· == .fallback))

/-- The reasons of the attempts that failed before the one that succeeded (P17's `earlier`). -/
def KeysRecord.earlier (r : KeysRecord) : Array KeysReason := Attempts.earlier r.attempts

/-- **What the future-frame generalisation was** for a proof in a future-frame form (step P18.3,
G3, Fable's ruling D5 and addendum F1), `none` for another form: a proper extension was used
(`extended`), or the hypotheses over future frames are used only at `FrameExt.refl` (`unused`).
There is no third value "nothing owed": every group statement quantifies each unit's own knot `k`
over future frames, so `futureHyps ≥ 1` for every group (tested over every record in
`Cleap.Bridge.P18Tests`). That knot hypothesis is internal, discharged by the group's own fuel
wrapper, never by a public caller: `futureHyps` counts it, the public `obligation` doesn't.
*Vacuous* is a different fact, of a call site at a frame (`KeyS.of_occupied_ext`), not of a record. -/
inductive KeysGeneralisation where
  | extended
  | unused
  deriving DecidableEq, Repr, Inhabited

/-- The generalisation of a record. -/
def KeysRecord.generalisation (r : KeysRecord) : Option KeysGeneralisation :=
  match r.succeeded with
  | some .future | some .captured => some (if r.extended then .extended else .unused)
  | _ => none

/-! ## The knot table (step P19.5, doc/TASK-P19.md R6; Fable's ruling D10, D11) -/

/-- How a public obligation is shown: one entry per hypothesis a caller supplies, in order. -/
def KeysFrame.render : KeysFrame → String
  | .fixed => "fixed"
  | .future => "future"

/-- **A row of the knot table** for a lift proved in a future-frame form (R6, D10), `none` for any
other record: the internal hypotheses over future frames (each unit's knot, discharged by the group's
fuel wrapper: at least one, which is R6's "every group has the obligation"); the public obligation
left after the wrapper, verbatim (one entry per hypothesis a caller supplies; empty is "no
caller-supplied hypothesis", never "nothing owed"); and the use, a fact about call sites, never a
property derived from one caller (R7): whether a call site in the proof uses a proper extension. -/
def KeysRecord.knotRow (r : KeysRecord) : Option String :=
  match r.succeeded with
  | some .future | some .captured =>
    let pub := if r.obligation.isEmpty then "no caller-supplied hypothesis"
      else ", ".intercalate (r.obligation.toList.map KeysFrame.render)
    let use := if r.extended then "a call site uses a proper extension"
      else "no call site observed uses one"
    some s!"internal {r.futureHyps} over future frames; public: {pub}; {use}"
  | _ => none

/-- **The knot table as per-module pin files** `knots/M.pin` (D11: the checked-in copy is per
module; a total appears only in a report, from a run): one line per lift, sorted. -/
def knotsPinTable (entries : Array (Name × Name × KeysRecord)) : List (String × String) := Id.run do
  let mut byFile : Std.HashMap String (Array String) := {}
  for (m, n, r) in entries do
    if let some row := r.knotRow then
      let p := s!"knots/{m.toString (escape := false)}.pin"
      byFile := byFile.insert p ((byFile.getD p #[]).push s!"{n.toString (escape := false)}: {row}")
  return (byFile.toList.map fun (p, ls) => (p, "\n".intercalate (ls.qsort (· < ·)).toList ++ "\n")).mergeSort
    (fun a b => a.1 ≤ b.1)

#guard knotsPinTable #[(`M, `g.L, { attempts := #[{ form := .future }], futureHyps := 1 }),
    (`M, `f.L, { attempts := #[{ form := .fixed }] }),
    (`N, `h.L,
      { attempts := #[{ form := .captured }], futureHyps := 2, extended := true,
        obligation := #[.fixed, .future] })] ==
  [("knots/M.pin", "g.L: internal 1 over future frames; public: no caller-supplied hypothesis; no call site observed uses one\n"),
   ("knots/N.pin", "h.L: internal 2 over future frames; public: fixed, future; a call site uses a proper extension\n")]

/-- How each lift's key proof was attempted: `f.L ↦ record` (steps P17.1, P18.2). -/
initialize keysFormExt : MapExt KeysRecord ← registerMapExt `Cleap.Meta.keysFormExt

/-- The record of a lift's key proof. -/
def keysRecordOf (env : Environment) (n : Name) : Option KeysRecord := (keysFormExt.getState env).find? n

/-- Why a lift has no key proof, typed (step P18.1); `none` when it has one or no record. -/
def keysReasonOf (env : Environment) (n : Name) : Option KeysReason := (keysRecordOf env n).bind (·.final)

/-- A hypothesis type over future frames: `∀ K', FrameExt _ K' → …` (step P18.3). -/
def isFutureHyp (ty : Expr) : Bool :=
  match ty with
  | .forallE _ _ (.forallE _ d _ _) _ => d.isAppOfArity ``KicsLean.FrameExt 2
  | _ => false

/-- The number of hypotheses over future frames in a statement: binder types of that shape anywhere
in it (a group's continuations' and captured parameters'; the induction's own quantifier over
frames is on the spine, not a binder type, and isn't counted). -/
def futureHypCount (stmt : Expr) : Nat :=
  go stmt
where
  go : Expr → Nat
    | .forallE _ d b _ => (if isFutureHyp d then 1 else 0) + go d + go b
    | .lam _ d b _ => go d + go b
    | .app f a => go f + go a
    | .mdata _ e => go e
    | _ => 0

/-- **The public statement's obligation** (step P18.3): for each hypothesis a caller supplies (a
binder whose type concludes in `KeyS`), whether it is stated over future frames. -/
def keysObligation (stmt : Expr) : Array KeysFrame :=
  go stmt #[]
where
  concludesKeyS : Expr → Bool
    | .forallE _ _ b _ => concludesKeyS b
    | e => e.isAppOfArity ``KicsLean.KeyS 7
  go : Expr → Array KeysFrame → Array KeysFrame
    | .forallE _ d b _, acc =>
      go b (if concludesKeyS d then acc.push (if isFutureHyp d then .future else .fixed) else acc)
    | _, acc => acc

/-- The connection of a type whose key-consistency lemmas were generated (`connectKeys`). -/
def keysConnection? (env : Environment) (ty : Expr) : Option Connection :=
  match connectionOfLifted env ty with
  | some c => match ty with
    | .const (.str t "L") [] => match findIn keysLemmasExt env t with
      | some ls => if ls.isEmpty then none else some c
      | none => none
    | _ => none
  | none => none

/-- A pair of types with key lemmas whose owner's key facts are imported (step P10.4,
`Cleap.Std.ProdGen`): a query may return it. -/
def isKeysPair (env : Environment) (ty : Expr) : Bool :=
  ty.isAppOfArity `Prod.L 2 && env.contains `Cleap.Std.ProdGen.mk_keys &&
    (keysConnection? env ty.appFn!.appArg!).isSome && (keysConnection? env ty.appArg!).isSome

/-- Whether a lemma name is an inversion (`T.L.C_keys_inv`). -/
def isKeysInv (n : Name) : Bool :=
  match n with
  | .str _ s => s.endsWith "_keys_inv"
  | _ => false

/-- The lemmas `cleap_keys` may use: the generic ones and every connected type's (inversions
excepted: `cleap_keys_inv` applies them forward). -/
def keysLemmaIdents (env : Environment) : Array Ident := Id.run do
  let mut out : Array Ident := #[
    mkCIdent ``KicsLean.ensure.L_keys, mkCIdent ``Cleap.choice2_keys,
    mkCIdent ``KicsLean.KeyS.fail, mkCIdent ``KicsLean.KeyS.cut,
    mkCIdent ``KicsLean.KeyS.choice_cong, mkCIdent ``KicsLean.KeyS.guard_cong,
    -- `atom!`: the atom, then its literal operand list.
    mkCIdent ``KicsLean.linAtom_keys, mkCIdent ``KicsLean.OpsKeys.nil,
    mkCIdent ``KicsLean.OpsKeys.cons]
  -- Tier 2 (step P15.3): the rigid combinators, an argument made known in its region, the
  -- continuations' in theirs; then one argument made known twice (after the disjoint form, which
  -- keeps regions apart); an embedded value.
  out := out ++ #[``KicsLean.rigid1_keys, ``KicsLean.rigidDec_keys, ``KicsLean.rigid2_keys,
    ``KicsLean.rigidDec2_keys, ``KicsLean.rigidCond2a_keys, ``KicsLean.rigidCond2b_keys,
    ``KicsLean.rigid3_keys, ``KicsLean.rigid2_keys_self, ``KicsLean.rigidDec2_keys_self,
    ``KicsLean.rigidCond2b_keys_self, ``KicsLean.KeyS.embedded].map mkCIdent
  for (_, ls) in (keysLemmasExt.getState env).toList do
    out := out ++ (ls.filter (!isKeysInv ·)).map mkCIdent
  -- The product owner's constructor (step P10.4): both fields' regions kept apart.
  if env.contains `Cleap.Std.ProdGen.mk_keys then
    out := out.push (mkCIdent `Cleap.Std.ProdGen.mk_keys)
  -- One computation in both fields (step P13.1, K3): a `let`-bound guarded value used as both
  -- fields shares its keys with one payload. Tried after `mk_keys`, which keeps regions apart;
  -- it applies only when the two fields are the same term.
  if env.contains `Cleap.Std.ProdGen.mk_keys_self then
    out := out.push (mkCIdent `Cleap.Std.ProdGen.mk_keys_self)
  if env.contains `Cleap.Std.ProdGen.hole_keys then
    out := out.push (mkCIdent `Cleap.Std.ProdGen.hole_keys)
  -- The open projections in a result (step G8.1).
  -- Any pair's (step G17.1), and two projections of one pair, which share its keys (tried after `mk_keys`).
  for n in [`Cleap.Std.ProdGen.fstO_hole_keys, `Cleap.Std.ProdGen.sndO_hole_keys,
      `Cleap.Std.ProdGen.mk_swap_keys, `Cleap.Std.ProdGen.mk_again_keys,
      `Cleap.Std.ProdGen.fstO_keys, `Cleap.Std.ProdGen.sndO_keys] do
    if env.contains n then out := out.push (mkCIdent n)
  -- A matched pair (step P12.3, N5): narrowing an unopened pair, by the owner's lemma.
  if env.contains `Cleap.Std.ProdGen.narrow_keys then
    out := out.push (mkCIdent `Cleap.Std.ProdGen.narrow_keys)
  return out

/-- The constructor inversions of every connected type. -/
def keysInvIdents (env : Environment) : Array Ident := Id.run do
  let mut out : Array Ident := #[]
  for (_, ls) in (keysLemmasExt.getState env).toList do
    out := out ++ (ls.filter isKeysInv).map mkCIdent
  -- An opened pair (step P12.3, N5): its fields are in the frame, by the owner's inversions.
  for l in [`Cleap.Std.ProdGen.mk_fst_keys_inv, `Cleap.Std.ProdGen.mk_snd_keys_inv] do
    if env.contains l then out := out.push (mkCIdent l)
  return out

/-- `cleap_keys_inv [l₁, …]`: for each hypothesis and each inversion `lᵢ` that applies to it,
adds the inversion's conclusion (a constructor's field is in the frame when the constructor
is). -/
elab "cleap_keys_inv " "[" ls:ident,* "]" : tactic => Tactic.withMainContext do
  let lemmas ← ls.getElems.mapM fun l => do
    mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo l)
  let mut g ← Tactic.getMainGoal
  let decls := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
  for d in decls do
    for l in lemmas do
      let s ← saveState
      try
        let e ← mkAppM' l #[d.toExpr]
        let ty ← instantiateMVars (← inferType e)
        if ty.hasMVar then s.restore; continue
        let (_, g') ← (← g.assert (← mkFreshUserName `hinv) ty e).intro1
        g := g'
      catch _ => s.restore
  Tactic.replaceMainGoal [g]

/-! ## Sharing at a binding (step P14) -/

/-- Whether `e` may post: it contains an atom (`&>`, `atom!`) or a call of a function with keys
(`heads`). A value without posts needs no sharing: it is in every frame. -/
def mayPost (heads : Array Name) (e : Expr) : Bool :=
  (e.find? fun s => match s.getAppFn.constName? with
    | some c => c == ``KicsLean.ensure.L || c == ``KicsLean.linAtom || heads.contains c
    | none => false).isSome

/-- The arguments of calls in `e` (a call: a function with keys, `heads`, or a local function),
outermost first, that are closed (no loose bound variable), not locals, and not already in the
frame (`frame`); the walk doesn't descend into a frame value. -/
partial def callArgs (heads : Array Name) (frame : Array Expr) (e : Expr) (acc : Array Expr) :
    Array Expr :=
  if frame.contains e then acc else
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let isCall := match f with
      | .const c _ => heads.contains c
      | .fvar _ => true
      | _ => false
    let acc := if isCall then
        args.foldl (init := acc) fun acc a =>
          if a.hasLooseBVars || a.isFVar || frame.contains a || acc.contains a then acc
          else acc.push a
      else acc
    args.foldl (init := acc) fun acc a => callArgs heads frame a acc
  | .lam _ _ b _ => callArgs heads frame b acc
  | .letE _ _ v b _ => callArgs heads frame b (callArgs heads frame v acc)
  | .mdata _ b => callArgs heads frame b acc
  | _ => acc

/-- The closed subterms of `e` that are applications, outermost first, except inside a value already
in the frame (step P23.1): where a value read by an atom and by the body it guards is found. -/
partial def closedApps (frame : Array Expr) (e : Expr) (acc : Array Expr) : Array Expr :=
  if frame.contains e then acc else
  match e with
  | .app .. =>
    let acc := if e.hasLooseBVars || acc.contains e then acc else acc.push e
    e.getAppArgs.foldl (init := acc) fun acc a => closedApps frame a acc
  | .lam _ _ b _ => closedApps frame b acc
  | .letE _ _ v b _ => closedApps frame b (closedApps frame v acc)
  | .mdata _ b => closedApps frame b acc
  | _ => acc

/-- How many times `e` occurs in `t` (as a subterm, counting nested occurrences). -/
partial def occurrences (e t : Expr) : Nat :=
  if t == e then 1 else
  match t with
  | .app f a => occurrences e f + occurrences e a
  | .lam _ d b _ => occurrences e d + occurrences e b
  | .forallE _ d b _ => occurrences e d + occurrences e b
  | .letE _ ty v b _ => occurrences e ty + occurrences e v + occurrences e b
  | .mdata _ b => occurrences e b
  | .proj _ _ b => occurrences e b
  | _ => 0

/-- The option cleap.test.keysRecursiveLast (step P16, T1): the walk shares a group's recursive calls after
the other origins instead of before. Test-only (set only in fixture modules, step E9's text check
in `scripts/test-checks.sh`): both orders must succeed (doc/TASK-P16.md Q4). -/
register_option cleap.test.keysRecursiveLast : Bool := {
  defValue := false
  descr := "test only (step P16): share a group's recursive calls last in the key walk"
}

/-- The tier 2 combinators (step P15.3): calls whose arguments are made known, so a guarded value
passed to one is an origin as for a function with keys. -/
def rigidHeads : Array Name :=
  #[``KicsLean.rigid1, ``KicsLean.rigid2, ``KicsLean.rigid3, ``KicsLean.rigidDec,
    ``KicsLean.rigidDec2, ``KicsLean.rigidCond2a, ``KicsLean.rigidCond2b]

/-- The term and the frame of a goal `KeyS σ K R t`: `t`, and the terms the context has in the frame
(`KeyS σ K ⊥ x`). -/
def termAndFrame? (g : MVarId) : MetaM (Option (Expr × Array Expr)) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  unless ty.isAppOfArity ``KicsLean.KeyS 7 do return none
  let mut frame : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let dty ← instantiateMVars d.type
    if dty.isAppOfArity ``KicsLean.KeyS 7 && dty.getAppArgs[5]!.isConstOf ``KicsLean.Region.bot then
      frame := frame.push dty.appArg!
  return some (ty.appArg!, frame)

/-- Whether `a` can be shared by `KeyS.share` and may need it: it may post (`mayPost`), and its type
has key lemmas. -/
def canShare (env : Environment) (heads : Array Name) (a : Expr) : MetaM Bool := do
  unless mayPost heads a do return false
  let aty ← whnf (← inferType a)
  return (keysConnection? env aty).isSome || isKeysPair env aty

/-- The closed subterms of `t` that it reads more than once, outermost first (step P23.1). One closed
subterm is one binding's value, with one set of supply sites (see `shareGoal`). -/
def readAgain (frame : Array Expr) (t : Expr) : Array Expr :=
  (closedApps frame t #[]).filter fun a => a != t && occurrences a t > 1

/-- **Whether a goal reads one guarded value more than once** (step P24.1, doc/TASK-P24.md K3): when the
walk that shares every such value is worth trying. -/
def readsGuardedAgain (env : Environment) (heads : Array Name) (g : MVarId) : MetaM Bool := do
  let (_, g) ← g.intros
  let some (t, frame) ← termAndFrame? g | return false
  g.withContext do (readAgain frame t).anyM (canShare env heads)

/-- **The origins of a goal `KeyS σ K R t`**: the guarded values `t` passes into calls that are
not in the frame. An origin is read off the term: the lift inlines a `let`, so a value bound
once appears as one closed subterm, the same term (with the same supply sites) at each of its
reads (Y3, see `shareGoal`). With `reads` (step P23.1) the guarded values that `t` reads more than
once anywhere come first, so that an atom's operand is shared with the body it guards. -/
def origins (env : Environment) (heads : Array Name) (g : MVarId) (recs : Array Name := #[])
    (reads : Bool := false) : MetaM (Array Expr) :=
  g.withContext do
    let some (t, frame) ← termAndFrame? g | return #[]
    let cands := callArgs heads frame t #[]
    -- Step P15.3: a value read more than once first (the walk shares the first origin at the
    -- top, so a value that also occurs inside another candidate must be shared before it).
    let cands := cands.filter (occurrences · t > 1) ++ cands.filter (occurrences · t ≤ 1)
    -- Step P16 (Q4): a recursive call of the group (`recs`) first, as an optimisation of search;
    -- correctness doesn't depend on it (`cleap.test.keysRecursiveLast` puts them last).
    let isRec (a : Expr) : Bool := match a.getAppFn.constName? with
      | some c => recs.contains c
      | none => false
    let cands := if cleap.test.keysRecursiveLast.get (← getOptions) then
        cands.filter (!isRec ·) ++ cands.filter isRec
      else cands.filter isRec ++ cands.filter (!isRec ·)
    let cands := if reads then readAgain frame t ++ cands else cands
    cands.filterM (canShare env (heads ++ recs))

/-- **Y1's rule in the walk** (step P14): shares the first origin `a` of the goal (outermost) by
`KicsLean.KeyS.share`, then the next ones in the consumer, and the producer's own inside it.
Returns the goals left for `cleap_keys`, in the order it must close them (the consumer fixes its
region, the producer its own, then their disjointness and the inclusion).

The consumer's frame `K'` extends `K`, so each frame value of the context (`KeyS σ K ⊥ x`) is
carried into `K'` (`KeyS.frame_mono`). A continuation's hypothesis is stated at `K` and is not
carried: a body that needs it after a sharing step gets no keys (recorded by `#logic_keys`).

**Why the rule is sound for the walk's origins (Y3).** `KeyS.share` is a theorem for any term
`a`; what the walk must get right is which reads are reads of *one* value. An origin is a
closed subterm of the lifted body: the lift inlines a `let`, so a value bound once and read
twice is one term, with one set of supply sites, and at a fixed valuation its posts and payloads
are one (`KeyS.eq`). Two evaluations of the same producer syntax are two terms (the lift gives
each its own supply sites), hence two origins, shared separately with disjoint regions (`Disj`
from the site literals). The same guard syntax inside two invocations with different
environments is two terms as well (different supplies or arguments), so it is never taken for
one origin. The origin comes from the binding, as the inlined term; step V13's sharing identity
(`G.eq_def`) would name it before inlining, when available. -/
partial def shareGoal (env : Environment) (heads : Array Name) (fuel : Nat) (g : MVarId)
    (recs : Array Name := #[]) (reads : Bool := false) : MetaM (List MVarId) := do
  if fuel == 0 then return [g]
  let (_, g) ← g.intros
  let os ← origins env heads g recs reads
  let some a := os[0]? | return [g]
  g.withContext do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    let args := ty.getAppArgs
    let K := args[4]!
    -- `KeyS.share`'s binders: σ, the two types, their instances, K, R, Ua, U, t, a.
    let La ← inferType a
    let nd ← synthInstance (mkApp (mkConst ``KicsLean.NonDet) La)
    let ks ← synthInstance (mkApp2 (mkConst ``KicsLean.KeyShape) La nd)
    let Ua ← mkFreshExprMVar (mkConst ``KicsLean.Region)
    let U ← mkFreshExprMVar (mkConst ``KicsLean.Region)
    let e := mkAppN (mkConst ``KicsLean.KeyS.share) #[args[3]!, La, args[0]!, nd, ks, args[1]!,
      args[2]!, K, args[5]!, Ua, U, args[6]!, a]
    let gs ← g.apply e
    let gs ← gs.filterM fun m => do
      return !(← instantiateMVars (← m.getType)).isConstOf ``KicsLean.Region
    -- An invariant of the generator: untagged, so a generator fault (step P18.1, closed world).
    let [hf, ha, hd, hs] := gs | throwError "sharing: unexpected goals {gs}"
    -- The consumer: `K'`, its growth, the producer in it; the context's frame values carried.
    let (fvs, hf) ← hf.introN 3
    let hf ← hf.withContext do
      let hext := mkFVar fvs[1]!
      let mut hf := hf
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let dty ← instantiateMVars d.type
        -- Step P16: a frame's growth from the group's starting frame (`FrameExt K₀ K`) composes
        -- with this step's, so the group's continuation hypotheses and induction hypotheses,
        -- quantified over extensions of `K₀`, apply under `K'`.
        if dty.isAppOfArity ``KicsLean.FrameExt 2 && dty.appArg! == K then
          let pr ← mkAppM ``KicsLean.FrameExt.of_ext #[d.toExpr, hext]
          let (_, hf') ← (← hf.assert (← mkFreshUserName `hfx) (← inferType pr) pr).intro1
          hf := hf'
          continue
        unless dty.isAppOfArity ``KicsLean.KeyS 7 do continue
        let dargs := dty.getAppArgs
        unless dargs[5]!.isConstOf ``KicsLean.Region.bot && dargs[4]! == K do continue
        let pr ← mkAppM ``KicsLean.KeyS.frame_mono #[hext, d.toExpr]
        let pty ← inferType pr
        let (_, hf') ← (← hf.assert (← mkFreshUserName `hfr) pty pr).intro1
        hf := hf'
      pure hf
    let hfs ← shareGoal env heads (fuel - 1) hf recs reads
    let has ← shareGoal env heads (fuel - 1) ha recs reads
    return hfs ++ has ++ [hd, hs]

/-- The functions with keys among the walk's lemmas (`f.keys ↦ f`), and the tier 2 combinators
(`rigidHeads`, step P15.3). -/
def keysHeads (ls : Array Name) : Array Name :=
  ls.filterMap (fun l => match l with
    | .str p "keys" => some p
    | _ => none) ++ rigidHeads

/-- `cleap_keys_shared [l₁, …]`: `cleap_keys [l₁, …]`; where it fails, the goal's origins are
shared first (`shareGoal`, step P14) and `cleap_keys` closes what is left. On failure the error
is the first attempt's, or says that a continuation's hypothesis is at a fixed frame (step P16).
`cleap_keys_shared [l₁, …] recursive_calls [g₁, …]`: the `gᵢ` are the group's own bodies (step
P16): a call of one (a recursive call) may post, and is an origin, shared first by default. -/
syntax (name := keysSharedTac) "cleap_keys_shared " "[" ident,* "]"
  (" recursive_calls " "[" ident,* "]")? : tactic

/-- **Why a shared goal failed, when a continuation is at a fixed frame** (step P16, T3): `g` is
`KeyS σ K' _ t` and `t` applies a local function `f` whose key hypothesis (a local whose
conclusion is `KeyS σ K _ (f …)`) is stated at a frame `K` other than `K'`. A function parameter's
hypothesis is stated at the frame where it was introduced (doc/TASK-P16.md Q2); the walk doesn't
infer the general one from it (Q3). The local's name as introduced: its reserved carrier, read
back by `MonoTac.binderOfIntro?` (step P19.4). -/
def fixedFrameCont? (g : MVarId) : MetaM (Option Name) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  unless ty.isAppOfArity ``KicsLean.KeyS 7 do return none
  let K' := ty.getAppArgs[4]!
  let t := ty.appArg!
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let found ← forallTelescopeReducing (← instantiateMVars d.type) fun xs c => do
      let c ← whnfR c
      unless c.isAppOfArity ``KicsLean.KeyS 7 do return none
      let f := c.appArg!.getAppFn
      -- A function's hypothesis only (step P17, F4): a frame value's own `KeyS σ K ⊥ p` is carried
      -- into every later frame (`KeyS.frame_mono`) and says nothing about a continuation.
      unless f.isFVar && c.appArg!.isApp do return none
      let K := c.getAppArgs[4]!
      -- The same frame, or a frame the hypothesis quantifies (a general one): not fixed.
      if K == K' || xs.contains K then return none
      if (t.find? fun s => s.getAppFn == f).isSome then
        return some (← f.fvarId!.getUserName)
      else return none
    if let some f := found then return some f
  return none

/-- **The key-consistency walk on the main goal** (step P18.1): `runWalk .keys` with the same
lemmas and fuel, its failure the typed reason `walk`, with the construct where the walk got stuck
(`keysStuckRef`, Fable's ruling D3) and the message `runWalk` gives (the keys mode records no atom
refusals). Lemma setup errors stay untagged (generator faults). -/
def keysWalk (ls : Array Ident) : Tactic.TacticM Unit := do
  let lemmas ← ls.mapM fun l => do
    let c ← realizeGlobalConstNoOverloadWithInfo l
    let e ← mkConstWithFreshMVarLevels c
    MonoTac.candOf .keys e (← inferType e)
  let g ← Tactic.getMainGoal
  MonoTac.resetWalk
  unless ← MonoTac.walk .keys lemmas 400 g do
    let c ← MonoTac.takeStuck
    let msg := m!"cleap_keys: no congruence lemma closes the goal{indentExpr (← g.getType)}"
    throwError (KeysReason.encodeWith (.walk c "") (← c.note msg))
  Tactic.replaceMainGoal []

/-- The first two attempts of `cleap_keys_shared` (step P14). -/
def keysSharedWalk (stx : Syntax) : Tactic.TacticM Unit := do
  let ls : Array Ident := stx[2].getSepArgs.map (⟨·⟩)
  let recIds : Array Ident :=
    if stx[4].getNumArgs == 0 then #[] else stx[4][2].getSepArgs.map (⟨·⟩)
  let s ← saveState
  try
    keysWalk ls
  catch ex =>
    s.restore
    let names ← ls.mapM fun l => realizeGlobalConstNoOverloadWithInfo l
    let recs ← recIds.mapM fun l => realizeGlobalConstNoOverloadWithInfo l
    let heads := keysHeads names
    let (_, g) ← (← Tactic.getMainGoal).intros
    -- No origin: nothing to share; the first attempt's error stands.
    if (← origins (← getEnv) heads g recs).isEmpty then s.restore; throw ex
    -- Set where a shared goal fails (an exception unwinds `let mut` updates, so a reference).
    let fixed ← IO.mkRef (none : Option Name)
    try
      let gs ← shareGoal (← getEnv) heads 8 g recs
      for sg in gs do
        if ← sg.isAssigned then continue
        Tactic.setGoals [sg]
        try keysWalk ls
        catch e =>
          fixed.set (← fixedFrameCont? sg)
          throw e
      Tactic.setGoals []
    catch _ =>
      let f? ← fixed.get
      s.restore
      -- Step P16 (T3): a continuation used after a sharing step, its hypothesis at a fixed frame.
      if let some f := f? then
        -- Step P19.4 (D18, D20): the identity in the payload, the printed name in the message only;
        -- a local without a carrier is a generator fault.
        let some b := MonoTac.binderOfIntro? f
          | throwError "a continuation at a fixed frame is a local `{f.eraseMacroScopes}` that carries no identity"
        let msg := m!"{fixedFrameMsg}: `{f}` is used after a sharing step extended the frame{indentD ex.toMessageData}"
        throwError (KeysReason.encodeWith (.fixedFrame b "") (← MonoTac.noteBinder b msg))
      throw ex

/-- **The walk with a region for each side of a choice** (step P23.1): the lemma `choice2_keys` gives
both sides one region. Where that region is open (the choice is the body of a guard), the first side
fixes it, and the other side's guards, at sites of their own, are outside it. `choice2_keys_sides`
gives each side its own. The guarded values read more than once are shared first (`origins`), which also
serves a goal without a choice (step P24.1). -/
def keysSidesWalk (stx : Syntax) : Tactic.TacticM Unit := do
  Atomic.checkpoint "keysSides"
  let ls : Array Ident := #[mkCIdent ``Cleap.choice2_keys_sides] ++ stx[2].getSepArgs.map (⟨·⟩)
  let recIds : Array Ident :=
    if stx[4].getNumArgs == 0 then #[] else stx[4][2].getSepArgs.map (⟨·⟩)
  let heads := keysHeads (← ls.mapM fun l => realizeGlobalConstNoOverloadWithInfo l)
  let recs ← recIds.mapM fun l => realizeGlobalConstNoOverloadWithInfo l
  for g in ← shareGoal (← getEnv) heads 8 (← Tactic.getMainGoal) recs (reads := true) do
    if ← g.isAssigned then continue
    Tactic.setGoals [g]
    keysWalk ls
  Tactic.setGoals []

/-- Whether the walk by sides is tried on the main goal: it has a choice (step P23.1), or it reads one
guarded value more than once (step P24.1). Leaves the state as it was. -/
def triesSides (stx : Syntax) : Tactic.TacticM Bool := do
  let g ← Tactic.getMainGoal
  if ((← instantiateMVars (← g.getType)).find? (·.isConstOf ``Cleap.choice2)).isSome then return true
  let names (ids : Array Syntax) : Tactic.TacticM (Array Name) :=
    ids.mapM fun l => realizeGlobalConstNoOverloadWithInfo l
  let recs ← if stx[4].getNumArgs == 0 then pure #[] else names stx[4][2].getSepArgs
  let heads := keysHeads (← names stx[2].getSepArgs) ++ recs
  let s ← saveState
  try readsGuardedAgain (← getEnv) heads g
  finally s.restore

/-- The attempts of `cleap_keys_shared`, in order: those of step P14, then the walk with a region
for each side and every guarded value that is read again shared (`keysSidesWalk`, steps P23.1 and P24.1),
only for a goal it may serve (`triesSides`). A proof found by the first attempts is found first and is
the same; the error of a goal that no attempt closes is still the first attempt's. A fault or a limit met
by the last attempt is reported, never hidden. -/
@[tactic keysSharedTac] def evalKeysShared : Tactic.Tactic := fun stx => do
  let s ← saveState
  try keysSharedWalk stx
  catch ex =>
    s.restore
    let ordinary (e : Exception) : Bool :=
      (ConnReason.classify e.toMessageData "" false false : KeysReason).kind == .ordinary
    unless ordinary ex do throw ex
    unless ← triesSides stx do throw ex
    try keysSidesWalk stx
    catch ex' =>
      s.restore
      if ordinary ex' then throw ex else throw ex'

/-- `KeyS σ K R t`. -/
def keysExpr (σ K R t : Expr) : MetaM Expr :=
  mkAppOptM ``KicsLean.KeyS #[none, none, none, σ, K, R, t]

/-- `Region.bot`. -/
def regionBot : Expr := mkConst ``KicsLean.Region.bot

/-- The region of an application with arguments `xs`: below its supply, if it has one, else
`R`. -/
def regionOf (xs : Array Expr) (R : Expr) : MetaM Expr := do
  for x in xs do
    if (← normArgTy (← inferType x)).isConstOf ``KicsLean.Supply then
      return mkApp (mkConst ``KicsLean.Region.under) x
  return R

/-- `FrameExt K K'`. -/
def frameExtExpr (K K' : Expr) : Expr := mkApp2 (mkConst ``KicsLean.FrameExt) K K'

/-- The type of frames, `ID → Option LinAtom`. -/
def frameTy : MetaM Expr :=
  mkArrow (mkConst ``KicsLean.ID) (mkApp (mkConst ``Option [0]) (mkConst ``KicsLean.LinAtom))

/-- Throws `noKeyLemmas` for the type `ty`, with the message `msg` as its detail (step P18.1). -/
def throwNoKeyLemmas {α : Type} (ty : Expr) (msg : MessageData) : MetaM α := do
  throwError (KeysReason.encodeWith (.noKeyLemmas (KeysType.of ty) "") msg)

mutual
/-- The hypothesis of an argument `x` (see the module doc), or `none` when it needs none.

A continuation's argument of function type (a function parameter passed through a group's knot,
`k s p x`, step P17.2) gets its own hypothesis: at the frame `K`, or, with `ext? = some K₀` (the
captured form), over every frame extending `K₀` (`argKeysExt`), so the knot can be given the
group's captured parameter, whose hypothesis is stated that way. -/
partial def argKeys (env : Environment) (σ K R x : Expr) (ext? : Option Expr := none) :
    MetaM (Option Expr) := do
  let ty ← normArgTy (← inferType x)
  if isPlainArg ty then return none
  -- A pair argument (the scrutinee of a pair match, step P11): the owner's `KeyS` for pairs.
  if (keysConnection? env ty).isSome || isKeysPair env ty then
    return some (← keysExpr σ K regionBot x)
  unless ty.isForall do throwNoKeyLemmas ty m!"key consistency: type `{ty}` has no key lemmas"
  forallTelescopeReducing ty fun as r => do
    let r ← whnf r
    unless (keysConnection? env r).isSome || isKeysPair env r do
      throwNoKeyLemmas r m!"key consistency: continuation result type `{r}` has no key lemmas"
    let R' ← regionOf as R
    let rec go (i : Nat) (hs : Array Expr) : MetaM Expr := do
      if h : i < as.size then
        let a := as[i]
        let aty ← normArgTy (← inferType a)
        if isPlainArg aty then go (i + 1) hs
        else if (keysConnection? env aty).isSome || isKeysPair env aty then
          withLocalDeclD (Name.mkSimple s!"ha{i}") (← keysExpr σ K regionBot a) fun ha =>
            go (i + 1) (hs.push ha)
        else if aty.isForall then
          -- Step P17.2: a function passed to the continuation.
          let hty? ← match ext? with
            | some K₀ => argKeysExt env σ K₀ R a ext?
            | none => argKeys env σ K R a
          match hty? with
          | some hty => withLocalDeclD (Name.mkSimple s!"ha{i}") hty fun ha => go (i + 1) (hs.push ha)
          | none => go (i + 1) hs
        else throwNoKeyLemmas aty m!"key consistency: continuation argument type `{aty}` has no key lemmas"
      else mkForallFVars (as ++ hs) (← keysExpr σ K R' (mkAppN x as))
    some <$> go 0 #[]

/-- **A hypothesis over future frames** (step P16, Q1): `argKeys` stated at every frame `K'` that
extends `K₀`, `∀ K', FrameExt K₀ K' → …`. With `ext? = some K₀` (step P17.2, the captured form),
the functions it takes get theirs over the extensions of `K₀` too. -/
partial def argKeysExt (env : Environment) (σ K₀ R x : Expr) (ext? : Option Expr := none) :
    MetaM (Option Expr) := do
  withLocalDeclD `K' (← frameTy) fun K' =>
    withLocalDeclD `hK' (frameExtExpr K₀ K') fun hK' => do
      match ← argKeys env σ K' R x ext? with
      | some t => return some (← mkForallFVars #[K', hK'] t)
      | none => return none
end

/-- Binds a hypothesis for each of `xs` that needs one. With `captured? = some K₀` (step P17.2),
a function's hypothesis is over the frames extending `K₀` (`argKeysExt`); a value's stays at `K`. -/
def withKeysHyps {α : Type} (env : Environment) (σ K R : Expr) (xs : Array Expr)
    (k : Array Expr → MetaM α) (pre : String := "h") (captured? : Option Expr := none) : MetaM α :=
  let rec go (i : Nat) (hs : Array Expr) : MetaM α := do
    if h : i < xs.size then
      let hty? ← match captured? with
        | some K₀ =>
          if (← normArgTy (← inferType xs[i])).isForall then argKeysExt env σ K₀ R xs[i] captured?
          else argKeys env σ K R xs[i]
        | none => argKeys env σ K R xs[i]
      match hty? with
      | some hty => withLocalDeclD (Name.mkSimple s!"{pre}{i}") hty fun hx => go (i + 1) (hs.push hx)
      | none => go (i + 1) hs
    else k hs
  termination_by xs.size - i
  go 0 #[]

/-- `withKeysHyps` with every hypothesis over the frames that extend `K₀` (`argKeysExt`). -/
def withKeysHypsExt {α : Type} (env : Environment) (σ K₀ R : Expr) (xs : Array Expr)
    (k : Array Expr → MetaM α) (pre : String := "h") (captured : Bool := false) : MetaM α :=
  let rec go (i : Nat) (hs : Array Expr) : MetaM α := do
    if h : i < xs.size then
      match ← argKeysExt env σ K₀ R xs[i] (if captured then some K₀ else none) with
      | some hty => withLocalDeclD (Name.mkSimple s!"{pre}{i}") hty fun hx => go (i + 1) (hs.push hx)
      | none => go (i + 1) hs
    else k hs
  termination_by xs.size - i
  go 0 #[]

/-- Binds the valuation and the frame. -/
def withSigmaK {α : Type} (k : Expr → Expr → MetaM α) : MetaM α := do
  let kTy ← mkArrow (mkConst ``KicsLean.ID)
    (mkApp (mkConst ``Option [0]) (mkConst ``KicsLean.LinAtom))
  withLocalDeclD `σ (mkConst ``KicsLean.Valuation) fun σ =>
    withLocalDeclD `K kTy fun K => k σ K

/-- The statement of `f : ty`: `∀ args σ K (U), hyps → KeyS σ K R (f args)`, `U` bound only
for a function without a supply. With `captured` (step P17.2, a group's fuel wrapper in the
captured form), a function argument's hypothesis is over the frames extending `K`. -/
def keysStmt (env : Environment) (f ty : Expr) (captured : Bool := false) : MetaM Expr :=
  forallTelescopeReducing ty fun xs res => do
    let res ← whnf res
    unless (keysConnection? env res).isSome || isKeysPair env res do
      throwNoKeyLemmas res m!"key consistency: result type `{res}` has no key lemmas"
    withSigmaK fun σ K => do
      let hasSupply ← xs.anyM fun x => do
        return (← normArgTy (← inferType x)).isConstOf ``KicsLean.Supply
      let body (U? : Option Expr) : MetaM Expr := do
        let R ← regionOf xs (U?.getD regionBot)
        withKeysHyps env σ K R xs (captured? := if captured then some K else none) fun hs => do
          mkForallFVars (xs ++ #[σ, K] ++ U?.toArray ++ hs) (← keysExpr σ K R (mkAppN f xs))
      if hasSupply then body none
      else withLocalDeclD `U (mkConst ``KicsLean.Region) fun U => body (some U)

/-- `e` without its `i`-th leading binder, when the rest doesn't use it (`(e', false)`), else
`(e, true)`. -/
def dropUnusedBinder (e : Expr) (i : Nat) : Expr × Bool :=
  match i, e with
  | 0, .forallE _ _ b _ => if b.hasLooseBVar 0 then (e, true) else (b.lowerLooseBVars 1 1, false)
  | i + 1, .forallE n d b bi =>
    let (b', used) := dropUnusedBinder b i
    (.forallE n d b' bi, used)
  | _, _ => (e, true)

/-- The walk's bookkeeping, for `predCallees` (its predicate is unused there). -/
def keysWalkInfo : ScopeWalk where
  what := "key consistency"
  suffix := `keys
  hasCtx := false
  pred _ _ _ := throwError "unused"
  isType _ _ := false
  isResult _ _ := false
  scrut _ _ _ _ _ := throwError "unused"
  lemmas := keysLemmaIdents
  close ls := `(tactic| cleap_keys [$ls,*])
  ext := keysExt
  noExt := noKeysExt
  -- Only `predCallees` runs on it: its one reason is a callee without keys (step P19.2).
  tagScope
    | .callee c, msg => KeysReason.encodeWith (.callee c) msg
    | _, msg => msg

/-- **The lifted functions that `n`'s value calls** (its own units `own` excepted), each callee's
key proof; a callee without one is the typed reason `callee` (step P18.1). Since step P19.2 the
shared `Cleap.Meta.predCallees`, whose walk tags the reason as key consistency's
(`keysWalkInfo.tagScope`): the copy of step P18 is consolidated. -/
def keysCallees (env : Environment) (n : Name) (own : Array Name := #[]) : MetaM (Array Name) :=
  predCallees keysWalkInfo env n own

/-- **Proves `stmt` by `tac` and adds it as the theorem `name`** (step P18.1; since step P19.2 the
shared `Cleap.Meta.addTheorem`, whose failures are tagged: goals or metavariables left are the
typed reason `incomplete`; a name taken stays a generator fault, as in step P18), then the
checkpoint `keys`. -/
def addKeysTheorem (name : Name) (stmt : Expr) (tac : TSyntax ``Parser.Tactic.tacticSeq) :
    TermElabM Unit := do
  addTheorem name stmt tac
  Cleap.Meta.Atomic.checkpoint "keys"

/-- The proof of a plain lift `f.L`, `f.L.keys`. -/
def keysPlain (lift : Name) : CommandElabM Unit := do
  let env ← getEnv
  let callees ← liftTermElabM <| keysCallees env lift
  let lemmas := keysLemmaIdents env ++ callees.map mkCIdent
  let fc ← liftTermElabM <| mkConstWithLevelParams lift
  let stmt ← liftTermElabM do keysStmt env fc (← inferType fc)
  let names := freshIdents stmt
  let unf ← liftUnfold env lift
  liftTermElabM <| addKeysTheorem (lift ++ `keys) stmt
    (← `(Parser.Tactic.tacticSeq|
      intro $names*
      simp only [$unf,*]
      cleap_keys_shared [$lemmas,*]))
  modifyEnv fun env => keysExt.addEntry env (lift, lift ++ `keys)
  recordGeneratedProofs #[lift ++ `keys]

/-- The proofs of a group of units (each with `u.G` and `u.L`), as `predGroup`: (1) all bodies
at once by structural induction on the scrutinee, in the frame; (2) the projections
`u.G.keys`; (3) the fuel wrappers by induction on the fuel; (4) `u.L.keys`. -/
def keysGroup (units : Array Name) (mode : KeysForm := .future) : CommandElabM Unit := do
  let general := mode != .fallback
  let captured := mode == .captured
  let env ← getEnv
  let m := units.size
  let gNames := units.map (· ++ `G)
  let lNames := units.map (· ++ `L)
  let mut callees : Array Name := #[]
  for g in gNames do callees := callees ++ (← liftTermElabM <| keysCallees env g lNames)
  -- The captured form composes frame growth (a captured parameter's hypothesis over extensions of
  -- `K₀`, given to a call at a later frame): `FrameExt.comp`.
  let lemmas := keysLemmaIdents env ++ callees.map mkCIdent ++
    (if captured then #[mkCIdent ``KicsLean.FrameExt.comp] else #[])
  let invs := keysInvIdents env
  let gIds := gNames.map mkCIdent
  let g0 ← liftTermElabM <| mkConstWithLevelParams gNames[0]!
  -- The statement of unit `gc` at the common values: `∀ σ K U x hx chs params phs, KeyS …`
  -- (with `pre` binders before `σ`).
  -- In the captured form (step P17.2, S3) a unit's function parameters carry their hypotheses over
  -- the frames extending `K₀`, inside the group.
  let unitBody (gc : Expr) (common params : Array Expr) (x σ K U : Expr)
      (k : Array Expr → Expr → MetaM Expr) (K₀ : Expr := K) : MetaM Expr := do
    let R ← regionOf params U
    withKeysHyps (pre := "hp") env σ K R params (captured? := if captured then some K₀ else none) fun phs => do
      k (params ++ phs) (← keysExpr σ K R (mkAppN gc (common ++ params ++ #[x])))
  -- 1. The bodies. Step P16 (Q1): the group's continuations' hypotheses (`chs`) are stated over
  -- every frame extending the starting one `K₀`, and the induction is at every such frame `K`
  -- (`∀ K, FrameExt K₀ K → …`), so a body may use a continuation or a recursive call after a
  -- sharing step has extended the frame (`shareGoal` composes the growth).
  --
  -- With `mode := .fallback` (`emitKeys`): the statement before step P16, the
  -- continuations' hypotheses at the fixed frame `K` and the induction at `K`.
  let (groupStmt, nCommon, nHead) ← liftTermElabM do
    forallTelescopeReducing (← inferType g0) fun xs _ => do
      let nCommon := m + 1
      unless nCommon < xs.size do throwError "unexpected unit shape"
      let common := xs[:nCommon].toArray
      let scrTy ← whnf (← inferType xs.back!)
      -- A pair scrutinee (step P12.3): the owner's lemmas for a matched pair (N5).
      unless (keysConnection? env scrTy).isSome || isKeysPair env scrTy do
        throwNoKeyLemmas scrTy m!"key consistency: scrutinee type `{scrTy}` has no key lemmas"
      if !general then
        return ← withSigmaK fun σ K => withLocalDeclD `U (mkConst ``KicsLean.Region) fun U =>
          withLocalDeclD `x scrTy fun x => do
          withLocalDeclD `hx (← keysExpr σ K regionBot x) fun hx => do
            withKeysHyps (pre := "hc") env σ K U common fun chs => do
              let conj ← gNames.mapM fun g => do
                let gc ← mkConstWithLevelParams g
                let tyj ← instantiateForall (← inferType gc) common
                forallTelescopeReducing tyj fun ps _ =>
                  unitBody gc common ps.pop x σ K U mkForallFVars
              return (← mkForallFVars (common ++ #[σ, K, U, x, hx] ++ chs) (mkAnds conj.toList),
                nCommon, nCommon + 4)
      withSigmaK fun σ K₀ => withLocalDeclD `U (mkConst ``KicsLean.Region) fun U =>
      withKeysHypsExt (pre := "hc") (captured := captured) env σ K₀ U common fun chs => do
      withLocalDeclD `x scrTy fun x => do
      withLocalDeclD `K (← frameTy) fun K => do
      withLocalDeclD `hK (frameExtExpr K₀ K) fun hK => do
        withLocalDeclD `hx (← keysExpr σ K regionBot x) fun hx => do
            let conj ← gNames.mapM fun g => do
              let gc ← mkConstWithLevelParams g
              let tyj ← instantiateForall (← inferType gc) common
              forallTelescopeReducing tyj fun ps _ =>
                unitBody gc common ps.pop x σ K U mkForallFVars (K₀ := K₀)
            let inner ← mkForallFVars #[K, hK, hx] (mkAnds conj.toList)
            return (← mkForallFVars (common ++ #[σ, K₀, U] ++ chs ++ #[x]) inner,
              nCommon, nCommon + 3 + chs.size + 1)
  let unfoldG ← unfoldTac gIds
  let groupName := units[0]! ++ `G_keys_all
  let names := freshIdents groupStmt nHead
  let xId := names.back!
  let close ← if general then `(tactic| cleap_keys_shared [$lemmas,*] recursive_calls [$gIds,*])
    else `(tactic| cleap_keys_shared [$lemmas,*])
  let inv ← `(tactic| cleap_keys_inv [$invs,*])
  liftTermElabM <| addKeysTheorem groupName groupStmt (← `(Parser.Tactic.tacticSeq|
    intro $names*
    induction $xId:ident <;> cleap_carry 0 <;> $inv:tactic <;> cleap_split_ands <;> $unfoldG:tactic <;>
      and_intros <;> cleap_carry 1 <;> $close:tactic))
  let mut proofs := #[groupName]
  -- 2. The projections `u.G.keys`, in the group statement's order.
  for j in [:m] do
    let gc ← liftTermElabM <| mkConstWithLevelParams gNames[j]!
    if !general then
      -- The fallback: the projection before step P16, unchanged.
      let stmt ← liftTermElabM do
        forallTelescopeReducing (← inferType gc) fun xs _ => do
          let common := xs[:nCommon].toArray
          let params := xs[nCommon:xs.size - 1].toArray
          let x := xs.back!
          withSigmaK fun σ K => withLocalDeclD `U (mkConst ``KicsLean.Region) fun U => do
            withLocalDeclD `hx (← keysExpr σ K regionBot x) fun hx => do
              withKeysHyps (pre := "hc") env σ K U common fun chs => do
                unitBody gc common params x σ K U fun bs concl =>
                  mkForallFVars (common ++ #[σ, K, U, x, hx] ++ chs ++ bs) concl
      let ns := freshIdents stmt
      let headCount := (← liftTermElabM do
        forallTelescopeReducing groupStmt fun ys _ => pure ys.size)
      let headNs := ns[:headCount].toArray
      let restNs := ns[headCount:].toArray
      let app ← `($(mkCIdent groupName) $(headNs.map (⟨·.raw⟩))*)
      let pr ← projTerm app j m
      let body ← if restNs.isEmpty then pure pr else `($pr $(restNs.map (⟨·.raw⟩))*)
      liftTermElabM <| addKeysTheorem (gNames[j]! ++ `keys) stmt
        (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
      proofs := proofs.push (gNames[j]! ++ `keys)
      continue
    let (stmt, hasU) ← liftTermElabM do
      forallTelescopeReducing (← inferType gc) fun xs _ => do
        let common := xs[:nCommon].toArray
        let params := xs[nCommon:xs.size - 1].toArray
        let x := xs.back!
        withSigmaK fun σ K => withLocalDeclD `U (mkConst ``KicsLean.Region) fun U => do
          withLocalDeclD `hx (← keysExpr σ K regionBot x) fun hx => do
            withKeysHypsExt (pre := "hc") (captured := captured) env σ K U common fun chs => do
              let st ← unitBody gc common params x σ K U fun bs concl =>
                mkForallFVars (common ++ #[σ, K, U, x, hx] ++ chs ++ bs) concl
              -- Step P16: a unit with a supply of its own doesn't use `U` when no continuation
              -- needs it; it isn't bound then, so a caller leaves no region open.
              return dropUnusedBinder st (nCommon + 2)
    -- Step P16 (Q2): the projection is stated at its starting frame, the group theorem
    -- instantiated at `K := K₀` (`FrameExt.refl`); its continuations' hypotheses are the general
    -- ones (Q3: they are not inferred from fixed-frame ones).
    let ns := freshIdents stmt
    let nChs := nHead - nCommon - 4
    let off := if hasU then 1 else 0
    let cNs := ns[:nCommon].toArray
    let σN := ns[nCommon]!
    let kN := ns[nCommon + 1]!
    let uT : Term ← if hasU then pure ⟨ns[nCommon + 2]!.raw⟩ else `(KicsLean.Region.bot)
    let xN := ns[nCommon + 2 + off]!
    let hxN := ns[nCommon + 3 + off]!
    let chNs := ns[nCommon + 4 + off:nCommon + 4 + off + nChs].toArray
    let restNs := ns[nCommon + 4 + off + nChs:].toArray
    let app ← `($(mkCIdent groupName) $(cNs.map (⟨·.raw⟩))* $(⟨σN.raw⟩) $(⟨kN.raw⟩) $uT
      $(chNs.map (⟨·.raw⟩))* $(⟨xN.raw⟩) $(⟨kN.raw⟩) (KicsLean.FrameExt.refl _) $(⟨hxN.raw⟩))
    let pr ← projTerm app j m
    let body ← if restNs.isEmpty then pure pr else `($pr $(restNs.map (⟨·.raw⟩))*)
    liftTermElabM <| addKeysTheorem (gNames[j]! ++ `keys) stmt
      (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
    proofs := proofs.push (gNames[j]! ++ `keys)
  -- 3. The fuel wrappers, by induction on the fuel.
  let gProofs := gNames.map fun g => mkCIdent (g ++ `keys)
  let closeL ← `(tactic| cleap_keys_shared [$(lemmas ++ gProofs),*])
  let lIds := lNames.map mkCIdent
  let lStmt ← liftTermElabM do
    withLocalDeclD `n (mkConst ``Nat) fun n => do
      let conj ← lNames.mapM fun l => do
        let lc ← mkConstWithLevelParams l
        keysStmt env (mkApp lc n) (← instantiateForall (← inferType lc) #[n]) captured
      mkForallFVars #[n] (mkAnds conj.toList)
  let unfoldL ← unfoldTac lIds
  let lName := units[0]! ++ `L_keys_all
  let nId := mkIdent `n
  let ihId := mkIdent `ih
  liftTermElabM <| addKeysTheorem lName lStmt (← `(Parser.Tactic.tacticSeq|
    intro $nId:ident
    induction $nId:ident with
    | zero => and_intros <;> cleap_carry 2 <;> $unfoldL:tactic <;> $closeL:tactic
    | succ $nId:ident $ihId:ident =>
      cleap_split_ands
      and_intros <;> cleap_carry 2 <;> $unfoldL:tactic <;> $closeL:tactic))
  proofs := proofs.push lName
  -- 4. The projections `u.L.keys`.
  for j in [:m] do
    let lc ← liftTermElabM <| mkConstWithLevelParams lNames[j]!
    let stmt ← liftTermElabM do keysStmt env lc (← inferType lc) captured
    let ns := freshIdents stmt
    let pr ← projTerm (← `($(mkCIdent lName) $(ns[0]!))) j m
    let restNs := ns[1:].toArray
    let body ← if restNs.isEmpty then pure pr else `($pr $(restNs.map (⟨·.raw⟩))*)
    liftTermElabM <| addKeysTheorem (lNames[j]! ++ `keys) stmt
      (← `(Parser.Tactic.tacticSeq| intro $ns*; exact $body))
    proofs := proofs.push (lNames[j]! ++ `keys)
  recordGeneratedProofs proofs
  for l in lNames do
    modifyEnv fun env => keysExt.addEntry env (l, l ++ `keys)

/-- `q.keyCons` for a query with a supply: key consistency on the σ-path at every fuel, from
`q.L.keys` in the empty frame (A10: no check at a fixed fuel). -/
def keysQuery (lift : Name) : CommandElabM Unit := do
  let env ← getEnv
  let base := lift.getPrefix
  let (res, withSupply) ← liftTermElabM do
    let ty ← inferType (← mkConstWithLevelParams lift)
    forallTelescopeReducing ty fun xs r => return (← whnf r, xs.size == 2)
  unless withSupply do throwKeys .noSupply
  -- The value type, and why the demand bound's posts are the key shape's: by definition for a
  -- connected type; for a pair (step P10.4), the owner's `posts_eq` from the fields'.
  let valueOf (ty : Expr) : CommandElabM Term := do
    let some c := keysConnection? env ty | throwError "key consistency: no connection for `{ty}`"
    pure (mkCIdent (c.toRef.getPrefix.getPrefix))
  let (T, hp) ← if isKeysPair env res then do
      let A ← valueOf res.appFn!.appArg!
      let B ← valueOf res.appArg!
      pure (← `($A × $B), ← `($(mkCIdent `Cleap.Std.ProdGen.posts_eq) (fun _ _ => rfl) (fun _ _ => rfl)))
    else pure (← valueOf res, ← `(fun _ _ => rfl))
  let keyCons := base ++ `keyCons
  atRoot <| withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) <|
    elabCommand (← `(command|
    theorem $(mkIdent keyCons):ident : ∀ (n : Nat) (σ : KicsLean.Valuation),
        KicsLean.KeyCons (β := $T) σ ($(mkCIdent lift) n KicsLean.Supply.root) :=
      fun n σ => KicsLean.KeyS.keyCons $hp
        ($(mkCIdent (lift ++ `keys)) n KicsLean.Supply.root σ (fun _ => none))))
  modifyEnv fun env => keysExt.addEntry env (base ++ `keyCons, keyCons)
  recordGeneratedProofs #[keyCons]

/-- The option cleap.test.keysMaxHeartbeats (step P17, T3): when nonzero, the heartbeat limit of the key
proofs' attempts (in thousands, as `maxHeartbeats`), so a fixture can make the generator meet a
real resource limit. Test-only (set only in fixture modules, step E9's text check). -/
register_option cleap.test.keysMaxHeartbeats : Nat := {
  defValue := 0
  descr := "test only (step P17): heartbeat limit of the key proofs' attempts"
}

/-- Whether a generated proof used a frame extension (`FrameExt.of_ext`, `.trans`, `.comp`; step
P17.1). -/
def usedExtension (env : Environment) (n : Name) : Bool :=
  match env.find? n |>.bind Cleap.Meta.valueOrProof? with
  | some v => (v.find? fun e => e.isConstOf ``KicsLean.FrameExt.of_ext ||
      e.isConstOf ``KicsLean.FrameExt.trans || e.isConstOf ``KicsLean.FrameExt.comp).isSome
  | none => false

/-- **The reason of a failed attempt, at the catch site** (step P18.1, Fable's ruling D2): the
reason the message carries (constructed where the failure happened), or Lean's resource limit by
its tag. Closed world: an untagged message is a generator fault, `injected` when the attempt's own
work completed and a test injected a failure at its label (the injection option), else
`unexpected`; a tag that doesn't decode is an unexpected fault. -/
def classifyAttempt (msg : MessageData) (detail : String) (completed injectedHere : Bool) :
    KeysReason :=
  ConnReason.classify msg detail completed injectedHere

-- A heartbeat or recursion limit, by Lean's tag; an untagged message, by the attempt's state.
#guard classifyAttempt (.tagged `runtime.maxHeartbeats m!"t") "t" false false == .limit .heartbeats "t"
#guard classifyAttempt (.tagged `runtime.maxRecDepth m!"t") "t" false false == .limit .recDepth "t"
#guard classifyAttempt m!"(kernel) x" "x" true true == .fault .injected "x"
#guard classifyAttempt m!"(kernel) x" "x" false true == .fault .unexpected "x"
#guard classifyAttempt m!"(kernel) x" "x" true false == .fault .unexpected "x"
#guard classifyAttempt (KeysReason.encode (.callee `c)) "" false false == .callee `c

/-- Tries to emit key consistency for a lifted group (after legality). A failure is recorded
for every unit and changes nothing else (K11). Every attempt is recorded for every lift, in
order, with its outcome (`keysFormExt`, steps P17.1, P18.2); a failed lift's message is rendered
from its typed reason into `noKeysExt`, for display. -/
def emitKeys (units : Array Name) (plain : Option Name) (lifts : Array Name) :
    CommandElabM Unit := do
  let targets := (lifts ++ units.map (· ++ `L)).toList.eraseDups
  let env ← getEnv
  -- Each lift's obligation is read from its own public statement `p.keys` (a group's members
  -- and auxiliary units have their own parameters; Codex on PR 264); the attempts, the
  -- generalisation and the hypotheses over future frames are the group's.
  let commit (names : List Name) (r : KeysRecord) : CommandElabM Unit :=
    for p in names do
      let env ← getEnv
      let r := match env.find? (p ++ `keys) with
        | some ci => if r.succeeded.isSome then { r with obligation := keysObligation ci.type } else r
        | none => r
      modifyEnv fun env => keysFormExt.addEntry env (p, r)
      if let some why := r.final then
        modifyEnv fun env => noKeysExt.addEntry env (p, why.message)
  -- Step P17 (T3): a fixture's heartbeat limit for the key proofs alone.
  let hb := cleap.test.keysMaxHeartbeats.get (← getOptions)
  let limited {α : Type} (x : CommandElabM α) : CommandElabM α :=
    if hb == 0 then x else withScope (fun sc => { sc with opts := maxHeartbeats.set sc.opts hb }) x
  -- What a successful proof's record says beyond its attempts (step P18.3): for a group the
  -- hypotheses over future frames and the use; each lift's obligation is added by `commit`.
  let succeeded (atts : Array KeysAttempt) (form : KeysForm) (grp? : Option Name) :
      CommandElabM KeysRecord := do
    let env ← getEnv
    let atts := atts.push { form }
    match grp? with
    | some g =>
      let futureHyps := match env.find? g with
        | some ci => futureHypCount ci.type
        | none => 0
      return { attempts := atts, extended := usedExtension env g, futureHyps }
    | none => return { attempts := atts }
  -- Step P16: a group first with its continuations' hypotheses over future frames; where that
  -- fails (a continuation that captures a parameter whose hypothesis is at a fixed frame, Q2),
  -- with the statement before P16, so no group loses the keys it had.
  -- The general attempt is labelled `u.keysGeneral` (an injected failure there tests the retry);
  -- a plain function's, `f.keys`, and the fallback's, `u.keysFallback` (step P17, T3).
  let rec_ ← limited <| match plain with
    | some l => do
      match ← attempt' (l.getPrefix ++ `keys) (keysPlain l) with
      | none => succeeded #[] .fixed none
      | some why =>
        -- Step P17.2 (S3): the caller check. A caller of a group in the captured form must give the
        -- captured parameter's hypothesis over future frames; where it can't (its own function
        -- parameter, at a fixed frame; a lambda capturing a frame value), the reason names it, in
        -- the fixed-parameter class. Only a walk failure: a dependent's reason, a type without key
        -- lemmas, a fault or a limit keeps its own cause (Codex on PR 252).
        let why ← match why with
          | .walk k d =>
            let captured := (← bodyUses l).find? fun c =>
              ((keysFormExt.getState env).find? c).any (·.succeeded == some .captured)
            pure <| match captured with
              | some c => .callerOfCaptured c k d
              | none => why
          | _ => pure why
        pure { attempts := #[{ form := .fixed, outcome := some why }] }
    | none => do
      let grp := units[0]! ++ `G_keys_all
      match ← attempt' (units[0]! ++ `keysGeneral) (keysGroup units) with
      | none => succeeded #[] .future grp
      | some whyGeneral =>
        let atts := #[{ form := .future, outcome := some whyGeneral : KeysAttempt }]
        match ← attempt' (units[0]! ++ `keysFallback) (keysGroup units .fallback) with
        | none => succeeded atts .fallback grp
        | some whyFallback =>
          let atts := atts.push { form := .fallback, outcome := some whyFallback }
          -- Step P17.2 (S3): only when both fail, and only for a group with a function parameter,
          -- its hypothesis over future frames, inside the group (never a promotion, S4: a group
          -- the older proof reaches keeps it).
          unless ← hasFunctionParam units do return { attempts := atts }
          match ← attempt' (units[0]! ++ `keysCaptured) (keysGroup units .captured) with
          | none => succeeded atts .captured grp
          | some whyCaptured =>
            pure { attempts := atts.push { form := .captured, outcome := some whyCaptured } }
  commit targets rec_
  if rec_.final.isSome then return
  -- The query's premise; its failure costs only `keyCons` (its record, step P18.2).
  if let some l := plain then
    if ← isQueryLift l then
      let kc := l.getPrefix ++ `keyCons
      match ← attempt' Name.anonymous (keysQuery l) with
      | none => commit [kc] { attempts := #[{ form := .query }] }
      | some why => commit [kc] { attempts := #[{ form := .query, outcome := some why }] }
where
  /-- Whether a unit of the group has a parameter of function type (between the common values and
  the scrutinee), the captured form's precondition (step P17.2). -/
  hasFunctionParam (units : Array Name) : CommandElabM Bool := liftTermElabM do
    let nCommon := units.size + 1
    units.anyM fun u => do
      let g ← mkConstWithLevelParams (u ++ `G)
      forallTelescopeReducing (← inferType g) fun xs _ => do
        if xs.size ≤ nCommon + 1 then return false
        xs[nCommon:xs.size - 1].toArray.anyM fun p => return (← normArgTy (← inferType p)).isForall
  /-- `attempt` with an injection label (`Atomic.attempt`), the reason typed (`classifyAttempt`). -/
  attempt' (label : Name) (x : CommandElabM Unit) : CommandElabM (Option KeysReason) :=
    attemptTyped label x

/-! ## `keycons`: the rule on hand-written terms (V2) -/

/-- A key posted twice on one path of `e` with payloads not shown equal: the first atom guard
below another with the same key and a different payload (`anc`: the atom guards above). -/
partial def keyClash? (e : Expr) (anc : List (Expr × Expr)) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let e ← instantiateMVars e
  match e with
  | .lam .. => lambdaTelescope e fun _ b => keyClash? b anc
  | .mdata _ b => keyClash? b anc
  | _ =>
    let args := e.getAppArgs
    let isGuard := match e.getAppFn.constName? with
      | some (.str _ "guard") => decide (args.size ≥ 3)
      | _ => false
    if isGuard then
      let g := args[args.size - 3]!
      let c := args[args.size - 2]!
      let x := args[args.size - 1]!
      if c.isAppOfArity ``KicsLean.Constraint.atom 1 then
        let a := c.appArg!
        for (g', a') in anc do
          if (← isDefEq g g') && !(← isDefEq a a') then return some (g, a', a)
        return ← keyClash? x ((g, a) :: anc)
      return ← keyClash? x anc
    for a in args do
      if let some r ← keyClash? a anc then return some r
    return none

/-- `keycons [d₁, …]` proves `KeyCons σ t` for a term `t` (after unfolding the `dᵢ`) by the
generated rule (step S5.2, V2): a fresh atom guard extends the frame with its payload
(`KeyS.guard_fresh`), a reused key must carry the frame's payload (`KeyS.guard_known'`), a choice
is proved per alternative under its decision. On failure it names a key posted twice on one path
with payloads it cannot show equal. -/
syntax (name := keyconsTac) "keycons " "[" ident,* "]" : tactic

@[tactic keyconsTac] def evalKeycons : Tactic.Tactic := fun stx => do
  let ds : Array Ident := stx[2].getSepArgs.map (⟨·⟩)
  unless ds.isEmpty do
    let ls ← ds.mapM fun d => `(Parser.Tactic.simpLemma| $d:ident)
    Tactic.evalTactic (← `(tactic| simp only [$ls,*]))
  let g ← Tactic.getMainGoal
  let t ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    match ty.getAppArgs.back? with
    | some t => pure t
    | none => throwError "keycons: the goal is not `KeyCons σ t`"
  let lemmas : Array Ident := #[mkCIdent ``KicsLean.KeyS.guard_known',
    mkCIdent ``KicsLean.KeyS.guard_fresh, mkCIdent ``KicsLean.KeyS.guard_bind,
    mkCIdent ``KicsLean.KeyS.choice, mkCIdent ``KicsLean.KeyS.fail, mkCIdent ``KicsLean.KeyS.cut,
    mkCIdent ``KicsLean.KeyS.hole,
    -- A reference term spells its guards and choices as constructors.
    mkCIdent ``KicsLean.N.L.guard_known_keys, mkCIdent ``KicsLean.N.L.guard_fresh_keys,
    mkCIdent ``KicsLean.N.L.guard_bind_keys, mkCIdent ``KicsLean.N.L.choice_keys,
    mkCIdent ``KicsLean.N.L.succ_keys, mkCIdent ``KicsLean.N.L.zero_keys]
  let s ← saveState
  try
    Tactic.evalTactic (← `(tactic| apply KicsLean.KeyS.keyCons (fun _ _ => rfl)))
    let gs ← Tactic.getGoals
    let some main := gs.head? | throwError "keycons: no goal"
    Tactic.setGoals [main]
    Tactic.evalTactic (← `(tactic| cleap_keys [$lemmas,*]))
    Tactic.setGoals []
  catch _ =>
    s.restore
    match ← g.withContext (keyClash? t []) with
    | some (k, a, a') =>
      throwError "keycons: key {k} is posted twice on one path with payloads{indentExpr a}\nand{indentExpr a'}\nnot shown equal"
    | none => throwError "keycons: no proof by the generated rule"

/-- `#logic_keys f`: the key-consistency proof generated for `f` (step S5.2, C3) and, for a
query, `f.keyCons`; or why there is none. -/
syntax (name := logicKeys) "#logic_keys " ident : command

@[command_elab logicKeys] def elabLogicKeys : CommandElab := fun stx => do
  let lift ← liftCoreM <| realizeGlobalConstNoOverload (mkIdentFrom stx[1] (stx[1].getId ++ `L))
  let q := lift.getPrefix
  let shown := stx[1].getId
  let env ← getEnv
  let msg := match keysExt.getState env |>.find? lift with
    | some t => s!"keys: {t.replacePrefix q shown}"
    | none => s!"no keys: {(noKeysExt.getState env).find? lift |>.getD "not a lifted function"}"
  let qmsg := match keysExt.getState env |>.find? (q ++ `keyCons) with
    | some t => s!"; key consistency: {t.replacePrefix q shown}"
    | none => match (noKeysExt.getState env).find? (q ++ `keyCons) with
      -- Step G15.2 (Y7): no key consistency is missing where none is owed.
      | some why =>
        if why == KeysReason.noSupply.message then
          "; key consistency: not needed (the program takes no supply: it has no choice, unknown or atom \
            whose identity could clash)"
        else s!"; no key consistency: {why}"
      | none => ""
  logInfo m!"{shown}: {msg}{qmsg}"

/-! ## The programs without keys, classified (step P15.1) -/

/-- The three classes of a generated program without a key-consistency proof (doc/TASK-P15.md
X1). A program of the second or third class is neither known consistent nor known inconsistent
(X2): only a proof is missing. -/
inductive KeysGap where
  /-- Nothing is owed: a query without a supply has no root region, so no `keyCons`. -/
  | inapplicable
  /-- The walk, or a type's key lemmas, don't reach it. -/
  | missing
  /-- It fails only because a function it calls has no keys. -/
  | dependent
  deriving DecidableEq, Repr, Inhabited

/-- The class of a reason (step P18.1): computed from the constructor, never from text. -/
def KeysReason.gap : KeysReason → KeysGap
  | .noSupply => .inapplicable
  | .callee _ => .dependent
  | _ => .missing

/-- Whether a reason is a generator fault. -/
def KeysReason.isFault : KeysReason → Bool
  | .fault .. => true
  | _ => false

/-- What a dependent's chain of callees ends at (step P17.3): a local fact's reason, a callee with
no record, or a cycle. -/
inductive KeysRoot where
  | fact (r : KeysReason)
  | noRecord (c : Name)
  | cycle
  deriving Inhabited, Repr

/-- One entry of the inventory: the program, its class, what its chain ends at (for a dependent,
the root cause of the program it calls, followed to a program that isn't dependent) and, for a
dependent, that root program. -/
structure KeysGapEntry where
  name : Name
  /-- The module that recorded this program's own fact. -/
  module : Name := .anonymous
  gap : KeysGap
  rootCause : KeysRoot
  root : Name
  /-- The module that recorded the root's fact (step P17.3): where a walk failure is located. -/
  rootModule : Name := .anonymous
  /-- Its other evidence, as `keysEvidenceKinds`: whether `n.mono`, `n.legal`, `n.good`, `n.typed`
  exist (Fable's ruling on P15: key consistency is the specific gap only where there is other
  evidence). -/
  evidence : Array Bool
  deriving Inhabited

/-- The cause of an entry, rendered (constructors and names only). -/
def KeysGapEntry.cause (e : KeysGapEntry) : String :=
  match e.rootCause with
  | .fact r => r.cause
  | .noRecord c => s!"a callee without a record, `{c}`"
  | .cycle => "a cycle of callees"

/-- The other kinds of evidence the inventory shows beside a program without keys. -/
def keysEvidenceKinds : Array Name := #[`mono, `legal, `good, `typed]

/-- Whether a program without keys has other evidence: at least monotonicity. -/
def KeysGapEntry.hasOther (e : KeysGapEntry) : Bool := e.evidence[0]?.getD false

/-- The module of a declaration, as a cause's location. -/
def keysModuleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

/-- The name of a class, as a pin line shows it. -/
def KeysGap.label : KeysGap → String
  | .inapplicable => "inapplicable"
  | .missing => "missing proof"
  | .dependent => "dependent"

/-- **A local fact** (step P17.3, doc/TASK-P17.md S6): one recorded program without keys, with
the module that recorded it and its typed reason (step P18.1). A dependent's fact names the callee
its reason names and has no cause of its own: its class and cause are recomputed from the callees'
facts (`keysClassify`), never pinned, since a callee gaining keys changes a caller's class without
editing the caller's module. -/
structure KeysFact where
  name : Name
  module : Name
  reason : KeysReason
  /-- As `keysEvidenceKinds`. -/
  evidence : Array Bool := #[]
  deriving Inhabited, Repr

/-- The class of a fact. -/
def KeysFact.gap (f : KeysFact) : KeysGap := f.reason.gap

/-- For a dependent, the callee its reason names. -/
def KeysFact.callee (f : KeysFact) : Option Name :=
  match f.reason with
  | .callee c => some c
  | _ => none

/-- Whether a fact is local (S6): *inapplicable*, or *missing proof* with its cause. -/
def KeysFact.isLocal (f : KeysFact) : Bool := f.gap != .dependent

/-- The pin line of a local fact: the declaration, its class, its cause. -/
def KeysFact.pinLine (f : KeysFact) : String :=
  s!"{f.name.toString (escape := false)}: {f.gap.label}: {f.reason.cause}"

/-- The facts of recorded reasons `(module, name, reason)`. -/
def keysFacts (env : Environment) (recs : Array (Name × Name × KeysReason)) : Array KeysFact :=
  recs.map fun (m, n, r) =>
    { name := n, module := m, reason := r,
      evidence := keysEvidenceKinds.map fun k => env.contains (n ++ k) }

/-- **The classification** (step P15.1 X1, recomputed as step P17.3 S6 asks): every fact, a
dependent's cause its root's, followed through the callees the facts name (at most as many steps
as there are facts; a callee without a fact ends the chain). Pure: the check computes it from the
local facts of every module. -/
def keysClassify (facts : Array KeysFact) : Array KeysGapEntry :=
  let find (c : Name) := facts.find? (·.name == c)
  let rec root (fuel : Nat) (c : Name) : Name × KeysRoot :=
    match fuel, find c with
    | 0, _ => (c, .cycle)
    | _, none => (c, .noRecord c)
    | f + 1, some fc => match fc.callee with
      | some c' => if c' == c then (c, .cycle) else root f c'
      | none => (c, .fact fc.reason)
  let modOf (c : Name) : Name := (find c).map (·.module) |>.getD .anonymous
  facts.map fun f =>
    match f.callee with
    | some c =>
      let (r, rc) := root facts.size c
      { name := f.name, module := f.module, gap := f.gap, rootCause := rc, root := r,
        rootModule := modOf r, evidence := f.evidence }
    | none => { name := f.name, module := f.module, gap := f.gap, rootCause := .fact f.reason, root := f.name,
                rootModule := f.module, evidence := f.evidence }

/-- **The per-module pins of the local facts** (step P17.3, S7; integration rule 2): one file
`keys/M.pin` per module with a local fact, its lines the local facts it recorded, sorted. A module
with only dependents (or none) has no file. -/
def keysPinTable (facts : Array KeysFact) : List (String × String) := Id.run do
  let mut byFile : Std.HashMap String (Array String) := {}
  for f in facts do
    unless f.isLocal do continue
    let p := s!"keys/{f.module.toString (escape := false)}.pin"
    byFile := byFile.insert p ((byFile.getD p #[]).push f.pinLine)
  return (byFile.toList.map fun (p, ls) => (p, "\n".intercalate (ls.qsort (· < ·)).toList ++ "\n")).mergeSort
    (fun a b => a.1 ≤ b.1)

/-- The records of an environment, `(module, name, record)`: each imported module's own entries,
and the current module's; one per name, the last recorded (as the map's state has it: a group
records each unit's lift under both of its lists, `emitKeys`). -/
def keysRecordEntries (env : Environment) (current : Bool := true) (imported : Bool := true) :
    Array (Name × Name × KeysRecord) := Id.run do
  let mut out := #[]
  if imported then
    for h : i in [:env.header.moduleNames.size] do
      for (n, r) in keysFormExt.getModuleEntries env i do
        out := out.push (env.header.moduleNames[i], n, r)
  if current then
    for (n, r) in keysFormExt.getEntries env do
      out := out.push (env.mainModule, n, r)
  let mut seen : NameMap (Name × Name × KeysRecord) := {}
  for r in out do seen := seen.insert r.2.1 r
  return (seen.toList.map (·.2)).toArray.qsort fun a b => a.2.1.lt b.2.1

/-- The reasons of the lifts without keys, `(module, name, reason)` (step P18.1: from the typed
records, never from `noKeysExt`'s text). -/
def keysRecords (env : Environment) (current : Bool := true) (imported : Bool := true) :
    Array (Name × Name × KeysReason) :=
  (keysRecordEntries env current imported).filterMap fun (m, n, r) => r.final.map (m, n, ·)

/-- **The inventory** (step P15.1): every recorded program without keys, classified (X1), from
the local facts (step P17.3). -/
def keysInventory (env : Environment) : Array KeysGapEntry :=
  keysClassify (keysFacts env (keysRecords env))

/-- **Whether the classification is complete** (step P17.3, Fable's ruling): every dependent's
chain ends at a local fact, with no cycle. The violations, count-free. -/
def keysChainGaps (es : Array KeysGapEntry) : Array String :=
  es.filterMap fun e =>
    match e.gap, e.rootCause with
    | .dependent, .noRecord _ | .dependent, .cycle =>
      some s!"`{e.name}` is dependent, but its chain of callees ends at no local fact: {e.cause}"
    | _, _ => none

/-- The cause of an entry as the table shows it: a walk failure with the module that recorded it. -/
def KeysGapEntry.shownCause (e : KeysGapEntry) : String :=
  match e.rootCause with
  | .fact (.walk ..) | .fact (.incomplete _) => s!"{e.cause}, in `{e.rootModule}`"
  | _ => e.cause

/-- The inventory as a table: the total, the three classes (summing to the total), the missing
proofs split by whether they have other evidence, and per cause (a missing proof's own, a
dependent's root's) the missing and dependent programs and how many of them have each other kind
of evidence, ordered by dependents, then missing, then name. With `fixture` (step P18.3, G5: the
step-test modules of the audit inventory), the programs recorded in fixture modules are counted
apart and marked on their causes' rows, so a change they cause is never read as a regression. -/
def keysInventoryTable (label : String) (es : Array KeysGapEntry) (rev : Option String := none)
    (imports : Array Name := #[]) (fixture : Name → Bool := fun _ => false) : String := Id.run do
  let es := es.map fun e => (e, e.shownCause)
  let count (p : KeysGapEntry × String → Bool) := (es.filter p).size
  let ni := count (·.1.gap == .inapplicable)
  let nm := count (·.1.gap == .missing)
  let nd := count (·.1.gap == .dependent)
  let nmo := count fun (e, _) => e.gap == .missing && e.hasOther
  -- A5: a pinned experiment states its revision; the import set is read off the environment.
  let at_ := match rev with
    | some r => s!"  computed at revision {r}, over the imports {imports.toList}\n"
    | none => ""
  let fx := es.filter (fixture ·.1.module)
  let fxLine := if fx.isEmpty then "" else
    let c (g : KeysGap) := (fx.filter (·.1.gap == g)).size
    s!"  of which fixtures (step-test modules): {fx.size}: inapplicable {c .inapplicable}, missing proof {c .missing}, dependent {c .dependent}\n"
  let mut out := s!"programs without keys, {label}: {es.size}\n" ++ at_ ++
    s!"  inapplicable {ni}, missing proof {nm}, dependent {nd} (sum {ni + nm + nd})\n" ++
    s!"  missing proof: with other evidence {nmo}, no other evidence {nm - nmo}\n" ++ fxLine
  let causes := (es.filter (·.1.gap != .inapplicable)).map (·.2)
  let causes := causes.toList.eraseDups.toArray
  let rows := causes.map fun c =>
    (c, count (fun (e, c') => e.gap == .missing && c' == c),
      count (fun (e, c') => e.gap == .dependent && c' == c))
  let rows := rows.qsort fun (c, m, d) (c', m', d') =>
    d > d' || (d == d' && (m > m' || (m == m' && c < c')))
  out := out ++ "  cause: missing + dependent, of which with mono/legal/good/typed\n"
  for (c, m, d) in rows do
    let ofCause := es.filter fun (e, c') => e.gap != .inapplicable && c' == c
    let ev := (List.range keysEvidenceKinds.size).map fun i =>
      toString (ofCause.filter (·.1.evidence[i]?.getD false)).size
    let nf := (ofCause.filter (fixture ·.1.module)).size
    let mark := if nf == 0 then "" else s!" ({nf} in fixtures)"
    out := out ++ s!"    {c}: {m} + {d}, {"/".intercalate ev}{mark}\n"
  return out

/-- `#logic_keys_inventory "label" at "rev"`: the inventory of the programs without keys in scope, as a
table. The label names the experiment; the revision the table was computed at, and the module's
imports (read off the environment), are recorded apart from it (step E10.3, A5 of doc/TASK-E10.md).
For interactive use, never pinned (step P17.3, S7: no checked-in text states a whole-tree fact).
`#logic_keys_inventory "label" local`: the local facts this module recorded (step P17.3, S6), one
line each as its pin file has them (`keysPinTable`), without totals. -/
syntax (name := logicKeysInventory) "#logic_keys_inventory " str (" at " str)? (&" local")? : command

@[command_elab logicKeysInventory] def elabLogicKeysInventory : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD ""
  let rev := if stx[2].isNone then none else stx[2][1].isStrLit?
  let env ← getEnv
  if stx[3].getNumArgs > 0 then
    let fs := keysFacts env (keysRecords env (imported := false))
    let lines := (fs.filter (·.isLocal)).map (·.pinLine) |>.qsort (· < ·)
    let body := if lines.isEmpty then " none" else String.join (lines.toList.map ("\n  " ++ ·))
    logInfo m!"local facts of keys at {label}, module {env.mainModule}:{body}"
  else
    let es := keysInventory env
    let imports := (env.header.imports.map (·.module)).filter (· != `Init)
    logInfo (keysInventoryTable label es rev imports)

end Cleap.Meta
