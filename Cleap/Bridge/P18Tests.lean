import Cleap.Bridge.P15Tests
import Cleap.Bridge.P17Tests
import Cleap.Tests.AtomSurface
import Cleap.Tests.Shapes
import Cleap.Tests.Review
import Cleap.Tests.Evidence

/-!
# Cleap.Bridge.P18Tests: typed reasons for missing keys, every attempt kept (step P18)

doc/TASK-P18.md T1–T3, T5, G1–G5, with Fable's ruling (`/mnt/project-files/p18/fable-ruling.md`).
Test module.

* **T1 (G1).** Every constructor of `KeysReason`, and every value of `KeysType`, `KeysConstruct`,
  `KeysLimit` and `KeysFault`, is reached: by a program of the corpus (read off the typed records
  of the imported modules), by a fixture (`Cleap.Tests.P17Fault`: the two faults), or at its
  construction site directly (`incomplete`, the recursion limit). No check reads a message: the
  classes are recomputed from the constructors (`KeysReason.gap`), dependents from their callees.
* **T2 (G2).** `P16Tests.e5aInj`: its first form meets an injected fault, its second succeeds; keys
  are generated and the record keeps both attempts, the fault included.
* **T3 (G3).** `rec1Last` uses a proper extension; `e5aGen` and the mutual group `isEven`/`isOdd`
  don't (`unused`). Every future-form group has a hypothesis over future frames (its units' own
  knots), so there is no "nothing owed" value (Fable's addendum F1). *Vacuous* is a fact of a call
  site: `vacuous_call` discharges `rec1`'s future-frame obligation with a continuation that fails at
  a free region (`bad_fails_free`), at a frame occupying the region (`KeyS.of_occupied_ext`).
* **G4.** The public obligation of a future-form group is at the fixed frame; only the captured form
  asks a public caller for a hypothesis over future frames.
* **G5.** The step-test modules (`Audit.Inventory.stepTestModules`; here a list of one) mark their entries as fixtures;
  the older corpus's walk failures are not marked.
* **T5.** `twinOne`, `twinTwo` and the raw term: unchanged (`Cleap.Bridge.P15Tests`, built
  unchanged, and their keys present).
* **Display.** `noKeysExt` holds a message exactly for the lifts whose record failed.
-/

namespace Cleap.Bridge.P18Tests

open Lean Elab Command Meta Cleap.Meta
open KicsLean
open Cleap.Std (N)

/-- The kind of a reason, constructor and sub-value, as T1 counts it. -/
def kindOf : KeysReason → String
  | .noSupply => "noSupply"
  | .callee _ => "callee"
  | .noKeyLemmas (.head _) _ => "noKeyLemmas.head"
  | .noKeyLemmas .typeParam _ => "noKeyLemmas.typeParam"
  | .noKeyLemmas .pairWithPairField _ => "noKeyLemmas.pairWithPairField"
  | .noKeyLemmas .pairOfUnkeyed _ => "noKeyLemmas.pairOfUnkeyed"
  | .walk (.localApp _) _ => "walk.localApp"
  | .walk (.const _) _ => "walk.const"
  | .walk .other _ => "walk.other"
  | .fixedFrame .. => "fixedFrame"
  | .callerOfCaptured .. => "callerOfCaptured"
  | .incomplete _ => "incomplete"
  | .limit .heartbeats _ => "limit.heartbeats"
  | .limit .recDepth _ => "limit.recDepth"
  | .fault .injected _ => "fault.injected"
  | .fault .unexpected _ => "fault.unexpected"

/-! ## T1: every constructor reached -/

/-- The kinds the corpus reaches here, from the typed records (final reasons and earlier ones). -/
def corpusKinds (env : Environment) : List String :=
  ((keysRecordEntries env).toList.flatMap fun (_, _, r) =>
    (r.attempts.toList.filterMap (·.outcome)).map kindOf).eraseDups

/-- The kinds reached at their construction site in this module (below), or by the fixture
`Cleap.Tests.P17Fault` (the faults, kept out of production because the coverage check fails on a
fault). -/
def siteKinds : List String :=
  ["incomplete", "limit.recDepth", "fault.injected", "fault.unexpected", "walk.other"]

run_cmd do
  let ks := corpusKinds (← getEnv)
  let all := ["noSupply", "callee", "noKeyLemmas.head", "noKeyLemmas.typeParam",
    "noKeyLemmas.pairWithPairField", "noKeyLemmas.pairOfUnkeyed", "walk.localApp", "walk.const",
    "walk.other", "fixedFrame", "callerOfCaptured", "incomplete", "limit.heartbeats",
    "limit.recDepth", "fault.injected", "fault.unexpected"]
  for k in all do
    unless ks.contains k || siteKinds.contains k do throwError "T1: no program reaches {k}"
  -- The corpus here meets no fault (P17Tests' injected one is an earlier attempt of e5aInj).
  for (_, n, r) in keysRecordEntries (← getEnv) do
    if let some w := r.final then
      if w.isFault then throwError "T1: {n} has no keys by a fault: {w.message}"

-- `incomplete`, at its site: a key theorem whose tactic leaves its goal.
run_cmd do
  let r ← Atomic.attempt `p18.incomplete (liftTermElabM <|
    addKeysTheorem `Cleap.Bridge.P18Tests.inc (mkConst ``True) (← `(Parser.Tactic.tacticSeq| skip)))
  match r with
  | .ok () => throwError "T1: an unfinished key theorem was added"
  | .error e =>
    unless classifyAttempt e "" true false matches .incomplete _ do throwError "T1: incomplete {e}"

-- The recursion limit, at the catch site: Lean's own exception, by its tag.
run_cmd do
  let r ← Atomic.attempt `p18.recDepth (throwMaxRecDepthAt .missing : CommandElabM Unit)
  match r with
  | .ok () => throwError "T1: no exception"
  | .error e =>
    unless classifyAttempt e "" false false matches .limit .recDepth _ do throwError "T1: recDepth"

-- `walk.other`, at its site: a stuck subject whose head is neither a local nor a constant.
run_cmd liftTermElabM do
  let t := mkApp (.lam `x (mkConst ``Nat) (.bvar 0) .default) (mkNatLit 0)
  unless (← MonoTac.WalkStuck.of t) matches .ok .other do throwError "T1: walk.other"
  unless (← MonoTac.WalkStuck.of (mkConst ``Nat.zero)) matches .ok (.const ``Nat.zero) do
    throwError "T1: const"

-- An undecodable tag is a fault, never a fall-back to text (D2.1).
#guard classifyAttempt (.tagged (keysReasonTag ++ `nope) m!"x") "x" false false matches .fault .unexpected _

-- Classes from constructors (no message read), dependents recomputed (pure).
#guard KeysReason.noSupply.gap == .inapplicable && (KeysReason.callee `c).gap == .dependent &&
  (KeysReason.walk .other "").gap == .missing && (KeysReason.fault .unexpected "").gap == .missing
#guard (keysClassify #[{ name := `f, module := `B, reason := .callee `c },
    { name := `c, module := `A, reason := .limit .heartbeats "" }]).any fun e =>
  e.name == `f && e.gap == .dependent && e.root == `c && e.cause == "a resource limit (heartbeats)"

/-! ## T2: an injected fault in the first form, keys from the second -/

run_cmd do
  let env ← getEnv
  let n := ``Cleap.Bridge.P16Tests.e5aInj.L
  unless (keysExt.getState env).contains n do throwError "T2: e5aInj has no keys"
  let some r := keysRecordOf env n | throwError "T2: no record"
  match r.attempts.toList with
  | [{ form := .future, outcome := some (.fault .injected _) }, { form := .fallback, outcome := none }] =>
    pure ()
  | _ => throwError "T2: e5aInj's attempts {repr r.attempts}"
  unless r.succeeded == some .fallback && r.final.isNone do throwError "T2: e5aInj {repr r}"

/-! ## T3 and G4: forms and uses -/

run_cmd do
  let env ← getEnv
  let gen (n : Name) := (keysRecordOf env n).bind (·.generalisation)
  unless gen ``Cleap.Bridge.P16Tests.rec1Last.L == some .extended do throwError "T3: rec1Last"
  unless gen ``Cleap.Bridge.P16Tests.e5aGen.L == some .unused do throwError "T3: e5aGen"
  unless gen ``Cleap.Tests.Evidence.isEven.L == some .unused do throwError "T3: isEven"
  -- Addendum F1: every future-form group has a hypothesis over future frames (its knots).
  for (_, n, r) in keysRecordEntries env do
    if r.succeeded == some .future && r.futureHyps == 0 then
      throwError "T3: {n} is a future-form group with no hypothesis over future frames"
  -- G4: the public statement of a future-form group asks for nothing over future frames; the
  -- captured form's does.
  let some r := keysRecordOf env ``Cleap.Bridge.P16Tests.e5aGen.L | throwError "G4"
  unless r.obligation.all (· == .fixed) do throwError "G4: e5aGen {repr r.obligation}"
  let some r := keysRecordOf env ``Cleap.Bridge.P17Tests.rf.L | throwError "G4"
  unless r.obligation.contains .future do throwError "G4: rf {repr r.obligation}"
  -- Each lift's obligation is its own statement's, not its group's first unit's (Codex on PR 264):
  -- every member and auxiliary unit of every group in the corpus.
  for (_, n, r) in keysRecordEntries env do
    if r.succeeded.isSome then
      if let some ci := env.find? (n ++ `keys) then
        unless r.obligation == keysObligation ci.type do
          throwError "G4: {n} records {repr r.obligation}, its statement asks {repr (keysObligation ci.type)}"
  -- Forms and outcomes in the record (not a second store): a plain function's one attempt.
  let some r := keysRecordOf env ``Cleap.Bridge.P17Tests.useRf.L | throwError "G3"
  unless r.attempts.size == 1 && r.succeeded == some .fixed && r.generalisation.isNone do
    throwError "G3: useRf {repr r}"

/-- A frame that occupies every key. -/
def Kfull : ID → Option LinAtom := fun _ => some Cleap.Bridge.P16Tests.pA

/-- P16's `bad` at the number type of the generated program: it posts `gB`, outside `under [5]`. -/
def badS : Cleap.Std.N.L :=
  NonDet.guard Cleap.Bridge.P16Tests.gB (.atom Cleap.Bridge.P16Tests.pA) NonDet.cut

/-- The continuation fails at a free region. -/
theorem bad_fails_free (σ : Valuation) :
    ¬ KeyS σ Cleap.Bridge.P16Tests.K₀ (Region.under [5]) badS := by
  intro hb
  have hmem : (Cleap.Bridge.P16Tests.gB, Cleap.Bridge.P16Tests.pA) ∈ KeyShape.posts σ badS := by
    rw [show KeyShape.posts σ badS = _ from
      KeyShape.posts_atom σ Cleap.Bridge.P16Tests.gB Cleap.Bridge.P16Tests.pA (NonDet.cut : Cleap.Std.N.L)]
    exact List.mem_cons_self
  rcases (hb.run (fun _ _ => rfl)).1 _ hmem with hk | hu
  · simp [Cleap.Bridge.P16Tests.K₀] at hk
  · exact Cleap.Bridge.P16Tests.gB_not_under hu

/-- **Vacuous at a call site** (T3, Fable's ruling D5): a caller at a frame occupying the
continuation's region discharges `rec1`'s whole future-frame obligation for that continuation,
`badS` included, by `KeyS.of_occupied_ext`. -/
theorem vacuous_call (σ : Valuation) (lvl : Nat) (x : Cleap.Std.N.L)
    (hx : KeyS σ Kfull Region.bot x) (s : Supply) :
    KeyS σ Kfull (Region.under s)
      (Cleap.Tests.Q16.rec1.G (fun _ _ => badS) lvl s x) :=
  Cleap.Tests.Q16.rec1.G_keys_all (fun _ _ => badS) lvl σ Kfull Region.bot
    (fun K' hK s' _ _ => KeyS.of_occupied_ext (g := .prog ([0] ++ s')) ⟨[0], rfl⟩
      (by simp [Kfull]) _ K' hK)
    x Kfull (FrameExt.refl _) hx s

/-! ## G5: fixtures marked by module -/

run_cmd do
  let env ← getEnv
  let es := keysInventory env
  -- This test's own policy: the project's list is checked in `Audit/InventoryTests.lean` (step I14.4).
  let fixture (m : Name) := m == `Cleap.Bridge.P17Tests
  let modOf (n : Name) := (es.find? (·.name == n)).map (·.module)
  -- P17's three gaps are in a step-test module; those of the older corpus are not (`freeNP`: a pair with a pair field).
  for n in [``Cleap.Bridge.P17Tests.lim.L, ``Cleap.Bridge.P17Tests.wrap.L,
      ``Cleap.Bridge.P17Tests.useBoth.L] do
    unless (modOf n).any fixture do throwError "G5: {n} is not marked a fixture"
  for n in [``Cleap.Tests.AtomSurface.twice.L, ``Cleap.Tests.AtomSurface.freeNP.L,
      ``Cleap.Tests.Sharing.y9.L] do
    unless (modOf n).any (!fixture ·) do throwError "G5: {n} is marked a fixture"
  let t := keysInventoryTable "P18" es (fixture := fixture)
  unless (t.splitOn "of which fixtures (step-test modules)").length == 2 do
    throwError "G5: the table does not count fixtures apart"

/-! ## T5 and the display text -/

run_cmd do
  let env ← getEnv
  for n in [``Cleap.Bridge.P15Tests.twinOne.L, ``Cleap.Bridge.P15Tests.twinTwo.L] do
    unless (keysExt.getState env).contains n do throwError "T5: {n} lost its keys"
  -- D4.4: a display message exactly for the lifts whose record failed.
  for (_, n, r) in keysRecordEntries env do
    let shown := (noKeysExt.getState env).contains n
    if shown != r.final.isSome then throwError "display: {n} ({repr r.succeeded}, shown {shown})"

end Cleap.Bridge.P18Tests
