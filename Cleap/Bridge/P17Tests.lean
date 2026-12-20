import Cleap.Bridge.P16Tests
import Cleap.Bridge.P11Alias

/-!
# Cleap.Bridge.P17Tests: proof forms recorded, captured parameters, local key facts (step P17)

doc/TASK-P17.md T1–T6 and G1. Test module.

* **P17.1 (S1).** The form each key proof was stated in (`Cleap.Meta.keysFormExt`), and whether it
  used a frame extension (`usedExtension`), with a positive control (`rec1Last`, P16) and a negative
  one (`e5aGen`). `KeyS.of_occupied`: at a frame that occupies the region the obligation is vacuous.
* **T1 (S4).** The paired example: `P11Alias.m6`'s match unit keeps the older proof (the fallback):
  its knot captures the match continuation, whose hypothesis is at the fixed frame, so the
  stronger premise is unavailable (`kQ_not_general`: the fixed one doesn't give it), and the unit
  is not promoted to the captured form.
* **G1, S3.** `rf`, a group whose function parameter is used after a sharing step: generated keys
  in the captured form. Its caller `useRf` gives a lambda and has keys; `wrap` gives its own
  parameter (a fixed-frame function, S4) and has none, in the fixed-parameter class, the reason
  naming the caller check.
* **T2 (S5).** A frame extension at a region that is really free (`free_region_substantive`),
  beside both discovery orders (`rfr`, `rfrLast`) and a second extension (`y` shared, then
  `add y y`).
* **T3 (S2).** A resource limit (`lim`, `cleap.test.keysMaxHeartbeats`) here, and an injected
  generator fault in the fixture `Cleap.Tests.P17Fault` (a fault fails the coverage check outside
  fixtures): two causes, two messages, neither the fixed-parameter one.
* **T4 (S6).** A callee that gains keys changes its caller's class in the classification, with no
  change to the caller module's pin (pure: `keysClassify`, `keysPinTable`).
* **T5.** In `scripts/test-checks.sh` (§12): a scripted merge of two branches' pins.
* **T6.** `twinOne`, `twinTwo` and the raw term with one key and two payloads: unchanged
  (`Cleap.Bridge.P15Tests`, built unchanged).
* **Retry.** A failure injected into the captured attempt (`rfInj.keysCaptured`) leaves nothing,
  and the attempt run again under the same names succeeds.
-/

namespace Cleap.Bridge.P17Tests

open Lean Elab Command Cleap.Meta
open KicsLean Cleap.Tests Cleap.Tests.Sharing
open Cleap.Std (N)

/-- The record of a lift's key proof. -/
def formOf (env : Environment) (n : Name) : Option KeysRecord := (keysFormExt.getState env).find? n

/-- The class and cause of a program without keys. -/
def gapOf (n : Name) : CommandElabM (KeysGap × String) := do
  let env ← getEnv
  let some why := (noKeysExt.getState env).find? n | throwError "{n} has keys"
  let (g, c, _) ← liftTermElabM <| keysGapLocal env n why
  return (g, c)

/-! ## P17.1: the form, and whether an extension was used -/

run_cmd do
  let env ← getEnv
  -- Positive control: the recursive call shared last, under a frame extended twice.
  let some r := formOf env ``Cleap.Bridge.P16Tests.rec1Last.L | throwError "P17.1: no record"
  unless r.form == .future && r.extended do throwError "P17.1: rec1Last {repr r}"
  -- Negative control: a group whose quantifier is used only at `FrameExt.refl`.
  let some r := formOf env ``Cleap.Bridge.P16Tests.e5aGen.L | throwError "P17.1: no record"
  unless r.form == .future && !r.extended do throwError "P17.1: e5aGen {repr r}"
  -- The injected group of P16: the fallback, the future form's reason kept.
  let some r := formOf env ``Cleap.Bridge.P16Tests.e5aInj.L | throwError "P17.1: no record"
  unless r.form == .fallback && r.earlier.size == 1 && isGeneratorFault r.earlier[0]! do
    throwError "P17.1: e5aInj {repr r}"

/-- **Vacuous at an occupied region** (S1): a frame that claims a key of `under [5]` makes the
obligation true of every term, `bad` included. -/
example (σ : Valuation) : KeyS σ (frameSet Cleap.Bridge.P16Tests.K₀ (.prog [0, 5]) Cleap.Bridge.P16Tests.pA)
    (Region.under [5]) Cleap.Bridge.P16Tests.bad :=
  KeyS.of_occupied ⟨[0], rfl⟩ (by simp [frameSet]) _

/-! ## T1: the paired example (S4) -/

run_cmd do
  let env ← getEnv
  let u := `Cleap.Bridge.P11Alias.m6.M1
  let some r := formOf env (u ++ `L) | throwError "T1: no record"
  -- The older proof succeeds; the future form failed at the knot (the continuation captured at a
  -- fixed frame), and the captured form was not tried (no promotion).
  unless r.form == .fallback && r.earlier.size == 1 do throwError "T1: m6.M1 {repr r}"
  unless !Cleap.Bridge.P16Tests.usesFrameExt env (u ++ `G ++ `keys) do
    throwError "T1: m6.M1.G.keys is stated over future frames"
  if env.contains (u ++ `keysCaptured) then throwError "T1: unexpected"

/-- **The stronger premise is unavailable** from the fixed one (S4): a continuation with the
fixed-frame hypothesis need not have the hypothesis over future frames (step P16's `kQ`). -/
theorem stronger_unavailable (σ : Valuation) :
    ¬ ∀ k : Supply → KicsLean.N.L → KicsLean.N.L,
      (∀ s a, KeyS σ Cleap.Bridge.P16Tests.K₀ Region.bot a →
        KeyS σ Cleap.Bridge.P16Tests.K₀ (Region.under s) (k s a)) →
      ∀ K', FrameExt Cleap.Bridge.P16Tests.K₀ K' → ∀ s a, KeyS σ K' Region.bot a →
        KeyS σ K' (Region.under s) (k s a) :=
  fun h => Cleap.Bridge.P16Tests.kQ_not_general σ
    (h Cleap.Bridge.P16Tests.kQ (Cleap.Bridge.P16Tests.kQ_fixed σ))

/-! ## G1: a captured parameter used after a frame extension (S3) -/

/-- **G1**: `f` is used after `y` is shared (read twice), under the extended frame. The lifter
passes `f` through the group's knot (`k s p x`), so the knot's hypothesis takes `p`'s. -/
@[logic] def rf (f : N → N) : N → N
  | .zero => .zero
  | .succ k => let y : N := atom!(1 ≤ k) &> k; f (add y y)

/-- A caller that gives a lambda: it can give the hypothesis over future frames. -/
@[logic] def useRf (x : N) : N := rf (fun z => add z z) x

/-- A caller that gives its own function parameter, whose hypothesis is at the fixed frame (S4:
not promoted): no keys, the caller check's reason. -/
@[logic] def wrap (g : N → N) (x : N) : N := rf g x

/-- info: rf: keys: rf.L.keys -/
#guard_msgs in #logic_keys rf

/-- info: useRf: keys: useRf.L.keys -/
#guard_msgs in #logic_keys useRf

/-- **G1**, the generated theorem: `f`'s hypothesis over the frames extending `K`. -/
example : ∀ (n : Nat) (s : Supply) (f : Supply → Cleap.Std.N.L → Cleap.Std.N.L) (x : Cleap.Std.N.L)
    (σ : Valuation) (K : ID → Option LinAtom),
    (∀ K', FrameExt K K' → ∀ s' a, KeyS σ K' Region.bot a → KeyS σ K' (Region.under s') (f s' a)) →
    KeyS σ K Region.bot x → KeyS σ K (Region.under s) (rf.L n s f x) :=
  rf.L.keys

run_cmd do
  let env ← getEnv
  let some r := formOf env ``rf.L | throwError "G1: no record"
  unless r.form == .captured && r.extended && r.earlier.size == 2 &&
      r.earlier.all isFixedFrameLimit do
    throwError "G1: rf {repr r}"
  -- A plain function (P17.1): the fixed frame.
  let some r := formOf env ``useRf.L | throwError "P17.1: no record for useRf"
  unless r.form == .fixed do throwError "P17.1: useRf {repr r}"
  let (g, c) ← gapOf ``wrap.L
  unless g == .missing && c == "a continuation hypothesis at a fixed frame" do
    throwError "S3: wrap {c}"
  let some why := (noKeysExt.getState env).find? ``wrap.L | throwError "S3"
  unless why.startsWith s!"{fixedFrameMsg}: a caller of `{``rf.L}`" do throwError "S3: {why}"

/-! ## T2: both orders, a second extension, a free region (S5) -/

/-- `f` after a sharing step and a recursive call, its recursive call discovered first. -/
@[logic] def rfr (f : N → N) : N → N
  | .zero => .zero
  | .succ k => let y : N := atom!(1 ≤ k) &> k; add (f (add y y)) (rfr f k)

set_option cleap.test.keysRecursiveLast true in
/-- `rfr` with its recursive call discovered last. -/
@[logic] def rfrLast (f : N → N) : N → N
  | .zero => .zero
  | .succ k => let y : N := atom!(1 ≤ k) &> k; add (f (add y y)) (rfrLast f k)

run_cmd do
  let env ← getEnv
  for n in [``rfr.L, ``rfrLast.L] do
    let some r := formOf env n | throwError "T2: {n} has no keys"
    unless r.form == .captured && r.extended do throwError "T2: {n} {repr r}"

/-- **A really free region** (S5): at the extension of the empty frame by `gA`, a key outside the
region `under [5]`, the region is still free, and there the obligation is substantive: `kQ` fails
it (`kQ_not_general`), while the vacuous case needs a frame occupying the region (above). -/
theorem free_region_substantive :
    ∀ g, Region.under [5] g → frameSet Cleap.Bridge.P16Tests.K₀ Cleap.Bridge.P16Tests.gA
      Cleap.Bridge.P16Tests.pA g = none := by
  intro g hg
  have hne : g ≠ Cleap.Bridge.P16Tests.gA := fun he =>
    Cleap.Bridge.P16Tests.gA_not_under (he ▸ hg)
  simp [frameSet, hne, Cleap.Bridge.P16Tests.K₀]

/-! ## T3: a resource limit and a generator fault (S2) -/

set_option cleap.test.keysMaxHeartbeats 1 in
/-- The key proof under a heartbeat limit it can't meet. -/
@[logic] def lim (x : N) : N := add x (add x x)

run_cmd do
  let (g, c) ← gapOf ``lim.L
  unless g == .missing && c == "a resource limit" do throwError "T3: lim {c}"
  let wl := ((noKeysExt.getState (← getEnv)).find? ``lim.L).getD ""
  unless isResourceLimit wl && !isGeneratorFault wl && !isFixedFrameLimit wl do
    throwError "T3: lim's message {wl}"

/-! ## T4: a callee that gains keys (S6) -/

/-- The callee `c` (module `A`) has no keys; `f` (module `B`) calls it. -/
def factsBefore : Array KeysFact := #[
  { name := `c.L, module := `A, gap := .missing, cause := "the walk fails" },
  { name := `f.L, module := `B, gap := .dependent, cause := "", callee := some `c.L },
  { name := `h.L, module := `B, gap := .missing, cause := "no key lemmas: type `List.L`" }]

/-- After `c` gains keys (and so does `f`, which failed only because of it): `B` is unedited. -/
def factsAfter : Array KeysFact := #[
  { name := `h.L, module := `B, gap := .missing, cause := "no key lemmas: type `List.L`" }]

/-- After `c`'s cause changes, `f` still depending on it. -/
def factsOther : Array KeysFact := #[
  { name := `c.L, module := `A, gap := .missing, cause := "a resource limit" },
  { name := `f.L, module := `B, gap := .dependent, cause := "", callee := some `c.L },
  { name := `h.L, module := `B, gap := .missing, cause := "no key lemmas: type `List.L`" }]

/-- The pin of module `B`. -/
def pinB (fs : Array KeysFact) : Option String := (keysPinTable fs).lookup "keys/B.pin"

-- The caller's class is recomputed from the callee's fact: dependent with the callee's cause,
-- then gone (it has keys), then dependent with the new cause.
#guard (keysClassify factsBefore).any fun e => e.name == `f.L && e.gap == .dependent &&
  e.cause == "the walk fails" && e.root == `c.L && e.rootModule == `A
#guard !(keysClassify factsAfter).any (·.name == `f.L)
#guard (keysClassify factsOther).any fun e => e.name == `f.L && e.cause == "a resource limit"
-- … with the caller module's pin the same text each time: dependents are never pinned.
#guard pinB factsBefore == pinB factsAfter && pinB factsBefore == pinB factsOther
#guard pinB factsBefore == some "h.L: missing proof: no key lemmas: type `List.L`\n"
-- A module with only dependents has no pin file; a chain ending at no fact is a violation.
/-- A dependent whose callee has no fact. -/
def factsOrphan : Array KeysFact :=
  #[{ name := `f.L, module := `B, gap := .dependent, cause := "", callee := some `c.L }]
#guard (keysPinTable factsOrphan).isEmpty
#guard (keysChainGaps (keysClassify factsOrphan)).size == 1
#guard (keysChainGaps (keysClassify factsBefore)).isEmpty

/-! ## The retry: a failure injected into the captured attempt -/

set_option cleap.test.injectFailureAt "Cleap.Bridge.P17Tests.rfInj.keysCaptured" in
/-- `rf` with a failure injected into its captured attempt: rolled back, no keys. -/
@[logic] def rfInj (f : N → N) : N → N
  | .zero => .zero
  | .succ k => let y : N := atom!(1 ≤ k) &> k; f (add y y)

run_cmd do
  let env ← getEnv
  let u := `Cleap.Bridge.P17Tests.rfInj
  if env.contains (u ++ `G_keys_all) || env.contains (u ++ `L ++ `keys) ||
      (keysExt.getState env).contains (u ++ `L) then
    throwError "retry: the injected captured attempt left a declaration"
  -- Run again under the same names, without injection: it succeeds (and is discarded, so the
  -- module's records stay those of the injected run).
  withoutModifyingEnv do
    emitKeys #[u] none #[u ++ `L]
    let env ← getEnv
    unless env.contains (u ++ `L ++ `keys) && (formOf env (u ++ `L)).any (·.form == .captured) do
      throwError "retry: the captured attempt failed under the same names"

end Cleap.Bridge.P17Tests
