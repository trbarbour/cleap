import Cleap.Bridge.P15Tests

/-!
# Cleap.Bridge.P16Tests: continuation hypotheses over future frames (step P16)

doc/TASK-P16.md T1–T4 (T5, the inventory, in `Cleap.Bridge.P15Inventory`). Test module.

* **T1.** `rec1` (`Cleap.Tests.Q16`) with the recursive call discovered first (the default) and,
  as `rec1Last`, last (`cleap.test.keysRecursiveLast`, test-only, step E9's text check). Both get
  generated keys with the general statement (`FrameExt` in `G.keys`); recursive-last is the order
  that needs it: the recursive call is shared after two other origins, under a frame extended
  twice.
* **T2.** A continuation used after two successive extensions of the frame, written with the
  generated induction `rec1.G_keys_all` and no tactic.
* **T3.** Q3's continuation (`kQ`): the fixed-frame hypothesis holds at the empty frame, the general
  one fails at one extension, so the general premise is not inferred from the fixed one. The
  generator's case is `p16f`, a function parameter (its hypothesis stays at its frame, Q2) used
  after a sharing step: no keys, in the missing-proof class, with the fixed-frame reason.
* **T4.** `twinOne`, `twinTwo`, the raw term with one key and two payloads: unchanged
  (`Cleap.Bridge.P15Tests`, built unchanged above).
* **Retry.** A failure injected into a group's general attempt is rolled back and the statement
  before P16 is used (`rec1Inj`).
-/

namespace Cleap.Bridge.P16Tests

open KicsLean Cleap.Tests Cleap.Tests.Sharing
open Cleap.Std (N)

/-! ## T1: both orders -/

set_option cleap.test.keysRecursiveLast true in
/-- `rec1` with its recursive call shared last. -/
@[logic] def rec1Last : N → N
  | .zero => (fun y => add y y) coin
  | .succ k => let z := (fun y => add y y) coin; add (rec1Last k) z

/-- info: Cleap.Tests.Q16.rec1: keys: Cleap.Tests.Q16.rec1.L.keys -/
#guard_msgs in #logic_keys Cleap.Tests.Q16.rec1

/-- info: rec1Last: keys: rec1Last.L.keys -/
#guard_msgs in #logic_keys rec1Last

/-- Whether `n`'s statement mentions `FrameExt` (the general continuation hypothesis). -/
def usesFrameExt (env : Lean.Environment) (n : Lean.Name) : Bool :=
  match env.find? n with
  | some ci => (ci.type.find? (·.isConstOf ``KicsLean.FrameExt)).isSome
  | none => false

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in [``Cleap.Tests.Q16.rec1.G.keys, ``rec1Last.G.keys] do
    unless usesFrameExt env n do throwError "P16 T1: {n} is not stated with the general hypothesis"

/-! ## T2: a continuation after two extensions -/

open Cleap.Tests.Q16 in
/-- **T2**: `coin` shared (frame `K₁`), then `add coin coin` (frame `K₂`), then the recursive unit
used under `K₂`; its continuation `k` is used there through the generated induction, whose
hypothesis is quantified over every extension of `K₀`. -/
theorem two_ext (σ : Valuation) (K₀ : ID → Option LinAtom)
    (k : Supply → Cleap.Std.N.L → Cleap.Std.N.L) (lvl : Nat)
    (hk : ∀ K', FrameExt K₀ K' → ∀ s a, KeyS σ K' Region.bot a →
      KeyS σ K' (Region.under s) (k s a))
    (x : Cleap.Std.N.L) (hx : KeyS σ K₀ Region.bot x) (s : Supply) :
    KeyS σ K₀ (Region.under s) (add.L lvl (rec1.G k lvl (2 :: s) x)
      (add.L lvl (coin.L lvl (1 :: s)) (coin.L lvl (1 :: s)))) :=
  KeyS.share (coin.L lvl (1 :: s)) (U := Region.under (2 :: s))
    (fun K₁ e₁ hc =>
      KeyS.share (add.L lvl (coin.L lvl (1 :: s)) (coin.L lvl (1 :: s)))
        (Ua := Region.bot) (U := Region.under (2 :: s))
        (fun K₂ e₂ hz =>
          KeyS.share (rec1.G k lvl (2 :: s) x) (Ua := Region.under (2 :: s)) (U := Region.bot)
            (fun K₃ e₃ hg => add.L.keys lvl _ _ σ K₃ Region.bot hg (KeyS.frame_mono e₃ hz))
            (rec1.G_keys_all k lvl σ K₀ Region.bot hk x K₂
              (FrameExt.of_ext (FrameExt.of_ext (FrameExt.refl K₀) e₁) e₂)
              (KeyS.frame_mono e₂ (KeyS.frame_mono e₁ hx)) (2 :: s))
            (Disj.bot_right _) (Region.Sub.union_left (Region.Sub.refl _) (Region.Sub.bot _)))
        (add.L.keys lvl _ _ σ K₁ Region.bot hc hc) (Disj.bot_left _)
        (Region.Sub.union_left (Region.Sub.bot _) (Region.Sub.refl _)))
    (coin.L.keys lvl (1 :: s) σ K₀) (Disj.sites' rfl s)
    (Region.Sub.union_left (Region.under_site 1 s) (Region.under_site 2 s))

/-! ## T3: the general hypothesis is not inferred from the fixed one -/

/-- Two keys outside every region `under [5]`. -/
def gA : ID := .prog [7]
def gB : ID := .prog [8]
def pA : LinAtom := ⟨[], 0, .le⟩

/-- A term posting `gB`, a key in no frame below and outside `under [5]`. -/
def bad : KicsLean.N.L := .guard gB (.atom pA) KicsLean.N.L.cut

/-- **Q3's continuation**: the argument back, except that an argument that is an atom guard gives
`bad`. -/
def kQ (_ : Supply) : KicsLean.N.L → KicsLean.N.L
  | .guard _ (.atom _) _ => bad
  | a => a

/-- The empty frame. -/
def K₀ : ID → Option LinAtom := fun _ => none

/-- **The fixed-frame hypothesis holds** at the empty frame: an argument in it posts nothing, so
it is no atom guard, and `kQ` gives it back. -/
theorem kQ_fixed (σ : Valuation) : ∀ s a, KeyS σ K₀ Region.bot a →
    KeyS σ K₀ (Region.under s) (kQ s a) := by
  intro s a ha
  cases a with
  | guard g c x =>
    cases c with
    | atom p =>
      have h := ((ha.run fun _ h => h.elim).1 (g, p)
        (by rw [show KeyShape.posts σ (KicsLean.N.L.guard g (.atom p) x) = _ from
          KeyShape.posts_atom σ g p x]; exact List.mem_cons_self))
      exact absurd h (by simp [K₀, Region.bot])
    | bind bs => exact KeyS.sub (Region.Sub.bot _) ha
  | zero => exact KeyS.sub (Region.Sub.bot _) ha
  | succ n => exact KeyS.sub (Region.Sub.bot _) ha
  | choice i ars alts => exact KeyS.sub (Region.Sub.bot _) ha
  | fail => exact KeyS.sub (Region.Sub.bot _) ha
  | hole i => exact KeyS.sub (Region.Sub.bot _) ha
  | cut => exact KeyS.sub (Region.Sub.bot _) ha

theorem gB_not_under : ¬ Region.under [5] gB := by
  rintro ⟨p, hp⟩
  have := congrArg (fun i => match i with | ID.prog q => q.getLast? | _ => none) hp
  simp [gB] at this

theorem gA_not_under : ¬ Region.under [5] gA := by
  rintro ⟨p, hp⟩
  have := congrArg (fun i => match i with | ID.prog q => q.getLast? | _ => none) hp
  simp [gA] at this

/-- **The general hypothesis fails**: at the extension of the empty frame by `gA`, the argument
`guard gA pA cut` is in the frame, and `kQ` gives `bad`, whose post `gB` is in neither the frame
nor the region `under [5]`. -/
theorem kQ_not_general (σ : Valuation) : ¬ ∀ K', FrameExt K₀ K' → ∀ s a,
    KeyS σ K' Region.bot a → KeyS σ K' (Region.under s) (kQ s a) := by
  intro h
  let K' := frameSet K₀ gA pA
  have hext : FrameExt K₀ K' := ⟨fun _ _ h => by simp [K₀] at h⟩
  have ha : KeyS σ K' Region.bot (KicsLean.N.L.guard gA (.atom pA) .cut) := by
    refine ⟨fun _ => ⟨fun e he => .inl ?_, fun _ _ _ _ _ h => h.elim⟩⟩
    rw [show KeyShape.posts σ (KicsLean.N.L.guard gA (.atom pA) (.cut : KicsLean.N.L)) = _ from
      KeyShape.posts_atom σ gA pA KicsLean.N.L.cut] at he
    have hcut : KeyShape.posts σ (KicsLean.N.L.cut) = [] := KeyShape.posts_cut σ
    rcases List.mem_cons.mp he with rfl | he
    · simp [K', frameSet]
    · split at he
      · rw [hcut] at he; nomatch he
      · nomatch he
  have hb := h K' hext [5] _ ha
  have hfree : ∀ g, Region.under [5] g → K' g = none := by
    intro g hg
    have hne : g ≠ gA := fun he => gA_not_under (he ▸ hg)
    simp [K', frameSet, hne, K₀]
  have hmem : (gB, pA) ∈ KeyShape.posts σ (kQ [5] (KicsLean.N.L.guard gA (.atom pA) .cut)) := by
    show (gB, pA) ∈ KeyShape.posts σ bad
    rw [show KeyShape.posts σ bad = _ from KeyShape.posts_atom σ gB pA KicsLean.N.L.cut]
    exact List.mem_cons_self
  rcases (hb.run hfree).1 _ hmem with hk | hu
  · have hne : gB ≠ gA := by decide
    simp [K', frameSet, hne, K₀] at hk
  · exact gB_not_under hu

/-- **The generator's case**: a function parameter `f` (its hypothesis at the frame where it was
introduced, Q2) used after a sharing step: `y` is shared first (read twice), then `add y y`, and
`f` is needed under the extended frame. -/
@[logic] def p16f (f : N → N) (x : N) : N :=
  let y : N := atom!(1 ≤ x) &> x
  f (add y y)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some why := (Cleap.Meta.noKeysExt.getState env).find? ``p16f.L
    | throwError "P16 T3: p16f has keys"
  unless (why.splitOn "continuation hypothesis is stated at the fixed frame").length > 1 do
    throwError "P16 T3: unexpected reason {why}"
  let (gap, cause, _) ← liftTermElabM <| Cleap.Meta.keysGapLocal env ``p16f.L why
  unless gap == .missing && cause == "a continuation hypothesis at a fixed frame" do
    throwError "P16 T3: unexpected class {cause}"

/-! ## The retry: a failure injected into the general attempt -/

set_option cleap.test.injectFailureAt "Cleap.Bridge.P16Tests.e5aInj.keysGeneral" in
/-- A group with keys on `main` (as `Cleap.Bridge.E5Registration.e5a`), its general attempt failing
by injection: the attempt is rolled back and the fallback (the statement before P16) proves it. -/
@[logic] def e5aInj (x : N) : N := match x with | .zero => .zero | .succ m => m

/-- The same group without injection: the general statement. -/
@[logic] def e5aGen (x : N) : N := match x with | .zero => .zero | .succ m => m

/-- info: e5aInj: keys: e5aInj.L.keys -/
#guard_msgs in #logic_keys e5aInj

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  unless env.contains ``e5aInj.G.keys && !usesFrameExt env ``e5aInj.G.keys do
    throwError "P16 retry: e5aInj.G.keys is not the fallback's statement"
  unless usesFrameExt env ``e5aGen.G.keys do
    throwError "P16 retry: e5aGen.G.keys is not the general statement"

end Cleap.Bridge.P16Tests
