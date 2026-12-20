import Cleap.Bridge.P12Tests
import Cleap.Tests.Q16

/-!
# Cleap.Bridge.P15Tests: the twin-producer test, and the tier 2 combinators' keys (step P15)

doc/TASK-P15.md P15.2 (T2, T3) and P15.3 (H1, with `Cleap.Bridge.P15Inventory` for T4). Test
module.

* **T2 (X4).** The walk finds a shared producer by recognising one closed subterm after inlining
  (`Cleap.Meta.origins`): a search heuristic. The proof it finds is checked by the kernel against
  the actual term. `twinOne` binds a guarded value once and passes it twice to `post1`: one term
  (`twinOne_term`), one payload, shared by `KeyS.share` (`twinOne_share`). `twinTwo` writes the
  same-looking producer twice: two terms, allocated under sites 1 and 3 (`twinTwo_term`), each
  shared separately into its own call, in disjoint regions (`twinTwo_disjoint`). The **mutant**
  is the proof a walk would build if it took the two producers for one: `twinOne`'s shared proof,
  claimed for `twinTwo`'s term. The kernel refuses it (`#guard_msgs` below).
* **T3.** The raw term with one key and two payloads is still not key-consistent, and the walk
  still refuses it (step P14's `t4_not_keyCons` and its `#guard_msgs` refusal, unchanged; P12's
  `t2_not_keyCons`).
* **H1.** The tier 2 combinators' generated keys (`KicsLean.rigid2_keys` and the others, in
  `KicsLean/KeyShape.lean`): a function argument made known (in the frame), a call's result made
  known (in its own region, disjoint from the other argument's), and one argument made known
  twice (a square: `KicsLean.rigid2_keys_self`, no disjointness needed).
* **P15.4 (X5, H2).** `Cleap.Tests.Q16.rec1` is the program whose walk needs a hypothesis at an
  extended frame: its successor body passes a shared value (`add coin coin`) and the recursive
  call into `add`; the walk shares the shared value first (an origin), and the consumer then needs
  the recursive call's key consistency under the extended frame `K'`, where the generated group
  proof has it only at the frame it introduced (the induction is on the scrutinee with `K`
  fixed, and the continuation's hypothesis is stated at `K`). `rec1_G_keys_ext` is the local
  lemma: with the continuation's hypothesis quantified over every compatible extension of the
  frame, the unit is key-consistent at every extension; it is enough for the program
  (`rec1_L_keys`, by induction on the fuel: the continuation is the previous fuel's lift, key-
  consistent at every frame). Step P16: the generator now emits it (`rec1.G_keys_all`, its group
  statement with the quantified hypothesis), and `rec1_G_keys_ext` is derived from it.
-/

namespace Cleap.Bridge.P15Tests

open KicsLean Cleap.Tests
open Cleap.Std (N)
open Cleap.Bridge.P12Tests

/-! ## T2: one value read twice, against two identical-looking producers -/

/-- A guarded value bound once and passed twice to the same callee. -/
@[logic] def twinOne : N × N :=
  let x : N := free
  let g : N := atom!(1 ≤ x) &> x
  (post1 g, post1 g)

/-- Two separately written, identical-looking producers, each passed to the same callee. -/
@[logic] def twinTwo : N × N :=
  let x : N := free
  (post1 (atom!(1 ≤ x) &> x), post1 (atom!(1 ≤ x) &> x))

/-- info: twinOne: keys: twinOne.L.keys; key consistency: twinOne.keyCons -/
#guard_msgs in #logic_keys twinOne

/-- info: twinTwo: keys: twinTwo.L.keys; key consistency: twinTwo.keyCons -/
#guard_msgs in #logic_keys twinTwo

/-- The producer `atom!(1 ≤ x) &> x` as the lift writes it, its atom allocated under site `k` of
`s`, `x` the root's free variable. -/
def producer (k n : Nat) (s : Supply) : Cleap.Std.N.L :=
  ensure.L n (Bool.L.ofRef (linAtom (Cleap.Supply.site k s) .le
    [(-1, (NonDet.hole (Cleap.Supply.idAt 0 s) : Cleap.Std.N.L).toRef)] 1)).toRef
    (NonDet.hole (Cleap.Supply.idAt 0 s))

/-- **One value, one term**: both reads of `twinOne`'s `g` are the producer at site 1. -/
theorem twinOne_term (n : Nat) (s : Supply) : twinOne.L n s =
    Prod.L.mk (post1.L n (2 :: s) (producer 1 n s)) (post1.L n (3 :: s) (producer 1 n s)) := rfl

/-- **Two producers, two terms**: `twinTwo`'s producers are allocated under sites 1 and 3. -/
theorem twinTwo_term (n : Nat) (s : Supply) : twinTwo.L n s =
    Prod.L.mk (post1.L n (2 :: s) (producer 1 n s)) (post1.L n (4 :: s) (producer 3 n s)) := rfl

/-- The claim for `twinOne`'s term: from the producer's consistency in its own region. -/
def ShareClaim : Prop := ∀ (n : Nat) (s : Supply) (σ : Valuation) (K : ID → Option LinAtom),
  KeyS σ K (Region.under (1 :: s)) (producer 1 n s) →
  KeyS σ K (Region.under s)
    (Prod.L.mk (post1.L n (2 :: s) (producer 1 n s)) (post1.L n (3 :: s) (producer 1 n s)))

/-- The same claim for `twinTwo`'s term: the second read is the second producer. -/
def MergedClaim : Prop := ∀ (n : Nat) (s : Supply) (σ : Valuation) (K : ID → Option LinAtom),
  KeyS σ K (Region.under (1 :: s)) (producer 1 n s) →
  KeyS σ K (Region.under s)
    (Prod.L.mk (post1.L n (2 :: s) (producer 1 n s)) (post1.L n (4 :: s) (producer 3 n s)))

/-- **`twinOne` shares one payload** (`KeyS.share`): the producer once, in its region; both calls
under the frame it extends, in their own disjoint regions. No tactic. -/
theorem twinOne_share : ShareClaim := fun n s σ _ ha =>
  KeyS.share (producer 1 n s)
    (fun K' _ h => Cleap.Std.ProdGen.mk_keys (post1.L.keys n (2 :: s) _ σ K' h)
      (post1.L.keys n (3 :: s) _ σ K' h) (Disj.sites' rfl s))
    ha (Disj.union_right (Disj.sites' rfl s) (Disj.sites' rfl s))
    (Region.Sub.union_left (Region.under_site 1 s)
      (Region.Sub.union_left (Region.under_site 2 s) (Region.under_site 3 s)))

/-- **`twinTwo` gets disjoint regions**: each producer shared into its own call, the two fields
in disjoint regions (sites 1, 2 against sites 3, 4). No tactic. -/
theorem twinTwo_disjoint (n : Nat) (s : Supply) (σ : Valuation) (K : ID → Option LinAtom)
    (h1 : KeyS σ K (Region.under (1 :: s)) (producer 1 n s))
    (h3 : KeyS σ K (Region.under (3 :: s)) (producer 3 n s)) :
    KeyS σ K (Region.under s) (twinTwo.L n s) := by
  rw [twinTwo_term]
  refine KeyS.weak (Cleap.Std.ProdGen.mk_keys
    (KeyS.share (producer 1 n s) (fun K' _ h => post1.L.keys n (2 :: s) _ σ K' h) h1
      (Disj.sites' rfl s) (Region.Sub.refl _))
    (KeyS.share (producer 3 n s) (fun K' _ h => post1.L.keys n (4 :: s) _ σ K' h) h3
      (Disj.sites' rfl s) (Region.Sub.refl _))
    (Disj.union_left (Disj.union_right (Disj.sites' rfl s) (Disj.sites' rfl s))
      (Disj.union_right (Disj.sites' rfl s) (Disj.sites' rfl s))))
    (Region.Sub.union_left
      (Region.Sub.union_left (Region.under_site 1 s) (Region.under_site 2 s))
      (Region.Sub.union_left (Region.under_site 3 s) (Region.under_site 4 s)))

/-- **The mutant** (X4): a walk that takes `twinTwo`'s two producers for one value builds
`twinOne`'s shared proof; claimed for `twinTwo`'s term, the kernel refuses it (the declaration is
sent to the kernel directly, past the elaborator). -/
def mutantRun : Lean.CoreM String := do
  let decl := Lean.Declaration.thmDecl
    { name := `Cleap.Bridge.P15Tests.mutant, levelParams := [], all := [`Cleap.Bridge.P15Tests.mutant],
      type := Lean.mkConst ``MergedClaim, value := Lean.mkConst ``twinOne_share }
  let env ← Lean.getEnv
  try
    Lean.addDecl decl
    return "the kernel accepted the mutant"
  catch e =>
    Lean.setEnv env
    let msg ← e.toMessageData.toString
    return s!"refused: {(msg.splitOn "\n").head!}"

/-- info: refused: (kernel) declaration type mismatch, 'Cleap.Bridge.P15Tests.mutant' has type -/
#guard_msgs in
set_option Elab.async false in
open Lean Elab Command in
run_cmd do logInfo (← liftCoreM mutantRun)

-- The refused mutant is not in the environment.
open Lean Elab Command in
run_cmd do
  if (← getEnv).contains `Cleap.Bridge.P15Tests.mutant then throwError "the mutant was added"

/-- The control: the same proof for the term it was built for is accepted. -/
example : ShareClaim := twinOne_share

/-! ## T3: one key, two payloads, still refused -/

/-- P14's raw term in the sharing shape: false key consistency (unchanged). -/
example : ¬ KeyCons (β := N × N) σ4 t4 := t4_not_keyCons

/-- P12's raw term (one key, two payloads, no call): unchanged. -/
example : ¬ ∀ σ, KeyCons (β := N × N) σ t2 := t2_not_keyCons

/-! ## P15.4: a hypothesis needed at an extended frame (X5, H2) -/

-- Step P16 (K1): `rec1` now has generated keys (the group's continuation hypotheses are stated
-- over future frames, doc/TASK-P16.md Q1); the P15.4 pin that it had none is replaced by this
-- check.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  unless env.contains ``Cleap.Tests.Q16.rec1.L.keys && env.contains ``Cleap.Tests.Q16.rec1.G_keys_all do
    throwError "P16 K1: rec1 has no generated keys"

/-- `K'` extends `K`: every entry of the frame is kept. -/
def Extends (K K' : ID → Option LinAtom) : Prop := ∀ g p, K g = some p → K' g = some p

theorem Extends.trans {K K' K'' : ID → Option LinAtom} (h : Extends K K') (h' : Extends K' K'') :
    Extends K K'' := fun g p hg => h' g p (h g p hg)

open Cleap.Tests.Q16 Cleap.Tests.Sharing in
/-- **H2, the local lemma** for `rec1`'s unit: with the continuation's key hypothesis quantified
over every frame that extends `K₀`, the unit is key-consistent at every such frame. Step P16 (K2):
derived from the generated group induction `rec1.G_keys_all`, which is this statement (`Extends`
is `KicsLean.FrameExt` unfolded). P15's hand proof (induction on the scrutinee with the frame
generalised; the successor case shared `add coin coin` first, then the recursive call under the
extended frame) is removed: the generator now does the same. -/
theorem rec1_G_keys_ext (σ : Valuation) (K₀ : ID → Option LinAtom)
    (k : Supply → Cleap.Std.N.L → Cleap.Std.N.L) (lvl : Nat)
    (hk : ∀ K', Extends K₀ K' → ∀ s a, KeyS σ K' Region.bot a →
      KeyS σ K' (Region.under s) (k s a)) :
    ∀ (x : Cleap.Std.N.L) (K : ID → Option LinAtom) (s : Supply), Extends K₀ K →
      KeyS σ K Region.bot x → KeyS σ K (Region.under s) (rec1.G k lvl s x) :=
  fun x K s hK hx =>
    rec1.G_keys_all k lvl σ K₀ Region.bot (fun K' h => hk K' h.run) x K ⟨hK⟩ hx s

open Cleap.Tests.Q16 in
/-- **H2 is enough for the program**: `rec1`'s lift is key-consistent at every fuel and frame,
the continuation being the previous fuel's lift (`cut` at fuel 0), key-consistent at every frame,
so at every extension. -/
theorem rec1_L_keys : ∀ (n : Nat) (s : Supply) (σ : Valuation) (K : ID → Option LinAtom)
    (x : Cleap.Std.N.L), KeyS σ K Region.bot x → KeyS σ K (Region.under s) (rec1.L n s x)
  | 0, s, σ, K, x, hx =>
    rec1_G_keys_ext σ K (fun _ _ => NonDet.cut) 0 (fun _ _ _ _ _ => KeyS.cut) x K s
      (fun _ _ h => h) hx
  | m + 1, s, σ, K, x, hx =>
    rec1_G_keys_ext σ K (fun s' a => rec1.L m s' a) (m + 1)
      (fun K' _ s' a ha => rec1_L_keys m s' σ K' a ha) x K s (fun _ _ h => h) hx

end Cleap.Bridge.P15Tests
