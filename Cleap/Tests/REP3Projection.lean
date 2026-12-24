import Cleap.Tests.GeneratedTrace
import Cleap.Tests.REP3Boundary

/-!
# Cleap.Tests.REP3Projection: generated projections against the traces of a source (step REP3, part 2)

doc/TASK-REP3.md, part 2 and the controls; `Cleap/Bridge/REP3Demand.lean`. Each proof follows the scrutinee: how its
constructor is exposed, and what the requested field asks. The field that is dropped isn't mentioned in any of them.
Every theorem about a client is for every level. Where something is computed at given levels, it says so.
-/

namespace Cleap.Tests.REP3Projection

open Cleap.Trace Cleap.Trace.Demand Cleap.Tests.TraceCount Cleap.Tests.REP3Boundary
open Cleap.Tests.GeneratedTrace (bitAt bitAt_inStep out)
open KicsLean (Answer DecisionMap Flags ID NonDet Normalize Supply searchAt)

/-! ## The generated `match` functions are consumers, at level zero and at a successor -/

theorem reads_outside : ∀ n, Reads (fun _ y => y) (matchOutside.M1.L n fun b => b)
  | 0 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | _ + 1 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem reads_inside : ∀ n, Reads (fun _ y => y) (matchInside.M1.L n fun b => b)
  | 0 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | _ + 1 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem reads_gSnd : ∀ n, Reads (fun _ y => y) (gSnd.M1.L n fun b => b)
  | 0 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | _ + 1 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem reads_gFst : ∀ n, Reads (fun x _ => x) (gFst.M1.L n fun b => b)
  | 0 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | _ + 1 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem reads_seenDiagonal : ∀ n, Reads (fun _ _ => .false) (seenDiagonal.M1.L n fun _ => .false)
  | 0 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | _ + 1 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-! ## The selected field against the source -/

/-- A pair in the reference's type, for the statements below. -/
abbrev ref (e : Tm [] Bits) (n : Nat) : KicsLean.Pair.L (Cleap.Trace.L Bit) (Cleap.Trace.L Bit) := target e n

/-- The reference's choice between the two bits. -/
abbrev coinRef (i : ID) : KicsLean.Bool.L :=
  kics.choice2 (a := .bit) i (fun _ => kics.lit false) (fun _ => kics.lit true)

/-- `true <|> false` at `i`, as generated and in the reference. -/
abbrev flipAt (i : ID) : _root_.Bool.L := Cleap.choice2 i (fun _ => .true) fun _ => .false
abbrev flipRef (i : ID) : KicsLean.Bool.L :=
  kics.choice2 (a := .bit) i (fun _ => kics.lit true) (fun _ => kics.lit false)
theorem flip_inStep (D : DecisionMap) (i : ID) :
    InStep (SameValue .bit) (Normalize.probe D (flipAt i)) (KicsLean.Bool.L.probe D (flipRef i)) :=
  .choice2 i (.lit true) (.lit false)

/-- **`gSnd` asks what its reference asks**: the second choice only. The first field is in no premise. -/
theorem gSnd_follows (n : Nat) :
    Follows (.bit) (gSnd.L n Supply.root) (.snd (.pair (coin 1) (.choice 2 (.lit true) (.lit false)))) n :=
  fun _ D _ => Second.step (p := .mk (bitAt (.prog [0])) (flipAt (.prog [1])))
    (p' := .mk (coinRef (.prog [0])) (flipRef (.prog [1]))) (Exposes.mk (flip_inStep D (.prog [1]))) (reads_gSnd n)
    (.inl trivial) trivial n

/-- Two calls of one named choice in a pair, of which `gFst` reads the first. -/
def gFstT : Tm [] Bit := .letN (coin 1) (.letS (.pair (.call .here) (.call .here)) (.fst (.var .here)))

/-- **`gFst` with named code**: the choice in the first call. -/
theorem gFst_follows (n : Nat) : Follows (.bit) (gFst.L n Supply.root) gFstT n :=
  fun _ D _ => First.step (p := .mk (bitAt (.prog [0, 0])) (bitAt (.prog [0, 1])))
    (p' := .mk (coinRef (.prog [0, 0])) (coinRef (.prog [0, 1]))) (.mk (bitAt_inStep D (.prog [0, 0]))) (reads_gFst n)
    (.inl trivial) trivial n

/-- The reference's choice of the two pairs. -/
abbrev outsideRef : PairsRef :=
  Cleap.Trace.choice2 (.prog [0]) (fun _ => .mk .false .false) fun _ => .mk .true .false
example (n : Nat) : ref (B false true false) n = outsideRef := rfl

/-- **An outer choice**: exposing the constructor decides it, and the field is there under each alternative. -/
theorem outside_exposed (D : DecisionMap) : Second D outside outsideRef :=
  Exposes.choice2 (.prog [0]) (Exposes.mk (InStep.lit false)) (Exposes.mk (InStep.lit false))

/-- Both are known pairs. -/
theorem outside_known : Known outside := known_choice2 _ trivial trivial
theorem outside_knownRef : KnownRef outsideRef := knownRef_choice2 _ trivial trivial

theorem matchOutside_follows (n : Nat) :
    Follows (.bit) (matchOutside.L n Supply.root) (.snd (B false true false)) n :=
  fun _ D _ => (outside_exposed D).step (reads_outside n) (.inl outside_known) outside_knownRef n

theorem inside_exposed (n : Nat) (D : DecisionMap) : Second D inside (ref (A false true false) n) :=
  Exposes.mk (InStep.lit false)

theorem matchInside_follows (n : Nat) :
    Follows (.bit) (matchInside.L n Supply.root) (.snd (A false true false)) n :=
  fun _ D _ => (inside_exposed n D).step (reads_inside n) (.inl trivial) trivial n

/-- `let p := e; p.2`. -/
def letSnd (e : Tm [] Bits) : Tm [] Bit := .letS e (.snd (.var .here))

/-- **The owner's `p.2`**, which has no level, by the same premise. -/
theorem sndOutside_follows (n : Nat) :
    Follows (.bit) (sndOutside.L n Supply.root) (letSnd (B false true false)) n :=
  fun _ D _ => (outside_exposed D).step reads_sndO (.inr (opens_sndO follow_bit)) outside_knownRef n
theorem sndInside_follows (n : Nat) :
    Follows (.bit) (sndInside.L n Supply.root) (letSnd (A false true false)) n :=
  fun _ D _ => (inside_exposed n D).step reads_sndO (.inr (opens_sndO follow_bit)) trivial n

/-- **For one projection alone the premise is sufficient and not necessary.** `(false, false <|> false).2` asks what
`matchOutside` asks, at every map, and the two constructors aren't exposed in step. -/
theorem one_projection (n : Nat) :
    (∀ D, InStep (SameValue .bit) (Normalize.probe D (matchOutside.L n Supply.root)) (KicsLean.Bool.L.probe D
      (sndL n (.mk .false (Cleap.Trace.choice2 (.prog [0]) (fun _ => .false) fun _ => .false) : PairsRef)))) ∧
    ¬ Second [] outside
      (.mk .false (Cleap.Trace.choice2 (.prog [0]) (fun _ => .false) fun _ => .false) : PairsRef) := by
  refine ⟨fun D => ?_, fun h => nomatch h⟩
  refine cast (congrArg (fun p => InStep (SameValue .bit) p _)
    ((reads_outside n).same reads_sndO follow_bit D outside_known).symm) ?_
  have h : InStep (SameValue .bit) (Normalize.probe D (Cleap.choice2 (.prog [0]) (fun _ => .false) fun _ => .false :
      _root_.Bool.L)) (KicsLean.Bool.L.probe D
        (kics.choice2 (a := .bit) (.prog [0]) (fun _ => kics.lit false) fun _ => kics.lit false)) :=
    .choice2 (.prog [0]) (.lit false) (.lit false)
  have e : Normalize.probe D (Prod.L.sndO outside) = _ := follow_bit.choice D (.prog [0]) [0, 0] _
  refine cast (congrArg (fun p => InStep (SameValue .bit) p _) (e.trans ?_).symm) (by cases n <;> exact h)
  refine Eq.trans ?_ (follow_bit.choice D (.prog [0]) [0, 0] _).symm
  exact askChoice_congr fun
    | 0 | 1 | _ + 2 => rfl

/-! ### The boundary, for the generated programs at every level -/

/-- The whole pairs: `qInside` follows both terms. -/
theorem qInside_follows (n : Nat) : Follows out (qInside.L n Supply.root) (A false true false) n :=
  fun _ D _ => .pair (bitAt_inStep D (.prog [0])) (.lit false)
theorem qInside_follows' (n : Nat) : Follows out (qInside.L n Supply.root) (B false true false) n :=
  fun d D hD => by
    rw [← whole_agrees false true false n D]
    exact qInside_follows n d D hD

/-- **No rule takes a pair that follows a term to its second field**: for the generated `match` and for `p.2`. -/
theorem projected_differs (n : Nat) :
    ¬ Follows (.bit) (matchInside.L n Supply.root) (.snd (B false true false)) n ∧
    ¬ Follows (.bit) (sndInside.L n Supply.root) (.snd (B false true false)) n := by
  constructor <;>
  · intro h
    have h := h 0 [] List.mem_cons_self
    cases n <;> exact nomatch h

theorem no_projection_rule : ¬ ∀ (t : Pairs) (e : Tm [] Bits) (n : Nat),
    Follows out t e n → Follows .bit (Prod.L.sndO t) (.snd e) n := fun h =>
  (projected_differs 0).2 (h _ _ 0 (qInside_follows' 0))

/-! ## Places and counts, by step REP1 -/

/-- The places of the two terms, written here by hand and not read off a program. -/
def sites : ID → Option Nat
  | .prog [0] => some 1
  | .prog [1] => some 2
  | _ => none
/-- The place of `gFst`'s one site: the first call of the named choice. -/
def callSites : ID → Option Nat
  | .prog [0, 0] => some 1
  | .prog [1, 0] => some 1
  | _ => none

/-- The decisions of an answer, oldest first. -/
def demands (s : ID → Option Nat) (x : Answer _root_.Bool.L) : List (Option Nat × Bool) :=
  (x.map.map (decisionView s)).reverse

/-- The answers of a program that follows `e`, from a complete list of traces of `e`. -/
theorem answer_of {t : _root_.Bool.L} {e : Tm [] Bit} {n d : Nat} (h : Follows .bit t e n)
    {l : List (Traced Bit)} (hl : traces e d = some l) {v : Bool} {x : Answer _root_.Bool.L}
    (hx : Derives .bit t v x) : ∃ ks, (ks, v) ∈ l ∧ x = ⟨Outputs.bit.lit v, (derivationAt e n v ks).map⟩ :=
  ⟨altsOf x.map, (traces_mem hl (_, v)).mpr ((generatedReading h v).read ⟨x, hx⟩).2,
    (congrArg Subtype.val ((generatedReading h v).build_read ⟨x, hx⟩)).symm⟩

/-- **`gSnd` decides the second place and no other**: the unread choice has no event. -/
theorem gSnd_demands {n : Nat} {v : Bool} {x : Answer _root_.Bool.L}
    (hx : Derives .bit (gSnd.L n Supply.root) v x) : demands sites x = [(some 2, !v)] := by
  obtain ⟨ks, hk, rfl⟩ := answer_of (gSnd_follows n) (d := 1)
    (l := [([false], true), ([true], false)]) rfl hx
  rcases List.mem_cons.mp hk with h | h
  · cases h; cases n <;> rfl
  · cases List.mem_singleton.mp h; cases n <;> rfl

/-- **`gFst` decides the choice of its first call.** -/
theorem gFst_demands {n : Nat} {v : Bool} {x : Answer _root_.Bool.L}
    (hx : Derives .bit (gFst.L n Supply.root) v x) :
    demands callSites x = [(some 1, v)] ∧ x.map.map Prod.fst = [.prog [0, 0]] := by
  obtain ⟨ks, hk, rfl⟩ := answer_of (gFst_follows n) (d := 1)
    (l := [([false], false), ([true], true)]) rfl hx
  rcases List.mem_cons.mp hk with h | h
  · cases h; cases n <;> exact ⟨rfl, rfl⟩
  · cases List.mem_singleton.mp h; cases n <;> exact ⟨rfl, rfl⟩

/-- **`matchOutside` decides the outer choice, and `matchInside` nothing.** -/
theorem outside_demands {n : Nat} {v : Bool} {x : Answer _root_.Bool.L}
    (hx : Derives .bit (matchOutside.L n Supply.root) v x) :
    v = false ∧ (demands sites x = [(some 1, false)] ∨ demands sites x = [(some 1, true)]) := by
  obtain ⟨ks, hk, rfl⟩ := answer_of (matchOutside_follows n) (snd_traces _ _ _).2 hx
  rcases List.mem_cons.mp hk with h | h
  · cases h; exact ⟨rfl, .inl (by cases n <;> rfl)⟩
  · cases List.mem_singleton.mp h; exact ⟨rfl, .inr (by cases n <;> rfl)⟩
theorem inside_demands {n : Nat} {v : Bool} {x : Answer _root_.Bool.L}
    (hx : Derives .bit (matchInside.L n Supply.root) v x) : v = false ∧ demands sites x = [] := by
  obtain ⟨ks, hk, rfl⟩ := answer_of (matchInside_follows n) (snd_traces _ _ _).1 hx
  cases List.mem_singleton.mp hk; exact ⟨rfl, by cases n <;> rfl⟩

/-- The source's events are these, by the general theorem. -/
example {n : Nat} {v : Bool} {x : Answer _root_.Bool.L} (hx : Derives .bit (matchOutside.L n Supply.root) v x) :
    (events (.snd (B false true false)) (altsOf x.map)).map eventView =
      demands (placeOf (.snd (B false true false))) x :=
  generated_places (matchOutside_follows n) hx

/-! ### The rounds at every level: the level isn't seen, since every pair here is known -/

theorem gSnd_level (n b : Nat) : searchAt gSnd.L n b = searchAt gSnd.L 0 b :=
  search_level (fun D => (reads_gSnd n).same (reads_gSnd 0) follow_bit D (p := .mk _ _) trivial) b
theorem gFst_level (n b : Nat) : searchAt gFst.L n b = searchAt gFst.L 0 b :=
  search_level (fun D => (reads_gFst n).same (reads_gFst 0) follow_bit D
    (p := .mk (bitAt (.prog [0, 0])) (bitAt (.prog [0, 1]))) trivial) b
theorem matchOutside_level (n b : Nat) : searchAt matchOutside.L n b = searchAt matchOutside.L 0 b :=
  search_level (fun D => (reads_outside n).same (reads_outside 0) follow_bit D outside_known) b
theorem matchInside_level (n b : Nat) : searchAt matchInside.L n b = searchAt matchInside.L 0 b :=
  search_level (fun D => (reads_inside n).same (reads_inside 0) follow_bit D (p := inside) trivial) b
/-- **And the `match` runs as `p.2` does.** -/
theorem match_is_snd (n b : Nat) : searchAt matchOutside.L n b = searchAt sndOutside.L n b := by
  have h : StepsWith Eq (matchOutside.L n Supply.root) (sndOutside.L n Supply.root) := stepsWith_eq fun D =>
    (reads_outside n).same reads_sndO follow_bit D outside_known
  have hr := search_sameRun h b
  have ha := hr.answers.eq_of_eq
  have hf := hr.flags
  have hn := hr.nodes
  generalize searchAt matchOutside.L n b = r at ha hf hn
  generalize searchAt sndOutside.L n b = r' at ha hf hn
  cases r; cases r'
  cases ha; cases hf; cases hn
  rfl

/-- **The exact answers at every level**, with decisions and flags. -/
theorem outside_shown (n : Nat) : shown (searchAt matchOutside.L n 3) = bothAlts := by
  rw [matchOutside_level]; decide +kernel
theorem inside_shown (n : Nat) : shown (searchAt matchInside.L n 1) = once := by
  rw [matchInside_level]; decide +kernel

/-- **The least budgets, at every level**: three nodes, and one. With one fewer the search is cut. -/
theorem least_budgets (n : Nat) :
    (searchAt matchOutside.L n 3).flags = Flags.none ∧ (searchAt matchOutside.L n 2).flags.budgetCut = true ∧
    (searchAt matchOutside.L n 2).answers.length = 1 ∧
    (searchAt matchInside.L n 1).flags = Flags.none ∧ (searchAt matchInside.L n 0).flags.budgetCut = true ∧
    (searchAt gSnd.L n 3).flags = Flags.none ∧ (searchAt gFst.L n 3).flags = Flags.none := by
  rw [matchOutside_level n 3, matchOutside_level n 2, matchInside_level n 1, matchInside_level n 0, gSnd_level,
    gFst_level]
  decide +kernel

/-- **The counts, with no premise left**: `false` twice and once, at every level. -/
theorem counts (n : Nat) :
    (valuesOf .bit (searchAt matchOutside.L n 3).answers).count false = 2 ∧
    (valuesOf .bit (searchAt matchInside.L n 1).answers).count false = 1 ∧
    (valuesOf .bit (searchAt gSnd.L n 3).answers).count true = 1 ∧
    (valuesOf .bit (searchAt gSnd.L n 3).answers).count false = 1 ∧
    (valuesOf .bit (searchAt gFst.L n 3).answers).count true = 1 ∧
    (valuesOf .bit (searchAt gFst.L n 3).answers).count false = 1 :=
  have hb := least_budgets n
  have ho := congrArg Flags.budgetCut hb.1
  have hi := congrArg Flags.budgetCut hb.2.2.2.1
  have hs := congrArg Flags.budgetCut hb.2.2.2.2.2.1
  have hf := congrArg Flags.budgetCut hb.2.2.2.2.2.2
  ⟨count_generated (d := 1) (matchOutside_follows n) ho rfl, count_generated (d := 1) (matchInside_follows n) hi rfl,
    count_generated (d := 1) (gSnd_follows n) hs rfl, count_generated (d := 1) (gSnd_follows n) hs rfl,
    count_generated (d := 1) (gFst_follows n) hf rfl, count_generated (d := 1) (gFst_follows n) hf rfl⟩

/-! ## A projection of a projection -/

@[logic] def nested : Bool := let p := ((false <|> true, true <|> false), false); p.1.2

/-- `((coin, coin'), false).1.2`: the constructor of the inner pair is exposed through the outer one, by the same
rule with `expose` as the observation. -/
theorem nested_follows (n : Nat) : Follows (.bit) (nested.L n Supply.root)
    (.letS (.pair (.pair (coin 1) (.choice 2 (.lit true) (.lit false))) (.lit false)) (.snd (.fst (.var .here)))) n :=
  fun _ D _ => by
    let q : Pairs := .mk (bitAt (.prog [0])) (flipAt (.prog [1]))
    let q' : PairsRef := .mk (coinRef (.prog [0])) (flipRef (.prog [1]))
    have inner : Second D q q' := Exposes.mk (flip_inStep D (.prog [1]))
    have outer : Second D (Prod.L.fstO (.mk q (.false : _root_.Bool.L)))
        (KicsLean.fst.L n (.mk q' (.false : KicsLean.Bool.L))) :=
      Exposes.consumer reads_fstO (reads_fst n) follow_expose follow_exposeRef (.inl trivial) trivial
        (Exposes.mk inner)
    exact outer.step reads_sndO (.inl trivial) (by cases n <;> exact trivial) n

/-! ## Controls -/

/-! ### A field that isn't read -/

/-- It may fail or be cut, and the other field is there all the same, at level zero and above. -/
theorem unread (n : Nat) (b : _root_.Bool.L) :
    matchOutside.M1.L n (fun b => b) (.mk .fail b) = b ∧ matchOutside.M1.L n (fun b => b) (.mk .cut b) = b ∧
    Prod.L.sndO (Prod.L.mk (.fail : _root_.Bool.L) b) = b ∧ Prod.L.sndO (Prod.L.mk (.cut : _root_.Bool.L) b) = b := by
  cases n <;> exact ⟨rfl, rfl, rfl, rfl⟩
/-- The whole pair has no value then: failure and cut stay apart. -/
theorem unread_whole (D : DecisionMap) (b : _root_.Bool.L) :
    Normalize.probe D (.mk .fail b : Pairs) = .fail ∧ Normalize.probe D (.mk .cut b : Pairs) = .cut :=
  ⟨Cleap.Std.ProdStep.probe_mk_fail b rfl, Cleap.Std.ProdStep.probe_mk_cut b rfl⟩
/-- A pair that itself fails, is cut or is guarded: the projection has the same outcome. -/
theorem spine (n : Nat) (g : ID) (c : KicsLean.Constraint) (p : Pairs) :
    matchOutside.M1.L n (fun b => b) .fail = .fail ∧ matchOutside.M1.L n (fun b => b) .cut = .cut ∧
    matchOutside.M1.L n (fun b => b) (.guard g c p) = .guard g c (matchOutside.M1.L n (fun b => b) p) := by
  cases n <;> exact ⟨rfl, rfl, rfl⟩

/-! ### One field read twice, and one that is computed twice -/

@[logic] def readTwice : Bool × Bool := let p := (false, false <|> true); (p.2, p.2)
@[logic] def field : Bool := match (false, false <|> true) with | (_, b) => b
@[logic] def runTwice : Bool × Bool := (field, field)

def fieldT {Γ : Ctx} : Tm Γ Bits := .pair (.lit false) (coin 1)
def readTwiceT : Tm [] Bits := .letS fieldT (.pair (.snd (.var .here)) (.snd (.var .here)))
def runTwiceT : Tm [] Bits := .letN (.snd fieldT) (.pair (.call .here) (.call .here))

theorem reads_field : ∀ n, Reads (fun _ y => y) (field.M1.L n fun b => b)
  | 0 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | _ + 1 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

theorem field_exposed (D : DecisionMap) (i : ID) : Second D (.mk (.false : _root_.Bool.L) (bitAt i))
    (.mk (.false : KicsLean.Bool.L) (coinRef i)) := Exposes.mk (bitAt_inStep D i)

theorem readTwice_follows (n : Nat) : Follows out (readTwice.L n Supply.root) readTwiceT n := fun _ D _ =>
  have h := (field_exposed D (.prog [0])).step reads_sndO (.inl trivial) trivial n
  .pair h h

/-- Each run has its own identity, `[0, 0]` and `[0, 1]` below the two calls. -/
theorem runTwice_follows (n : Nat) : Follows out (runTwice.L n Supply.root) runTwiceT n := fun _ D _ =>
  have h := fun i => (field_exposed D i).step (reads_field n) (.inl trivial) trivial n
  .pair (h (.prog [0, 0])) (h (.prog [0, 1]))

theorem twice_traces : traces readTwiceT 2 = some [([false], (false, false)), ([true], (true, true))] ∧
    traces runTwiceT 2 = some [([false, false], (false, false)), ([false, true], (false, true)),
      ([true, false], (true, false)), ([true, true], (true, true))] := ⟨rfl, rfl⟩

/-- **A mixed answer**: only the program that runs the field twice has it. -/
theorem twice_mixed (n : Nat) : (¬ ∃ x, Derives out (readTwice.L n Supply.root) (false, true) x) ∧
    ∃ x, Derives out (runTwice.L n Supply.root) (false, true) x := by
  constructor
  · rintro ⟨x, hx⟩
    have h := (traces_mem twice_traces.1 (_, (false, true))).mpr
      ((generatedReading (readTwice_follows n) (false, true)).read ⟨x, hx⟩).2
    rcases List.mem_cons.mp h with h | h
    · exact Bool.noConfusion (show true = false from congrArg (fun x => x.2.2) h)
    · exact Bool.noConfusion
        (show false = true from congrArg (fun x => x.2.1) (List.mem_singleton.mp h))
  · exact ⟨_, ((generatedReading (runTwice_follows n) (false, true)).build ⟨[false, true],
      (traces_mem twice_traces.2 ([false, true], (false, true))).mp
        (List.mem_cons_of_mem _ List.mem_cons_self)⟩).2⟩

/-! ### Correlation: both fields of one diagonal choice -/

@[logic] def bothFields : Bool × Bool := let p := (false, false) <|> (true, true); (p.1, p.2)
@[logic] def firstOf : Bool := match (false, false) <|> (true, true) with | (a, _) => a
@[logic] def secondOf : Bool := match (false, false) <|> (true, true) with | (_, b) => b
/-- **The wrong implementation**: each projection evaluates the pair for itself. -/
@[logic] def apartFields : Bool × Bool := (firstOf, secondOf)

def diagonalIn {Γ : Ctx} : Tm Γ Bits := .choice 1 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit true))
def bothFieldsT : Tm [] Bits := .letS diagonalIn (.pair (.fst (.var .here)) (.snd (.var .here)))
def apartFieldsT : Tm [] Bits := .letN diagonalIn (.pair (.fst (.call .here)) (.snd (.call .here)))

/-- The two diagonal pairs, chosen at `i`, as generated. -/
abbrev diag (i : ID) : Pairs := Cleap.choice2 i (fun _ => .mk .false .false) fun _ => .mk .true .true

example (n : Nat) : bothFields.L n Supply.root =
    .mk (Prod.L.fstO (diag (.prog [0]))) (Prod.L.sndO (diag (.prog [0]))) := rfl
example (n : Nat) : apartFields.L n Supply.root =
    .mk (firstOf.M1.L n (fun a => a) (diag (.prog [0, 0]))) (secondOf.M1.L n (fun b => b) (diag (.prog [0, 1]))) :=
  rfl

/-- The reference's choice of the two pairs. -/
abbrev diagRef (i : ID) : PairsRef :=
  Cleap.Trace.choice2 i (fun _ => .mk .false .false) fun _ => .mk .true .true

theorem diag_known (i : ID) : Known (diag i) := known_choice2 i trivial trivial
theorem diag_knownRef (i : ID) : KnownRef (diagRef i) := knownRef_choice2 i trivial trivial
theorem diag_first (D : DecisionMap) (i : ID) : First D (diag i) (diagRef i) :=
  Exposes.choice2 i (Exposes.mk (InStep.lit false)) (Exposes.mk (InStep.lit true))
theorem diag_second (D : DecisionMap) (i : ID) : Second D (diag i) (diagRef i) :=
  Exposes.choice2 i (Exposes.mk (InStep.lit false)) (Exposes.mk (InStep.lit true))

theorem bothFields_follows (n : Nat) : Follows out (bothFields.L n Supply.root) bothFieldsT n := fun _ D _ =>
  .pair ((diag_first D (.prog [0])).step reads_fstO (.inl (diag_known _)) (diag_knownRef _) n)
    ((diag_second D (.prog [0])).step reads_sndO (.inl (diag_known _)) (diag_knownRef _) n)

theorem reads_firstOf : ∀ n, Reads (fun x _ => x) (firstOf.M1.L n fun b => b)
  | 0 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | _ + 1 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem reads_secondOf : ∀ n, Reads (fun _ y => y) (secondOf.M1.L n fun b => b)
  | 0 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | _ + 1 => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

theorem apartFields_follows (n : Nat) : Follows out (apartFields.L n Supply.root) apartFieldsT n := fun _ D _ =>
  .pair ((diag_first D (.prog [0, 0])).step (reads_firstOf n) (.inl (diag_known _)) (diag_knownRef _) n)
    ((diag_second D (.prog [0, 1])).step (reads_secondOf n) (.inl (diag_known _)) (diag_knownRef _) n)

theorem correlated_traces : traces bothFieldsT 2 = some [([false], (false, false)), ([true], (true, true))] ∧
    traces apartFieldsT 2 = some [([false, false], (false, false)), ([false, true], (false, true)),
      ([true, false], (true, false)), ([true, true], (true, true))] := ⟨rfl, rfl⟩

/-- **The shared program excludes the mixed answer, and the other admits it.** -/
theorem correlated (n : Nat) : (¬ ∃ x, Derives out (bothFields.L n Supply.root) (false, true) x) ∧
    ∃ x, Derives out (apartFields.L n Supply.root) (false, true) x := by
  constructor
  · rintro ⟨x, hx⟩
    have h := (traces_mem correlated_traces.1 (_, (false, true))).mpr
      ((generatedReading (bothFields_follows n) (false, true)).read ⟨x, hx⟩).2
    rcases List.mem_cons.mp h with h | h
    · exact Bool.noConfusion (show true = false from congrArg (fun x => x.2.2) h)
    · exact Bool.noConfusion
        (show false = true from congrArg (fun x => x.2.1) (List.mem_singleton.mp h))
  · exact ⟨_, ((generatedReading (apartFields_follows n) (false, true)).build ⟨[false, true],
      (traces_mem correlated_traces.2 ([false, true], (false, true))).mp
        (List.mem_cons_of_mem _ List.mem_cons_self)⟩).2⟩

/-! ### A pair that isn't known: outside the closed theorems

No term of the language gives one. Here the level matters. -/

/-- The pair at `[0]`, decided to be a pair. -/
def opened : DecisionMap := [(.prog [0], KicsLean.Decision.ctor 0 2)]

/-- **At level zero the `match` is cut on it, and the projection isn't.** -/
theorem unknown_zero : Normalize.probe opened (matchOutside.M1.L 0 (fun b => b) (.hole (.prog [0]))) = .cut ∧
    Normalize.probe opened (Prod.L.sndO (.hole (.prog [0]) : Pairs)) = .value (.hole (.arg 1 (.prog [0]))) :=
  ⟨(follow_bit.choice opened (.prog [0]) [2] _).trans rfl, (follow_bit.choice opened (.prog [0]) [2] _).trans rfl⟩

/-- **From level one on the `match` opens it as the projection does**, at every map, so the rule holds for every
pair. -/
theorem unknown_succ (n : Nat) :
    OpensHoles (Normalize.probe (α := _root_.Bool.L)) (fun _ y => y) (matchOutside.M1.L (n + 1) fun b => b) :=
  fun D i => (follow_bit.choice D i [2] _).trans (askChoice_sole (by cases n <;> rfl))

/-- So level one is the threshold for unknown pairs, and it can't be lowered. -/
theorem threshold : ¬ OpensHoles (Normalize.probe (α := _root_.Bool.L)) (fun _ y => y)
    (matchOutside.M1.L 0 fun b => b) := fun h => nomatch unknown_zero.1.symm.trans (h opened (.prog [0]))

/-! ### `if`: what transfers

`Follow`, `andThen` and `inStep_andThen` transfer. `expose` isn't needed: a bit has no fields, so its probe is already
the exposure of its constructor. What is new is the continuation, which selects one of two terms. -/

/-- The generated function of an `if` on a known bit, with its two branches. -/
structure ReadsBit {γ : Type} [NonDet γ] (e₀ e₁ : γ) (m : _root_.Bool.L → γ) : Prop where
  no : m .false = e₀
  yes : m .true = e₁
  choice : ∀ i ars alts, m (.choice i ars alts) = NonDet.choice i ars fun j => m (alts j)

theorem reads_if (e₀ e₁ : _root_.Bool.L) : ∀ n, ReadsBit e₀ e₁ (gIf.M1.L n (fun _ => e₀) fun _ => e₁)
  | 0 => ⟨rfl, rfl, fun _ _ _ => rfl⟩
  | _ + 1 => ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- Of a condition that is one choice between two bits, `if` asks the choice and then the selected branch. -/
theorem if_choice {e₀ e₁ : _root_.Bool.L} {m : _root_.Bool.L → _root_.Bool.L} (h : ReadsBit e₀ e₁ m)
    (D : DecisionMap) (i : ID) : Normalize.probe D (m (bitAt i)) = askChoice D i [0, 0] fun
      | 0 => Normalize.probe D e₀
      | 1 => Normalize.probe D e₁
      | _ + 2 => Normalize.probe D (m .fail) := by
  show Normalize.probe D (m (.choice i [0, 0] _)) = _
  rw [h.choice]
  exact (follow_bit.choice D i [0, 0] _).trans (askChoice_congr fun
    | 0 => congrArg _ h.no
    | 1 => congrArg _ h.yes
    | _ + 2 => rfl)

/-- `if coin then (true <|> true) else coin'`. -/
def gIfT : Tm [] Bit := .ite (coin 1) (coin 2) (.choice 3 (.lit true) (.lit true))

/-- **`gIf` at every level.** Both branches contain a choice, and each is compared only where it is selected. -/
theorem gIf_follows (n : Nat) : Follows (.bit) (gIf.L n Supply.root) gIfT n := fun _ D _ => by
  have hl := if_choice (reads_if (bitAt (.prog [1]))
    (Cleap.choice2 (.prog [2]) (fun _ => .true) fun _ => .true) n) D (.prog [0])
  refine cast (congrArg (fun p => InStep (SameValue .bit) p _) hl.symm) ?_
  cases n <;>
  · refine cast (congrArg (fun p => InStep (SameValue .bit) _ p)
      (follow_refBit.choice D (.prog [0]) [0, 0] _).symm) ?_
    refine inStep_askChoice (.prog [0]) [0, 0] fun _ k _ _ => ?_
    match k with
    | 0 => exact bitAt_inStep D (.prog [1])
    | 1 => exact InStep.choice2 (.prog [2]) (.lit true) (.lit true)
    | _ + 2 => exact .fail

/-- The branch that isn't selected has no event: two decisions in each answer, of three choices. -/
example : (traces gIfT 2) = some [([false, false], false), ([false, true], true), ([true, false], true),
    ([true, true], true)] := rfl
example : (events gIfT [false, true]).map Event.site = [1, 2] ∧ (events gIfT [true, false]).map Event.site = [1, 3] :=
  ⟨rfl, rfl⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP3Projection.gSnd_follows' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms gSnd_follows
/-- info: 'Cleap.Tests.REP3Projection.matchOutside_follows' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms matchOutside_follows
/-- info: 'Cleap.Tests.REP3Projection.no_projection_rule' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms no_projection_rule
/-- info: 'Cleap.Tests.REP3Projection.counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms counts
/-- info: 'Cleap.Tests.REP3Projection.correlated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms correlated

end Cleap.Tests.REP3Projection
