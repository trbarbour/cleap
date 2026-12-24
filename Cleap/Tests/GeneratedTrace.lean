import Cleap.Bridge.TraceGenerated
import Cleap.Tests.TraceCount

/-!
# Cleap.Tests.GeneratedTrace: two generated pairs and their traces (step REP1.2, tests T2 to T4)

doc/TASK-REP1.md T2, T3, T4; `Cleap/Bridge/TraceGenerated.lean`. The two programs are those of
`Cleap/Tests/TraceCount.lean`, as the generator wrote them: `gShared`, one shared choice read twice, and
`gTwo`, two choices. Their sources are `p4` and `p5`, given by hand.
-/

namespace Cleap.Tests.GeneratedTrace

open Cleap.Trace Cleap.Tests.TraceCount
open KicsLean (Answer DecisionMap Flags HasDerivation ID Normalize Program Supply searchAt)

/-- The lifted type of the two results: the product's owner over the derived bits. -/
abbrev Pairs : Type := Prod.L _root_.Bool.L _root_.Bool.L

/-- Its finished values. -/
def out : Outputs Pairs Bits := .pair .bit .bit

/-- They mean the pairs of bits, by the owners' own semantics. -/
theorem out_sem (σ : KicsLean.Valuation) (v : Bool × Bool) :
    KicsLean.Semantics.sem σ (out.lit v) = .value v := Outputs.sem_pair_bits σ v

/-! ## The one fact about each program -/

/-- The choice between the two bits with the identity `i`. -/
abbrev bitAt (i : ID) : _root_.Bool.L := Cleap.choice2 i (fun _ => .false) (fun _ => .true)

/-- What the generator wrote. -/
example (n : Nat) (s : Supply) : gShared.L n s = .mk (bitAt (.prog (0 :: s))) (bitAt (.prog (0 :: s))) := rfl
example (n : Nat) (s : Supply) : gTwo.L n s = .mk (bitAt (.prog (0 :: s))) (bitAt (.prog (1 :: s))) := rfl

theorem bitAt_inStep (D : DecisionMap) (i : ID) : InStep (SameValue .bit) (Normalize.probe D (bitAt i))
    (Normalize.probe D (kics.choice2 (a := .bit) i (fun _ => kics.lit false) (fun _ => kics.lit true))) :=
  .choice2 i (.lit false) (.lit true)

/-- **`gShared` asks what its reference asks**, at every level and every map. -/
theorem shared_follows (n : Nat) : Follows out (gShared.L n Supply.root) p4 n := fun _ D _ =>
  .pair (bitAt_inStep D (.prog [0])) (bitAt_inStep D (.prog [0]))

/-- **So does `gTwo`.** -/
theorem two_follows (n : Nat) : Follows out (gTwo.L n Supply.root) p5 n := fun _ D _ =>
  .pair (bitAt_inStep D (.prog [0])) (bitAt_inStep D (.prog [1]))

/-! ## T2: every answer, with its decisions -/

/-- **The answers of `gShared`**: two equal bits, and one decision. The map has the newest first. -/
theorem shared_iff (n : Nat) (v : Bool × Bool) (x : Answer Pairs) :
    Derives out (gShared.L n Supply.root) v x ↔
      v.1 = v.2 ∧ x = ⟨out.lit v, [(.prog [0], dec v.1)]⟩ := by
  have ht : traces p4 1 = some [([false], (false, false)), ([true], (true, true))] := rfl
  constructor
  · intro hx
    have hr := congrArg Subtype.val ((generatedReading (shared_follows n) v).build_read ⟨x, hx⟩)
    have hm := (traces_mem ht (altsOf x.map, v)).mpr
      ((generatedReading (shared_follows n) v).read ⟨x, hx⟩).2
    generalize hk : altsOf x.map = ks at hm
    have hr : (⟨out.lit v, (derivationAt p4 n v ks).map⟩ : Answer Pairs) = x := hk ▸ hr
    rcases List.mem_cons.mp hm with h | h
    · cases h; exact ⟨rfl, hr.symm⟩
    · cases List.mem_singleton.mp h; exact ⟨rfl, hr.symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨b, c⟩ := v
    cases (show b = c from h)
    have hv : Valid p4 (b, b) [b] := (traces_mem ht ([b], (b, b))).mp (by
      cases b
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
    have := ((generatedReading (shared_follows n) (b, b)).build ⟨[b], hv⟩).2
    cases b <;> exact this

/-- The traces of `p5`: its two alternatives, in the order of the pair. -/
theorem two_valid (b c : Bool) : Valid p5 (b, c) [b, c] := by
  have ht : traces p5 2 = some [([false, false], (false, false)), ([false, true], (false, true)),
    ([true, false], (true, false)), ([true, true], (true, true))] := rfl
  refine (traces_mem ht ([b, c], (b, c))).mp ?_
  cases b <;> cases c
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- **The answers of `gTwo`**: any two bits, with two decisions, the first choice's first. -/
theorem two_iff (n : Nat) (v : Bool × Bool) (x : Answer Pairs) :
    Derives out (gTwo.L n Supply.root) v x ↔
      x = ⟨out.lit v, [(.prog [1], dec v.2), (.prog [0], dec v.1)]⟩ := by
  have ht : traces p5 2 = some [([false, false], (false, false)), ([false, true], (false, true)),
    ([true, false], (true, false)), ([true, true], (true, true))] := rfl
  constructor
  · intro hx
    have hr := congrArg Subtype.val ((generatedReading (two_follows n) v).build_read ⟨x, hx⟩)
    have hm := (traces_mem ht (altsOf x.map, v)).mpr
      ((generatedReading (two_follows n) v).read ⟨x, hx⟩).2
    generalize hk : altsOf x.map = ks at hm
    have hr : (⟨out.lit v, (derivationAt p5 n v ks).map⟩ : Answer Pairs) = x := hk ▸ hr
    rcases List.mem_cons.mp hm with h | h
    · cases h; exact hr.symm
    rcases List.mem_cons.mp h with h | h
    · cases h; exact hr.symm
    rcases List.mem_cons.mp h with h | h
    · cases h; exact hr.symm
    · cases List.mem_singleton.mp h; exact hr.symm
  · rintro rfl
    obtain ⟨b, c⟩ := v
    have := ((generatedReading (two_follows n) (b, c)).build ⟨[b, c], two_valid b c⟩).2
    cases b <;> cases c <;> exact this

/-- **A mixed result**: only the program with two choices has it. -/
theorem mixed (n : Nat) : (¬ ∃ x, Derives out (gShared.L n Supply.root) (false, true) x) ∧
    ∃ x, Derives out (gTwo.L n Supply.root) (false, true) x :=
  ⟨fun ⟨x, hx⟩ => absurd ((shared_iff n (false, true) x).mp hx).1 (by decide),
    ⟨_, (two_iff n (false, true) _).mpr rfl⟩⟩

/-- So `gShared` doesn't follow `p5`: the fact of the first section isn't true of any pair and any source. -/
theorem shared_not_two (n : Nat) : ¬ Follows out (gShared.L n Supply.root) p5 n := fun h =>
  (mixed n).1 ⟨_, ((generatedReading h (false, true)).build ⟨[false, true], two_valid false true⟩).2⟩

/-! ### The places, against labels that are written here -/

/-- The place of `gShared`'s choice in the program, by hand. -/
def sharedSites : ID → Option Nat
  | .prog [0] => some 1
  | _ => none

/-- The places of `gTwo`'s choices, by hand: the left component's is 1. -/
def twoSites : ID → Option Nat
  | .prog [0] => some 1
  | .prog [1] => some 2
  | _ => none

/-- The decisions of an answer, oldest first, as places and alternatives. -/
def demands (sites : ID → Option Nat) (x : Answer Pairs) : List (Option Nat × Bool) :=
  (x.map.map (decisionView sites)).reverse

theorem shared_demands {n : Nat} {v : Bool × Bool} {x : Answer Pairs}
    (hx : Derives out (gShared.L n Supply.root) v x) : demands sharedSites x = [(some 1, v.1)] := by
  obtain ⟨_, rfl⟩ := (shared_iff n v x).mp hx
  obtain ⟨b, c⟩ := v
  cases b <;> rfl

theorem two_demands {n : Nat} {v : Bool × Bool} {x : Answer Pairs}
    (hx : Derives out (gTwo.L n Supply.root) v x) :
    demands twoSites x = [(some 1, v.1), (some 2, v.2)] := by
  cases (two_iff n v x).mp hx
  obtain ⟨b, c⟩ := v
  cases b <;> cases c <;> rfl

/-- The source's events are these, by the general theorem. -/
example {n : Nat} {v : Bool × Bool} {x : Answer Pairs} (hx : Derives out (gTwo.L n Supply.root) v x) :
    (events p5 (altsOf x.map)).map eventView = demands (placeOf p5) x := generated_places (two_follows n) hx

/-! ### The comparison with the reference -/

/-- A route that a client might write for `gTwo`: from the value alone. It keeps the trace, so it is the
comparison, and keeps the decisions. -/
def byValue (n : Nat) (v : Bool × Bool) (_ : { x // Derives out (gTwo.L n Supply.root) v x }) :
    { y // KicsLean.DerivationOf (target p5 n) v y } :=
  toDerivation p5 n v ⟨[v.1, v.2], two_valid v.1 v.2⟩

theorem byValue_eq (n : Nat) (v : Bool × Bool) (x : { x // Derives out (gTwo.L n Supply.root) v x }) :
    byValue n v x = toReference (two_follows n) v x ∧ (byValue n v x).1.map = x.1.map :=
  any_route (two_follows n) v (fun x => by
    have hx := (two_iff n v x.1).mp x.2
    rw [hx]
    refine (congrArg Subtype.val (toTrace_toDerivation p5 n v _)).trans ?_
    obtain ⟨b, c⟩ := v
    cases b <;> cases c <;> rfl) x

/-! ### The counts -/

section Counts

variable {n budget : Nat}

theorem shared_counts (h : (searchAt gShared.L n budget).flags.budgetCut = false) :
    let vs := valuesOf out (searchAt gShared.L n budget).answers
    vs.count (false, false) = 1 ∧ vs.count (true, true) = 1 ∧ vs.count (false, true) = 0 ∧
      vs.count (true, false) = 0 ∧ (searchAt gShared.L n budget).answers.length = 2 :=
  have hf := shared_follows n
  ⟨count_generated (d := 1) hf h rfl, count_generated (d := 1) hf h rfl, count_generated (d := 1) hf h rfl,
    count_generated (d := 1) hf h rfl, length_generated (d := 1) hf h rfl⟩

theorem two_counts (h : (searchAt gTwo.L n budget).flags.budgetCut = false) :
    let vs := valuesOf out (searchAt gTwo.L n budget).answers
    vs.count (false, false) = 1 ∧ vs.count (true, true) = 1 ∧ vs.count (false, true) = 1 ∧
      vs.count (true, false) = 1 ∧ (searchAt gTwo.L n budget).answers.length = 4 :=
  have hf := two_follows n
  ⟨count_generated (d := 2) hf h rfl, count_generated (d := 2) hf h rfl, count_generated (d := 2) hf h rfl,
    count_generated (d := 2) hf h rfl, length_generated (d := 2) hf h rfl⟩

/-- Every answer is finished, at any budget. -/
example : ∀ x ∈ (searchAt gShared.L n budget).answers, (out.read x.value).isSome = true :=
  generated_ground (shared_follows n)
example : ∀ x ∈ (searchAt gTwo.L n budget).answers, (out.read x.value).isSome = true :=
  generated_ground (two_follows n)

/-- **Ten nodes suffice, at every level**: nothing was cut and nothing is undecided. -/
theorem shared_budget (n : Nat) : (searchAt gShared.L n 10).flags = Flags.none :=
  (congrArg KicsLean.Result.flags (show searchAt gShared.L n 10 = searchAt gShared.L 0 10 from rfl)).trans
    (by decide +kernel)
theorem two_budget (n : Nat) : (searchAt gTwo.L n 10).flags = Flags.none :=
  (congrArg KicsLean.Result.flags (show searchAt gTwo.L n 10 = searchAt gTwo.L 0 10 from rfl)).trans
    (by decide +kernel)

/-- So the counts hold of actual searches, with no hypothesis left. -/
example (n : Nat) : (valuesOf out (searchAt gTwo.L n 10).answers).count (false, true) = 1 :=
  (two_counts (congrArg Flags.budgetCut (two_budget n))).2.2.1
example (n : Nat) : (valuesOf out (searchAt gShared.L n 10).answers).count (false, true) = 0 :=
  (shared_counts (congrArg Flags.budgetCut (shared_budget n))).2.2.1

/-- The premise says something: with one node the search is cut, and has no answer. -/
example : (searchAt gShared.L 0 1).flags.budgetCut = true ∧ (searchAt gShared.L 0 1).answers.length = 0 := by
  decide +kernel

end Counts

/-! ## T3: the generated pair with its two places exchanged -/

/-- `gTwo` with the numbers of its choices exchanged. -/
def exchangedGen : Program Pairs := fun _ s => .mk (bitAt (.prog (1 :: s))) (bitAt (.prog (0 :: s)))

/-- What an observer of values and alternatives sees of a search. -/
def seen (P : Program Pairs) : List (Option (Val Bits) × List Bool) :=
  (searchAt P 0 10).answers.map fun x => (out.read x.value, altsOf x.map)

/-- **Values, counts and lists of alternatives don't tell it from `gTwo`.** -/
theorem exchanged_seen : seen exchangedGen = seen gTwo.L := by decide +kernel

/-- Its answer for `(false, true)`. -/
def wrong : Answer Pairs := ⟨out.lit (false, true), [(.prog [0], dec true), (.prog [1], dec false)]⟩

/-- The exchanged program is right for another source, `backwards`, which reads its second choice first. So
the term that a program is compared with decides what is found. -/
theorem exchanged_follows (n : Nat) : Follows out (exchangedGen n Supply.root) backwards n := fun _ D _ =>
  .pair (bitAt_inStep D (.prog [1])) (bitAt_inStep D (.prog [0]))

/-- It is an answer, for the real probe. -/
theorem wrong_derives (n : Nat) : Derives out (exchangedGen n Supply.root) (false, true) wrong := by
  have ht : traces backwards 2 = some [([false, false], (false, false)), ([false, true], (false, true)),
    ([true, false], (true, false)), ([true, true], (true, true))] := rfl
  exact ((generatedReading (exchanged_follows n) (false, true)).build ⟨[false, true],
    (traces_mem ht ([false, true], (false, true))).mp (List.mem_cons_of_mem _ List.mem_cons_self)⟩).2

/-- **The first event fails**: the source chooses at 1, and this program at 2. The labels are those of
`twoSites`, fixed for the right program. -/
theorem wrong_places : demands twoSites wrong = [(some 2, false), (some 1, true)] ∧
    mismatch ((events p5 [false, true]).map eventView) (demands twoSites wrong) = some (0, some 1, some 2) := by
  decide

/-- **So it doesn't follow `p5`**, at any level. -/
theorem exchanged_refused (n : Nat) : ¬ Follows out (exchangedGen n Supply.root) p5 n := fun h =>
  absurd (generated_places h (wrong_derives n)) (by decide)

/-- With the expected labels exchanged too, nothing would be seen: they have to be fixed apart. -/
def movedSites : ID → Option Nat
  | .prog [0] => some 2
  | .prog [1] => some 1
  | _ => none
example : mismatch ((events p5 [false, true]).map eventView) (demands movedSites wrong) = none := by decide

/-! ## T4: controls -/

/-- A field that isn't read has no decision: `gFst` and `gSnd` take one each of two. At level 2, where
they were compared with the translation. -/
example : (searchAt gFst.L 2 20).answers.map (fun x => x.map.map Prod.fst) = [[.prog [0, 0]], [.prog [0, 0]]] := by
  decide +kernel
example : (searchAt gSnd.L 2 20).answers.map (fun x => x.map.map Prod.fst) = [[.prog [1]], [.prog [1]]] := by
  decide +kernel

/-- A choice that is read twice has one: `shared_iff`. -/
example (n : Nat) (x : Answer Pairs) (h : Derives out (gShared.L n Supply.root) (true, true) x) :
    x.map.length = 1 := by
  rw [((shared_iff n _ x).mp h).2]; rfl

section Competing
attribute [local instance high] Client.blind

/-- **`Follows` is about the normalizer that the client gets.** With one that reads nothing, `gShared`
has no answer, and the fact fails at the empty map. -/
example : (searchAt gShared.L 0 10).answers.length = 0 := by decide +kernel
example : ¬ Follows out (gShared.L 0 Supply.root) p4 0 := fun h => nomatch h 0 [] List.mem_cons_self

end Competing

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.GeneratedTrace.shared_follows' does not depend on any axioms -/
#guard_msgs in #print axioms shared_follows
/-- info: 'Cleap.Tests.GeneratedTrace.shared_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shared_counts
/-- info: 'Cleap.Tests.GeneratedTrace.two_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_counts
/-- info: 'Cleap.Tests.GeneratedTrace.exchanged_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exchanged_refused

end Cleap.Tests.GeneratedTrace
