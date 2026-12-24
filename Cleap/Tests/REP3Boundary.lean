import Cleap.Bridge.REP3Demand
import Cleap.Tests.TraceCount

/-!
# Cleap.Tests.REP3Boundary: equal whole pairs, different projections (step REP3, part 1)

doc/TASK-REP3.md, part 1. `A` is `(coin, c)` and `B` is `(a, c) <|> (b, c)`. Asked for the whole pair they agree at
every map: demands, answers, decisions and the source's events. Asked for the second field, `A` has it at once and
`B` has to choose. So no rule takes agreement on whole pairs to agreement on a field (`no_congruence`,
`no_count_congruence`).

The second section has two pairs that agree on the whole, on `p.1` and on `p.2`, and that a consumer of the
constructor tells apart. The third repeats the first with generated programs.
-/

namespace Cleap.Tests.REP3Boundary

open Cleap.Trace Cleap.Trace.Demand Cleap.Tests.TraceCount
open KicsLean (Answer DecisionMap HasDerivation ID Normalize Probe Supply searchAt)

/-! ## The two terms -/

/-- `(a <|> b, c)`: the pair contains the choice. -/
def A (a b c : Bool) : Tm [] Bits := .pair (.choice 1 (.lit a) (.lit b)) (.lit c)

/-- `(a, c) <|> (b, c)`: the choice contains the pair. -/
def B (a b c : Bool) : Tm [] Bits := .choice 1 (.pair (.lit a) (.lit c)) (.pair (.lit b) (.lit c))

/-- The decision for the first or the second alternative of the one choice. -/
def at1 (k : Bool) : DecisionMap := [(.prog [0], KicsLean.Decision.ctor (if k then 1 else 0) 0)]

/-- **The whole pairs ask the same and end the same, at every map**, whatever the three bits are. -/
theorem whole_agrees (a b c : Bool) (n : Nat) (D : DecisionMap) :
    Normalize.probe D (target (A a b c) n) = Normalize.probe D (target (B a b c) n) := by
  refine (congrArg (fun q => Probe.seq2 KicsLean.Pair.L.mk q _)
    (follow_refBit.choice D (.prog [0]) [0, 0] _)).trans ?_
  refine Eq.trans ?_ (follow_refPair.choice D (.prog [0]) [0, 0] _).symm
  rw [seq2_eq_andThen, andThen_askChoice]
  exact askChoice_congr fun
    | 0 => by cases a <;> cases c <;> rfl
    | 1 => by cases b <;> cases c <;> rfl
    | _ + 2 => rfl

theorem stepsWith_eq {α : Type} [Normalize α] {t t' : α} (h : ∀ D, Normalize.probe D t = Normalize.probe D t') :
    StepsWith Eq t t' := fun _ D _ => by
  rw [h D]
  cases Normalize.probe D t' <;> constructor
  rfl

theorem whole_steps (a b c : Bool) (n : Nat) : StepsWith Eq (target (A a b c) n) (target (B a b c) n) :=
  stepsWith_eq (whole_agrees a b c n)

/-- At the root both ask for the choice, and at each child both have the pair. -/
theorem at_root (n : Nat) : Normalize.probe [] (target (A false true false) n) = .need (.prog [0]) [0, 0] ∧
    Normalize.probe [] (target (B false true false) n) = .need (.prog [0]) [0, 0] := ⟨rfl, rfl⟩
theorem at_child (n : Nat) (k : Bool) :
    Normalize.probe (at1 k) (target (A false true false) n) = .value (emb Bits (k, false)) ∧
    Normalize.probe (at1 k) (target (B false true false) n) = .value (emb Bits (k, false)) := by
  have hB : Normalize.probe (at1 k) (target (B false true false) n) = .value (emb Bits (k, false)) := by
    cases k <;> exact (follow_refPair.choice _ (.prog [0]) [0, 0] _).trans rfl
  exact ⟨(whole_agrees false true false n _).trans hB, hB⟩

/-- The maps that the search reaches: the root, a child for each alternative, and no more. -/
theorem reached (n : Nat) : KicsLean.levels (target (A false true false) n) 0 = [[]] ∧
    KicsLean.levels (target (A false true false) n) 1 = [at1 false, at1 true] ∧
    KicsLean.levels (target (A false true false) n) 2 = [] := by
  refine ⟨rfl, rfl, ?_⟩
  show KicsLean.children _ (Normalize.probe (at1 false) (target (A false true false) n)) ++
    (KicsLean.children _ (Normalize.probe (at1 true) (target (A false true false) n)) ++ []) = []
  rw [(at_child n false).1, (at_child n true).1]
  rfl

/-- **Whole answers are equal, with their decision maps.** -/
theorem whole_answers (a b c : Bool) (n : Nat) (x : Answer (Cleap.Trace.L Bits)) :
    HasDerivation (target (A a b c) n) x ↔ HasDerivation (target (B a b c) n) x := by
  constructor
  · intro h
    obtain ⟨_, rfl, h⟩ := (whole_steps a b c n).derivation (x := x.value) (D := x.map) h
    exact h
  · intro h
    obtain ⟨_, rfl, h⟩ := (whole_steps a b c n).derivation_back (y := x.value) (D := x.map) h
    exact h

/-- **So are the source's traces and events**: the choice is at place 1 in both. The labels are written here. -/
theorem whole_traces (a b c : Bool) : traces (A a b c) 1 = some [([false], (a, c)), ([true], (b, c))] ∧
    traces (B a b c) 1 = some [([false], (a, c)), ([true], (b, c))] := by
  cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl⟩
theorem whole_events (a b c k : Bool) : events (A a b c) [k] = [⟨1, k⟩] ∧ events (B a b c) [k] = [⟨1, k⟩] := by
  cases a <;> cases b <;> cases c <;> cases k <;> exact ⟨rfl, rfl⟩

/-! ## The second field -/

/-- **`A`'s second field is there with no event, and `B`'s is there twice**, once for each alternative. -/
theorem snd_traces (a b c : Bool) : traces (.snd (A a b c)) 1 = some [([], c)] ∧
    traces (.snd (B a b c)) 1 = some [([false], c), ([true], c)] := by
  cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl⟩

/-- **These are all the traces**: valid ones, and no other. -/
theorem sndA_valid (a b c : Bool) (v : Bool) (ks : List Bool) : Valid (.snd (A a b c)) v ks ↔ ks = [] ∧ v = c := by
  refine (traces_mem (snd_traces a b c).1 (ks, v)).symm.trans (List.mem_singleton.trans ?_)
  exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h, h'⟩ => by rw [h, h']; rfl⟩
theorem sndB_valid (a b c : Bool) (v : Bool) (ks : List Bool) :
    Valid (.snd (B a b c)) v ks ↔ (ks = [false] ∨ ks = [true]) ∧ v = c := by
  refine (traces_mem (snd_traces a b c).2 (ks, v)).symm.trans ?_
  constructor
  · intro h
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨.inl rfl, rfl⟩
    · cases List.mem_singleton.mp h; exact ⟨.inr rfl, rfl⟩
  · rintro ⟨rfl | rfl, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self

theorem snd_events (k : Bool) : events (.snd (A false true false)) [] = [] ∧
    events (.snd (B false true false)) [k] = [⟨1, k⟩] := by cases k <;> exact ⟨rfl, rfl⟩

/-- The two projections aren't in step, at any level and for any relation of their values: they differ at the root. -/
theorem snd_differs (a b c : Bool) (n : Nat) (R : Cleap.Trace.L Bit → Cleap.Trace.L Bit → Prop) :
    ¬ StepsWith R (target (.snd (A a b c)) n) (target (.snd (B a b c)) n) := fun h => by
  have h := h 0 [] List.mem_cons_self
  cases n <;> cases c <;> exact nomatch h

/-- **The congruence that is refuted**: two closed terms whose whole pairs ask the same and end with equal values at
every map that is reached, at every level, have second fields that do. -/
theorem no_congruence : ¬ ∀ e e' : Tm [] Bits, (∀ n, StepsWith Eq (target e n) (target e' n)) →
    ∀ n, StepsWith Eq (target (.snd e) n) (target (.snd e') n) := fun h =>
  snd_differs false true false 0 Eq (h _ _ (whole_steps false true false) 0)

/-- **And in the source, for counts**: not even with equal traces and equal events of the whole pairs. -/
theorem no_count_congruence : ¬ ∀ e e' : Tm [] Bits,
    (∀ n, StepsWith Eq (target e n) (target e' n)) → traces e 1 = traces e' 1 →
      (∀ k, events e [k] = events e' [k]) → ∀ v, howMany (.snd e) 1 v = howMany (.snd e') 1 v := fun h =>
  absurd (h (A false true false) (B false true false) (whole_steps false true false)
    ((whole_traces _ _ _).1.trans (whole_traces _ _ _).2.symm)
    (fun k => (whole_events _ _ _ k).1.trans (whole_events _ _ _ k).2.symm) false) (by decide)

/-- The premise of the rule (`Exposes`) isn't met: at the root one constructor is there and the other isn't. -/
theorem not_exposed (n : Nat) (Q) : ¬ InStep Q (exposeRef [] (target (A false true false) n : KicsLean.Pair.L _ _))
    (exposeRef [] (target (B false true false) n : KicsLean.Pair.L _ _)) := fun h => nomatch h

/-! ### A field that isn't read, and that fails or is cut

The language has neither, so these are target terms. Here even the set of values changes. -/

section Undefined
open KicsLean (Pair.L)
abbrev PairsRef := KicsLean.Pair.L KicsLean.Bool.L KicsLean.Bool.L

theorem unread_fail (n : Nat) (D : DecisionMap) (b : KicsLean.Bool.L) :
    Normalize.probe D (.mk .fail b : PairsRef) = Normalize.probe D (.fail : PairsRef) ∧
    sndL n (.mk .fail b : PairsRef) = b ∧ sndL n (.fail : PairsRef) = .fail := by
  cases n <;> exact ⟨rfl, rfl, rfl⟩
theorem unread_cut (n : Nat) (D : DecisionMap) (b : KicsLean.Bool.L) :
    Normalize.probe D (.mk .cut b : PairsRef) = Normalize.probe D (.cut : PairsRef) ∧
    sndL n (.mk .cut b : PairsRef) = b ∧ sndL n (.cut : PairsRef) = .cut := by
  cases n <;> exact ⟨rfl, rfl, rfl⟩

end Undefined

/-! ## The whole pair and both projections aren't enough either

`let x := coin; (x, x)` and `(false, false) <|> (true, true)`. -/

/-- The two diagonal pairs, chosen as a whole. -/
def diagonal : Tm [] Bits := .choice 1 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit true))

theorem diagonal_agrees (n : Nat) (D : DecisionMap) :
    Normalize.probe D (target p4 n) = Normalize.probe D (target diagonal n) ∧
    Normalize.probe D (target (.fst p4) n) = Normalize.probe D (target (.fst diagonal) n) ∧
    Normalize.probe D (target (.snd p4) n) = Normalize.probe D (target (.snd diagonal) n) := by
  have bit := follow_refBit.choice D (.prog [0]) [0, 0]
  refine ⟨?_, ?_, ?_⟩
  · refine (congr (congrArg (Probe.seq2 KicsLean.Pair.L.mk) (bit _)) (bit _)).trans ?_
    refine Eq.trans ?_ (follow_refPair.choice D (.prog [0]) [0, 0] _).symm
    rw [seq2_askChoice]
    exact askChoice_congr fun
      | 0 | 1 | _ + 2 => rfl
  · cases n <;>
    · refine (bit _).trans (Eq.trans ?_ (bit _).symm)
      exact askChoice_congr fun
        | 0 | 1 | _ + 2 => rfl
  · cases n <;>
    · refine (bit _).trans (Eq.trans ?_ (bit _).symm)
      exact askChoice_congr fun
        | 0 | 1 | _ + 2 => rfl

/-- **The consumer of the constructor tells them apart**: one has it at once, the other asks for the choice. -/
theorem diagonal_seen (n : Nat) :
    Normalize.probe [] (seenRef (target p4 n : KicsLean.Pair.L _ _)) = .value .false ∧
    Normalize.probe [] (seenRef (target diagonal n : KicsLean.Pair.L _ _)) = .need (.prog [0]) [0, 0] := ⟨rfl, rfl⟩

/-! ## The generated programs

All are closed queries at the root supply. `sndInside` and `sndOutside` are written with `p.2`, which becomes the
owner's open projection `Prod.L.sndO`: it has no level. `matchInside` and `matchOutside` are written with `match`,
for which the generator writes a function of its own (`matchOutside.M1.L`) that takes the level. -/

@[logic] def qInside : Bool × Bool := (false <|> true, false)
@[logic] def qOutside : Bool × Bool := (false, false) <|> (true, false)
@[logic] def sndInside : Bool := let p := (false <|> true, false); p.2
@[logic] def sndOutside : Bool := let p := (false, false) <|> (true, false); p.2
@[logic] def matchInside : Bool := match (false <|> true, false) with | (_, b) => b
@[logic] def matchOutside : Bool := match (false, false) <|> (true, false) with | (_, b) => b
@[logic] def seenShared : Bool := let x := (false <|> true); match (x, x) with | (_, _) => false
@[logic] def seenDiagonal : Bool := match (false, false) <|> (true, true) with | (_, _) => false

/-- The lifted type of the pairs. -/
abbrev Pairs : Type := Prod.L _root_.Bool.L _root_.Bool.L

/-- What the generator wrote for the two pairs. -/
abbrev inside : Pairs := .mk (Cleap.choice2 (.prog [0]) (fun _ => .false) fun _ => .true) .false
abbrev outside : Pairs := Cleap.choice2 (.prog [0]) (fun _ => .mk .false .false) fun _ => .mk .true .false

example (n : Nat) : qInside.L n Supply.root = inside := rfl
example (n : Nat) : qOutside.L n Supply.root = outside := rfl
example (n : Nat) : sndInside.L n Supply.root = Prod.L.sndO inside := rfl
example (n : Nat) : sndOutside.L n Supply.root = Prod.L.sndO outside := rfl
example (n : Nat) : matchInside.L n Supply.root = matchInside.M1.L n (fun b => b) inside := rfl
example (n : Nat) : matchOutside.L n Supply.root = matchOutside.M1.L n (fun b => b) outside := rfl

/-- What a round shows: each answer as a bit, with its decisions as identity and alternative; and its flags. -/
def shown (r : KicsLean.Result _root_.Bool.L) : List (Option Bool × List (ID × Bool)) × KicsLean.Flags :=
  (r.answers.map fun x => (Outputs.bit.read x.value, x.map.map fun d => (d.1, altsOf [d] == [true])), r.flags)

def once : List (Option Bool × List (ID × Bool)) × KicsLean.Flags := ([(some false, [])], KicsLean.Flags.none)
def bothAlts : List (Option Bool × List (ID × Bool)) × KicsLean.Flags :=
  ([(some false, [(.prog [0], false)]), (some false, [(.prog [0], true)])], KicsLean.Flags.none)

/-- **Computed**, with ten nodes, at the levels 0, 1 and 2: `false` once with no decision, and twice with different
alternatives. No flag is set. The statement for every level is in `Cleap/Tests/REP3Projection.lean`. -/
theorem computed : ∀ n, n < 3 →
    shown (searchAt sndInside.L n 10) = once ∧ shown (searchAt matchInside.L n 10) = once ∧
    shown (searchAt sndOutside.L n 10) = bothAlts ∧ shown (searchAt matchOutside.L n 10) = bothAlts
  | 0, _ => ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 1, _ => ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 2, _ => ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The same for a pair: its value, the alternatives in order, and the flags. -/
def shownPair (r : KicsLean.Result Pairs) : List (Option (Bool × Bool) × List Bool) × KicsLean.Flags :=
  (r.answers.map fun x => ((Outputs.pair .bit .bit).read x.value, altsOf x.map), r.flags)
def wholePairs : List (Option (Bool × Bool) × List Bool) × KicsLean.Flags :=
  ([(some (false, false), [false]), (some (true, false), [true])], KicsLean.Flags.none)

/-- The two whole pairs, computed at the same levels: equal answers, decisions and flags. -/
theorem computed_whole : ∀ n, n < 3 →
    shownPair (searchAt qInside.L n 10) = wholePairs ∧ shownPair (searchAt qOutside.L n 10) = wholePairs
  | 0, _ => ⟨by decide +kernel, by decide +kernel⟩
  | 1, _ => ⟨by decide +kernel, by decide +kernel⟩
  | 2, _ => ⟨by decide +kernel, by decide +kernel⟩

/-- The consumer of the constructor, generated: once for the shared bit, twice for the choice of diagonal pairs. -/
theorem computed_seen : ∀ n, n < 3 →
    shown (searchAt seenShared.L n 10) = once ∧ shown (searchAt seenDiagonal.L n 10) = bothAlts
  | 0, _ => ⟨by decide +kernel, by decide +kernel⟩
  | 1, _ => ⟨by decide +kernel, by decide +kernel⟩
  | 2, _ => ⟨by decide +kernel, by decide +kernel⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP3Boundary.no_congruence' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms no_congruence
/-- info: 'Cleap.Tests.REP3Boundary.no_count_congruence' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms no_count_congruence
/-- info: 'Cleap.Tests.REP3Boundary.sndB_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sndB_valid

end Cleap.Tests.REP3Boundary
