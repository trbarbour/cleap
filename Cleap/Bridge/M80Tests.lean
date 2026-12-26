import Cleap.Bridge.M51Tests
import Cleap.Bridge.M80Search

/-!
# Cleap.Bridge.M80Tests: facts that retire because of several others (step M80)

doc/TASK-LEAN-AFTER-754.md M80; doc/reports/REPORT-M80.md. The kernel runs the checks and the finder here. `scripts/m80` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Row Line Rule Src Derivation Holds)
open Cleap.Bridge.M34Tests (drifting nested)
open Cleap.Bridge.M80Support
open Cleap.Bridge.M80Search (Policy Limits)

namespace Cleap.Bridge.M80Tests

/-! ## Requests to retire -/

variable {n : Nat} {gs : List Con}

/-- What a client asks of a store, one thing after another. -/
inductive Act where
  /-- One more line, as an active fact. -/
  | learn (how : Rule)
  | retire (q : Request)
  | compact
  deriving Repr

/-- What stopped, with its number. -/
inductive Stopped where
  | refused (at_ : Nat) (why : Refusal)
  | noLine (at_ : Nat)
  | noArchive (at_ : Nat)
  deriving DecidableEq, Repr

def perform : Nat → List Act → Store n gs → Except Stopped (Store n gs)
  | _, [], s => .ok s
  | i, .learn how :: as, s => match s.learn how with
    | some s => perform (i + 1) as s
    | none => .error (.noLine i)
  | i, .retire q :: as, s => match s.retire q with
    | .ok s => perform (i + 1) as s
    | .error w => .error (.refused i w)
  | i, .compact :: as, s => match s.compact with
    | some c => perform (i + 1) as c.store
    | none => .error (.noArchive i)

/-- The active facts at the end, or what stopped. -/
def active : Except Stopped (Store n gs) → Except Stopped (List Named)
  | .ok s => .ok s.active
  | .error w => .error w

instance {α β : Type} [DecidableEq α] [DecidableEq β] : DecidableEq (Except α β)
  | .ok a, .ok b => if h : a = b then isTrue (congrArg _ h) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then isTrue (congrArg _ h) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ | .error _, .ok _ => isFalse nofun

/-- The guards of a system, in the order in which they are written. -/
def rows (rs : List Row) : List Con := rs.zipIdx.map fun (r, i) => ⟨i + 1, r.1, r.2⟩

/-- A guard under its name. -/
def g (i : Nat) (r : Row) : Named := (.row i, r)

/-! ## One fact because of two -/

/-- `x ≤ y`, `y ≤ z`, `x ≤ z`. -/
def order : List Con := rows [([1, -1, 0], 0), ([0, 1, -1], 0), ([1, 0, -1], 0)]
def ordered : Store 3 order := .initial order (by decide)
def xy : Named := g 0 ([1, -1, 0], 0)
def yz : Named := g 1 ([0, 1, -1], 0)
def xz : Named := g 2 ([1, 0, -1], 0)

/-- **`x ≤ z` retires because of the other two.** Neither alone implies it, so step M51 keeps it. -/
theorem two_reasons :
    active (perform 0 [.retire ⟨xz, 1, [(1, xy), (1, yz)]⟩] ordered) = .ok [xy, yz] ∧
    M30Bound.implied xz.2 xy.2 = false ∧ M30Bound.implied xz.2 yz.2 = false := by decide +kernel

/-- The other refusals: a wrong multiplier, a multiplier 0, one reason too few, and a fact that has retired already. -/
theorem refusals :
    active (perform 0 [.retire ⟨xz, 2, [(1, xy), (1, yz)]⟩] ordered) = .error (.refused 0 (.short ([2, 0, -2], 0) ([1, 0, -1], 0))) ∧
    active (perform 0 [.retire ⟨xz, 0, [(1, xy), (1, yz)]⟩] ordered) = .error (.refused 0 .zero) ∧
    active (perform 0 [.retire ⟨xz, 1, [(1, xy)]⟩] ordered) = .error (.refused 0 (.short ([1, 0, -1], 0) ([1, -1, 0], 0))) ∧
    active (perform 0 [.retire ⟨xz, 1, [(1, xy), (1, yz)]⟩, .retire ⟨xz, 1, [(1, xy), (1, yz)]⟩] ordered) = .error (.refused 1 .inactive) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Step M54's certificate for the same row is one here. -/
theorem from_m54 : covers 3 1 xz.2 ([1, 1].zip [xy, yz]) = true :=
  (ofDrop (act := [xy, yz, xz]) (d := ⟨2, 1, [1, 1]⟩) (f := xz) (by decide) rfl (by decide)).2.2

/-- **One with rounding isn't**: `x ≤ 0` from `2x ≤ 1`. -/
theorem rounded_out :
    M54Combine.why? true [([1], 0), ([2], -1)] ⟨0, 2, [1]⟩ = none ∧ covers 1 2 ([1], 0) [(1, g 1 ([2], -1))] = false := by decide +kernel

/-! ## Circles -/

/-- `x ≤ 3`, `2x ≤ 6` and `3x ≤ 9`: each implies the others. -/
def equals : List Con := rows [([1], -3), ([2], -6), ([3], -9)]
def equal : Store 1 equals := .initial equals (by decide)
def once : Named := g 0 ([1], -3)
def twice : Named := g 1 ([2], -6)
def thrice : Named := g 2 ([3], -9)

/-- **A circle of two is refused**, whichever goes first. The second reason names a fact that has retired, and what stands for that is the fact itself. -/
theorem two_circle :
    active (perform 0 [.retire ⟨twice, 1, [(2, once)]⟩, .retire ⟨once, 2, [(1, twice)]⟩] equal) = .error (.refused 1 (.circular 2 2)) ∧
    active (perform 0 [.retire ⟨once, 2, [(1, twice)]⟩, .retire ⟨twice, 1, [(2, once)]⟩] equal) = .error (.refused 1 (.circular 2 2)) := by decide +kernel

/-- **So is a circle of three**, and only its last step. -/
theorem three_circle :
    active (perform 0 [.retire ⟨twice, 3, [(2, thrice)]⟩, .retire ⟨thrice, 1, [(3, once)]⟩] equal) = .ok [once] ∧
    active (perform 0 [.retire ⟨twice, 3, [(2, thrice)]⟩, .retire ⟨thrice, 1, [(3, once)]⟩, .retire ⟨once, 2, [(1, twice)]⟩] equal) =
      .error (.refused 2 (.circular 2 2)) := by decide +kernel

/-- **What a circle would lose**: each certificate is right for the rows at the start, and without all three facts 4 would be a solution. -/
theorem circle_loses :
    covers 1 3 twice.2 [(2, thrice)] = true ∧ covers 1 1 thrice.2 [(3, once)] = true ∧ covers 1 2 once.2 [(1, twice)] = true ∧
    ¬ Holds 1 [4] once.2 := ⟨by decide, by decide, by decide, fun h => absurd h.2 (by decide)⟩

/-- `x ≤ 3`, `y ≤ 5`, `x + y ≤ 8` and `x + 2 ≤ y`. -/
def loop : List Con := rows [([1, 0], -3), ([0, 1], -5), ([1, 1], -8), ([1, -1], 2)]
def looped : Store 2 loop := .initial loop (by decide)

/-- **A fact may turn up in its own reason if it isn't needed there.** `x + y ≤ 8` retires because of `x ≤ 3` and `y ≤ 5`. Then `x ≤ 3` names it: twice `x ≤ 3` is
`x + y ≤ 8` and `x + 2 ≤ y`. One of the two is used up by what stands for `x + y ≤ 8`, and the other follows from `y ≤ 5` and `x + 2 ≤ y`. -/
theorem no_circle :
    active (perform 0 [.retire ⟨g 2 ([1, 1], -8), 1, [(1, g 0 ([1, 0], -3)), (1, g 1 ([0, 1], -5))]⟩,
      .retire ⟨g 0 ([1, 0], -3), 2, [(1, g 2 ([1, 1], -8)), (1, g 3 ([1, -1], 2))]⟩] looped) = .ok [g 1 ([0, 1], -5), g 3 ([1, -1], 2)] := by decide +kernel

/-! ## Names -/

/-- `2x ≤ 5`, `x ≤ 3` and `x + y ≤ 9`. -/
def halves : List Con := rows [([2, 0], -5), ([1, 0], -3), ([1, 1], -9)]
def halved : Store 2 halves := .initial halves (by decide)
def half : Rule := .div 2 (.row 0)

/-- **A premise can't be named before its evidence is saved.** The reason is right, and it is accepted as soon as the line is there. -/
theorem unsaved_premise :
    active (perform 0 [.retire ⟨g 1 ([1, 0], -3), 1, [(1, (.line 0, ([1, 0], -2)))]⟩] halved) = .error (.refused 0 (.unsaved (.line 0))) ∧
    active (perform 0 [.learn half, .retire ⟨g 1 ([1, 0], -3), 1, [(1, (.line 0, ([1, 0], -2)))]⟩] halved) =
      .ok [g 0 ([2, 0], -5), g 2 ([1, 1], -9), (.line 0, ([1, 0], -2))] := by decide +kernel

/-- `x + y ≤ 8` is learned, a sum, then `x ≤ 2`, and the sum retires. After the compaction the line 0 is `x ≤ 2`. -/
def renumbered : List Act :=
  [.learn (.sum [(1, .row 1), (1, .row 2)]), .learn half, .retire ⟨(.line 0, ([2, 1], -12)), 1, [(1, g 1 ([1, 0], -3)), (1, g 2 ([1, 1], -9))]⟩, .compact]

/-- **An old name is refused after a compaction**: the line 1 is gone, and the line 0 says something else. The new name is accepted. -/
theorem stale_names :
    active (perform 0 renumbered halved) = .ok [g 0 ([2, 0], -5), g 1 ([1, 0], -3), g 2 ([1, 1], -9), (.line 0, ([1, 0], -2))] ∧
    active (perform 0 (renumbered ++ [.retire ⟨g 1 ([1, 0], -3), 1, [(1, (.line 1, ([1, 0], -2)))]⟩]) halved) = .error (.refused 4 (.unsaved (.line 1))) ∧
    active (perform 0 (renumbered ++ [.retire ⟨g 1 ([1, 0], -3), 1, [(1, (.line 0, ([2, 1], -12)))]⟩]) halved) =
      .error (.refused 4 (.stale (.line 0) ([1, 0], -2))) ∧
    active (perform 0 (renumbered ++ [.retire ⟨g 1 ([1, 0], -3), 1, [(1, (.line 0, ([1, 0], -2)))]⟩]) halved) =
      .ok [g 0 ([2, 0], -5), g 2 ([1, 1], -9), (.line 0, ([1, 0], -2))] := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

instance : DecidableEq Parts := inferInstanceAs (DecidableEq (List (Nat × Src × Row)))

/-! ## A diamond -/

/-- `x ≤ 2e` and `y ≤ 2e` follow from `x + 2y ≤ 3e` and `2x + y ≤ 3e` together, and these from `x ≤ e` and `y ≤ e` together. Three such layers. -/
def layers : List Row :=
  [([1, 0], -8), ([0, 1], -8), ([1, 2], -12), ([2, 1], -12), ([1, 0], -4), ([0, 1], -4), ([1, 2], -6), ([2, 1], -6), ([1, 0], -2), ([0, 1], -2),
    ([1, 2], -3), ([2, 1], -3), ([1, 0], -1), ([0, 1], -1)]
def diamond : Store 2 (rows layers) := .initial (rows layers) (by decide)
def layer (i : Nat) : Named := g i (layers.getD i ([], 0))

/-- The facts of a layer retire because of the two of the next one. -/
def fall : List Act := (List.range 3).flatMap fun k =>
  let a := 4 * k
  [.retire ⟨layer a, 3, [(1, layer (a + 2)), (1, layer (a + 3))]⟩, .retire ⟨layer (a + 1), 3, [(1, layer (a + 2)), (1, layer (a + 3))]⟩,
    .retire ⟨layer (a + 2), 1, [(1, layer (a + 4)), (2, layer (a + 5))]⟩, .retire ⟨layer (a + 3), 1, [(2, layer (a + 4)), (1, layer (a + 5))]⟩]

/-- The certificates on the trail, the latest first. -/
def records : {act : List Named} → Trail n act → List (Named × Parts)
  | _, .start .. => []
  | _, .step t _ gone _ => gone.map (fun g => (g.fact, g.why.parts)) ++ records t

/-- How many parts the reason of a fact has, if each fact is replaced wherever it stands. -/
def written (s : Store n gs) (f : Named) : Nat :=
  let sizes := (records s.trail).foldl (init := ([] : List (Named × Nat))) fun known (f, ps) =>
    (f, (ps.map fun p => ((known.find? (·.1 = p.2)).map (·.2)).getD 1).sum) :: known
  ((sizes.find? (·.1 = f)).map (·.2)).getD 1

/-- The certificate of a fact over the active ones. -/
def expanded (s : Store n gs) (f : Named) : Option (Nat × Parts) :=
  if h : f ∈ s.trail.ever then let c := s.trail.expand f h; some (c.times, c.parts) else none

/-- **Shared facts are put together.** Written out, the reason of the first fact has 64 parts, twice as many with each layer. Its certificate has two. -/
theorem shared :
    active (perform 0 fall diamond) = .ok [layer 12, layer 13] ∧ (perform 0 fall diamond).toOption.map (written · (layer 0)) = some 64 ∧
    (perform 0 fall diamond).toOption.bind (expanded · (layer 0)) = some (1, [(4, layer 13), (4, layer 12)]) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## A proof without the fact's own line -/

/-- The proof of a fact on the original rows, from the archive after a compaction, and what it proves. -/
def again (s : Store n gs) (f : Named) : Option (Nat × Option Row) :=
  if h : f ∈ s.trail.ever then do
    let c ← s.compact
    let D ← (c.cert h).replay gs c.store.lines
    some (D.lines.length, proved n gs D)
  else none

/-- **The line of `2x + y ≤ 12` is gone after the compaction, and its certificate proves it again** on the original rows. -/
theorem proved_again :
    (perform 0 (renumbered.take 3) halved).toOption.bind (again · (.line 0, ([2, 1], -12))) = some (2, some ([2, 1], -12)) ∧
    (perform 0 (renumbered.take 3) halved).toOption.bind (fun s => (s.compact).map (·.store.lines.length)) = some 1 := by decide +kernel

/-- The same for a fact at the top of the diamond. -/
theorem diamond_again : (perform 0 fall diamond).toOption.bind (again · (layer 0)) = some (2, some ([1, 0], -8)) := by decide +kernel

/-! ## The finder -/

/-- What the finder says, and its active facts and archive at the end. -/
def after (policy : Policy) (facts n : Nat) (s : Guards) : M51Tests.Shown × Option (Nat × Nat) :=
  let r := M80Search.seek { policy, facts } .nil (query n s)
  (M51Tests.shown r.found, r.last.map fun r => (r.st.facts.length, r.st.lines.length))

/-- **With room for 5 facts, and for 4, only the new retirements find these exclusions.** -/
theorem gained :
    after .pairs 5 3 drifting = (.stopped .facts, some (5, 4)) ∧ after .joint 5 3 drifting = (.excluded 5, some (5, 10)) ∧ after .later 5 3 drifting = (.excluded 5, some (5, 8)) ∧
    after .pairs 4 2 nested = (.stopped .facts, some (4, 4)) ∧ after .joint 4 2 nested = (.excluded 7, some (4, 10)) := by decide +kernel

theorem drifting_excl : Excl .nil (query 3 drifting) := M80Search.seek_excl (lim := { facts := 5 }) (by decide +kernel)

/-- `P:28647` of step M41's requests. -/
def lost : Guards := [([-4, 2, 1], 8), ([1, -2, 3], 7), ([2, -1, -4], -2)]

/-- **The new retirements can also lose an answer**, although the active facts have the same solutions. With room for 6 facts step M51's finder has this point. -/
theorem point_lost :
    (after .pairs 6 3 lost).1 = .point [7, 9, 1] ∧ after .joint 6 3 lost = (.stopped .facts, some (5, 9)) ∧ (after .later 6 3 lost).1 = .point [7, 9, 1] := by decide +kernel

/-! ## In the search's own archive -/

/-- The state at the end for `drifting` with 5 facts. -/
def ended : Option (Store 3 (system (SumFibre.numIx .nil) 0 (query 3 drifting)).2) := (M80Search.seek { facts := 5 } .nil (query 3 drifting)).last.map (·.store)

/-- **A line that was never a fact can't be a reason.** The line 0 is the sum that the line 1 divides. -/
theorem never_fact :
    ended.bind (fun s => (s.lines[0]?).bind fun l => (s.active[0]?).map fun f => match s.retire ⟨f, 1, [(1, (.line 0, l.says))]⟩ with
      | .ok _ => none
      | .error w => some w) = some (some (.never (.line 0))) := by decide +kernel

/-- The facts that the trail names, and as many as there should be: the guards, and what step M51's count says was added. -/
def named (policy : Policy) (facts n : Nat) (s : Guards) : Option (Nat × Nat) :=
  (M80Search.seek { policy, facts } .nil (query n s)).last.map fun r => (r.trail.ever.length, s.length + r.st.added)

/-- **The trail names every fact that was ever active**, also those that came and went within one round. -/
theorem all_named :
    named .pairs 60 3 lost = some (18, 18) ∧ named .joint 60 3 lost = some (21, 21) ∧ named .joint 5 3 drifting = some (8, 8) ∧ named .joint 4 2 nested = some (8, 8) := by decide +kernel


/-- Each fact that retired there can be proved again on the original rows. The numbers are the lines of the proofs. -/
theorem ended_again :
    ended.map (fun s => (s.trail.ever.filter (· ∉ s.active)).map fun f => (again s f).map fun p : Nat × Option Row => (p.1, p.2.map (·.1) == some f.2.1)) =
      some [some (4, true), some (2, true), some (4, true)] := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M80Support.Cert.holds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Support.Cert.holds
/--
info: 'Cleap.Bridge.M80Support.Trail.expand' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Support.Trail.expand
/--
info: 'Cleap.Bridge.M80Support.Trail.same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Support.Trail.same
/--
info: 'Cleap.Bridge.M80Support.Store.retire_ok' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Support.Store.retire_ok
/--
info: 'Cleap.Bridge.M80Support.Store.retire_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Support.Store.retire_same
/--
info: 'Cleap.Bridge.M80Support.Store.holds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Support.Store.holds
/--
info: 'Cleap.Bridge.M80Support.Cert.rebuild_ok' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Support.Cert.rebuild_ok
/--
info: 'Cleap.Bridge.M80Support.proved_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Support.proved_sound
/--
info: 'Cleap.Bridge.M80Support.Compacted.same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Support.Compacted.same
/--
info: 'Cleap.Bridge.M80Support.Compacted.proof' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Support.Compacted.proof
/--
info: 'Cleap.Bridge.M80Support.ofDrop' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Support.ofDrop
/--
info: 'Cleap.Bridge.M80Search.round_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Search.round_same
/--
info: 'Cleap.Bridge.M80Search.Run.after_all' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Search.Run.after_all
/--
info: 'Cleap.Bridge.M80Search.loop_pairs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Search.loop_pairs
/--
info: 'Cleap.Bridge.M80Search.plain_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Search.plain_same
/--
info: 'Cleap.Bridge.M80Search.find_keeps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Search.find_keeps
/--
info: 'Cleap.Bridge.M80Search.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Search.seek_excl
/--
info: 'Cleap.Bridge.M80Search.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Search.seekValue_excl
/--
info: 'Cleap.Bridge.M80Search.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M80Search.seek_result

end Cleap.Bridge.M80Tests
