import Cleap.Bridge.M12Client
import Cleap.Bridge.M13Client
import Cleap.Bridge.M15Client
import Cleap.Bridge.M17Both

/-!
# Cleap.Bridge.M17Tests: guard sums and value sums after the table (step M17)

doc/TASK-LEAN-AFTER-476.md, M17. The 100,000 requests are measured outside the library, by `scripts/m17` (`doc/reports/REPORT-M17.md`), and
three of its systems are replayed here with no multipliers supplied.
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M14Find (Budget Work Reply noFallback elimSharp)
open Cleap.Bridge.M15Sum (isOpen)
open Cleap.Bridge.M17Both
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.AbsCases (natCtx lets)
open Cleap.Bridge.M12Client Cleap.Bridge.M13Client Cleap.Bridge.M15Client
open Cleap.Source (Total Derives Env Tm Var)

namespace Cleap.Bridge.M17Tests

/-- What a test reads of a reply: the multipliers of the certificate, `true` where it excludes every value, and both stages. -/
def seen {Γ : Cleap.Source.Ctx} {a : Cleap.Source.Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Cleap.Source.Val a} (b : Both ρ e v) :
    Option (Bool × List Int) × Stage × Stage :=
  (match b.verdict with | .kept => none | .noResult c => some (true, c.multipliers) | .excluded c => some (false, c.multipliers), b.guards, b.value)

def seenAny {Γ : Cleap.Source.Ctx} {a : Cleap.Source.Ty} {ρ : Env Γ} {e : Tm Γ a} (b : BothAny ρ e) : Option (List Int) × Stage :=
  (match b.verdict with | .kept => none | .noResult c => some c.multipliers, b.guards)

/-- The table with every rule that the path reads, in two orders. -/
def freeLast : Table libXV.Root := ⟨[.inl .guardAtom, .inl .letFree, .inr .guardsClash, .inr .valueClash, .inl .freeN], by decide⟩
def freeFirst : Table libXV.Root := ⟨[.inl .freeN, .inl .guardAtom, .inl .letFree, .inr .guardsClash, .inr .valueClash], by decide⟩

/-! ## The third stage -/

/-- **`pinned` at 1**: the table is open, the guards have no sum, and with the equation there is one. -/
theorem pinned_one : [freeLast, freeFirst].map (fun t => seen (both advised t (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1))) =
    List.replicate 2 (some (false, [1, 1, 0, 2]), .asked .twoRows, .asked (.sum [1, 1, 0, 2] ⟨3, 8, 2⟩)) := by decide +kernel

/-- What it proves is about 1. -/
theorem pinned_not_one : ¬ Derives (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1) :=
  (both advised freeLast (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1)).verdict.excl (by decide +kernel) (Total.ofNat 1)

/-- **The same guards for any result**: open, and it stays open. `pinned` has the result 0, and the type of the reply has no place for the
exclusion of 1. -/
theorem pinned_any : seenAny (bothAny (elimSharp advised.guards) freeLast (Inp.env pinned.input) pinned.negQuery.body) =
    (none, .asked .twoRows) := by decide +kernel

/-- **A request with a result is never excluded**, whatever the two eliminations propose and whether or not the command knows the member. -/
theorem pinned_zero (G V : Cleap.Bridge.M14Find.Fallback) (tbl : Table libXV.Root) (listAll : Bool) (m : Option (List Nat)) :
    (bothWith G V tbl (Inp.env pinned.input) pinned.negQuery.body (.ofNat 0) listAll m).verdict = .kept :=
  both_of_derives (Total.ofNat 0) <| Reaches.derives (us := [0, 0, 0, 0]) <| by
    have hm : ((LineMember.source pinned.negQuery.body pinned.input (.ofNat 0)).map (·.unknowns)) = some [0, 0, 0, 0] := by decide +kernel
    obtain ⟨m, -, hu⟩ := Option.map_eq_some_iff.mp hm
    exact hu ▸ m.reach

/-- Without the member the elimination runs to its end and finds nothing; with it nothing is asked. -/
theorem pinned_zero_stages : [none, some [0, 0, 0, 0]].map
      (fun m => seen (both advised freeLast (Inp.env pinned.input) pinned.negQuery.body (.ofNat 0) false m)) =
    [(none, .asked .twoRows, .asked (.noSum 0 ⟨3, 8, 2⟩)), (none, .notAsked .answered, .notAsked .answered)] := by decide +kernel

/-- **An old exact miss reaches the third stage**: `chased` at 1, where the table's reply is "no rule applies". -/
theorem chased_one :
    (both advised chased.negTable (Inp.env chased.input) chased.negQuery.body (.ofNat 1)).old = .noRule ∧
    seen (both advised chased.negTable (Inp.env chased.input) chased.negQuery.body (.ofNat 1)) =
      (some (false, [1, 1, 0, 1]), .notAsked .off, .asked (.sum [1, 1, 0, 1] ⟨3, 7, 1⟩)) := by decide +kernel

/-! ## Rules that are off, an equation that isn't read -/

/-- **Without `valueClash` the third stage isn't asked**: `pinnedOff` has the guards of `pinned`. -/
theorem value_off : seen (both advised pinnedOff.negTable (Inp.env pinnedOff.input) pinnedOff.negQuery.body (.ofNat 1)) =
    (none, .asked .twoRows, .notAsked .off) := by decide +kernel

/-- **Without `freeN` the second stage isn't asked**, for a value or for any result: `gap` falls to a pair of guards, and its table lacks the rule. -/
theorem guards_off : seen (both advised gap.negTable (Inp.env gap.input) gap.negQuery.body (.ofNat 1)) =
      (none, .notAsked .off, .notAsked .off) ∧
    seenAny (bothAny (elimSharp advised.guards) gap.negTable (Inp.env gap.input) gap.negQuery.body) = (none, .notAsked .off) := by
  decide +kernel

/-- **The result `a + b` isn't read**, so the third stage has no equation and isn't asked. -/
theorem unread : seen (both advised pinnedSum.negTable (Inp.env pinnedSum.input) pinnedSum.negQuery.body (.ofNat 1)) =
    (none, .asked .twoRows, .notAsked .unread) := by decide +kernel

/-! ## The second stage -/

/-- **Three guards without a pair**: every value is excluded, and the third stage isn't asked. For any result it is the same certificate. -/
theorem round3_all : seen (both advised round3.negTable (Inp.env round3.input) round3.negQuery.body (.ofNat 5)) =
      (some (true, [1, 1, 1]), .asked (.sum [1, 1, 1] ⟨4, 7, 18⟩), .notAsked .closed) ∧
    seenAny (bothAny (elimSharp advised.guards) round3.negTable (Inp.env round3.input) round3.negQuery.body) =
      (some [1, 1, 1], .asked (.sum [1, 1, 1] ⟨4, 7, 18⟩)) := by decide +kernel

theorem round3_none : AbsRules.Excl (Inp.env round3.input) round3.negQuery.body :=
  (bothAny (elimSharp advised.guards) round3.negTable (Inp.env round3.input) round3.negQuery.body).verdict.excl (by decide +kernel)

/-- **An answer of the table ends the matter**: `pinnedCap` at 5, where the third stage would have a sum too, with its listing. -/
theorem old_answer :
    let b := both advised pinnedCap.negTable (Inp.env pinnedCap.input) pinnedCap.negQuery.body (.ofNat 5) true
    b.old = statusAt ValRule.libXVChecker pinnedCap.negTable (Inp.env pinnedCap.input) pinnedCap.negQuery.body (.ofNat 5) false true none ∧
    isOpen b.old = false ∧ seen b = (none, .notAsked .answered, .notAsked .answered) ∧
    (valueReply (elimSharp advised.value) (Inp.env pinnedCap.input) pinnedCap.negQuery.body (.ofNat 5)).vector.isSome = true :=
  ⟨both_status, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Limits -/

/-- **No budget**: both stages stop before they make anything, each names its limit, and the request stays open. -/
theorem zero_budget : seen (both ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ freeLast (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1)) =
      (none, .asked .twoRows, .asked (.stopped .rows none 8 ⟨0, 0, 0⟩)) ∧
    seenAny (bothAny (elimSharp ⟨0, 0, 0⟩) round3.negTable (Inp.env round3.input) round3.negQuery.body) =
      (none, .asked (.stopped .rows none 7 ⟨0, 0, 0⟩)) := by decide +kernel

/-- **Each limit of the third stage at its threshold.** -/
theorem thresholds :
    let at_ (b : Budget) := (seen (both ⟨advised.guards, b⟩ freeLast (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1))).2.2
    at_ ⟨8, 3, 2⟩ = .asked (.sum [1, 1, 0, 2] ⟨3, 8, 2⟩) ∧ at_ ⟨7, 3, 2⟩ = .asked (.stopped .rows none 8 ⟨0, 0, 0⟩) ∧
    at_ ⟨8, 2, 2⟩ = .asked (.stopped .combos (some 3) 3 ⟨2, 8, 2⟩) ∧ at_ ⟨8, 3, 1⟩ = .asked (.stopped .size (some 0) 2 ⟨2, 8, 1⟩) := by
  decide +kernel

/-- **The two budgets are apart**: a stop in the second stage doesn't keep the third from its turn. -/
theorem stop_then_sum : seen (bothWith noFallback (elimSharp advised.value) freeLast (Inp.env pinnedCap.input) pinnedCap.negQuery.body
      (.ofNat 1) false none) =
    (some (false, [0, 1, 1, 0, 2]), .asked (.stopped .combos none 0 ⟨0, 0, 0⟩), .asked (.sum [0, 1, 1, 0, 2] ⟨3, 9, 3⟩)) := by
  decide +kernel

/-! ## Three systems of the generated sets

The tables leave their requests open. Step M15 stopped before a sum for the first two, and took the multipliers of a longer run. Here the path finds
its own. -/

def unknown (j : Nat) : Var (natCtx 4 []) .nat := match j with
  | 0 => .here | 1 => .there .here | 2 => .there (.there .here) | _ => .there (.there (.there .here))

/-- Four unknowns, `Σ c · x + k ≤ 0` for each row, and the innermost unknown as the result. -/
def drawn (rows : List (List Int × Int)) : Tm [] .nat :=
  lets 4 (rows.foldr (fun (cs, k) e => .guard (.atom .le ((cs.zipIdx.filter (·.1 ≠ 0)).map fun (c, j) => (c, unknown j)) k) e) (.var .here))

def a12374 : Tm [] .nat := drawn [([2, -1, -1, -3], -9), ([-2, -3, 1, 2], 2), ([0, 2, -2, -3], -9), ([1, 2, 1, 1], -3), ([-2, -2, 1, -1], 6)]
def a18771 : Tm [] .nat :=
  drawn [([-3, 0, -3, -3], -6), ([-3, 1, -2, -3], -8), ([2, 2, -1, 0], -5), ([1, -1, 2, 2], 1), ([-3, -1, 0, -1], 4)]
def a2812 : Tm [] .nat :=
  drawn [([-3, -2, -1, -1], 5), ([1, 2, 2, 1], -8), ([2, 1, 1, 0], -4), ([2, 1, -1, -3], -1), ([-1, -1, 2, 2], 4)]

/-- **What step M15 couldn't find under its limit**: the guards have no sum, and with the equation there is one, at 0 for the first system and at
0 and 3 for the second. These are the eliminations of the two stages without the table before them. -/
theorem found_12374 : guardReply (elimSharp advised.guards) .nil a12374 = .noSum 0 ⟨89, 67, 3136⟩ ∧
    valueReply (elimSharp advised.value) .nil a12374 (.ofNat 0) = .sum [0, 0, 0, 4, 4, 4, 0] ⟨336, 291, 3136⟩ := by decide +kernel

theorem found_18771 : guardReply (elimSharp advised.guards) .nil a18771 = .noSum 0 ⟨113, 86, 2700⟩ ∧
    valueReply (elimSharp advised.value) .nil a18771 (.ofNat 0) = .sum [0, 0, 1296, 864, 1728, 1728, 0] ⟨449, 398, 2700⟩ ∧
    valueReply (elimSharp advised.value) .nil a18771 (.ofNat 3) = .sum [0, 0, 4, 2, 0, 0, 10] ⟨449, 398, 2700⟩ := by decide +kernel

theorem a12374_not_zero : ¬ Derives .nil a12374 (.ofNat 0) :=
  M15Sum.valueSumOk_excl (valueReply_ok (Q := elimSharp advised.value) (by decide +kernel) (by rw [found_12374.2]; rfl)) (Total.ofNat 0)

theorem a18771_not_zero : ¬ Derives .nil a18771 (.ofNat 0) :=
  M15Sum.valueSumOk_excl (valueReply_ok (Q := elimSharp advised.value) (by decide +kernel) (by rw [found_18771.2.1]; rfl)) (Total.ofNat 0)

theorem a18771_not_three : ¬ Derives .nil a18771 (.ofNat 3) :=
  M15Sum.valueSumOk_excl (valueReply_ok (Q := elimSharp advised.value) (by decide +kernel) (by rw [found_18771.2.2]; rfl)) (Total.ofNat 3)

/-- At 200, the limit of step M15's run, the third stage stops on both. -/
theorem stopped_at_200 : [valueReply (elimSharp ⟨200, 200, 10 ^ 9⟩) .nil a12374 (.ofNat 0),
      valueReply (elimSharp ⟨200, 200, 10 ^ 9⟩) .nil a18771 (.ofNat 0)].map (fun r => r matches .stopped ..) = [true, true] := by
  decide +kernel

/-- **Why the guards go first**: the guards of `A:2812` have a sum, which excludes every value; with the two rows of the equation beside them the
elimination stops at its limit. -/
theorem guards_first : guardReply (elimSharp advised.guards) .nil a2812 = .sum [0, 0, 2, 4, 6] ⟨161, 128, 780⟩ ∧
    (valueReply (elimSharp advised.value) .nil a2812 (.ofNat 0) matches .stopped .combos ..) = true := by decide +kernel

theorem a2812_none : AbsRules.Excl .nil a2812 :=
  (Cleap.Bridge.AbsCases.checkX_sound (guardReply_ok (Q := elimSharp advised.guards) (by rw [guards_first.1]; rfl))).excl

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M17Both.both_status' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M17Both.both_status
/--
info: 'Cleap.Bridge.M17Both.both_old' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M17Both.both_old
/--
info: 'Cleap.Bridge.M17Both.both_of_derives' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M17Both.both_of_derives
/--
info: 'Cleap.Bridge.M17Both.Verdict.excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M17Both.Verdict.excl
/--
info: 'Cleap.Bridge.M17Both.valueReply_ok' does not depend on any axioms
-/
#guard_msgs in
#print axioms M17Both.valueReply_ok
/--
info: 'Cleap.Bridge.M17Both.guards_answer' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M17Both.guards_answer
/--
info: 'Cleap.Bridge.M17Both.bothAny_status' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M17Both.bothAny_status
/--
info: 'Cleap.Bridge.M17Both.bothAny_old' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M17Both.bothAny_old
/--
info: 'Cleap.Bridge.M17Both.AnyVerdict.excl' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M17Both.AnyVerdict.excl
/--
info: 'Cleap.Bridge.M17Tests.a18771_not_three' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M17Tests.a18771_not_three
/--
info: 'Cleap.Bridge.M17Tests.a2812_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M17Tests.a2812_none

end Cleap.Bridge.M17Tests
