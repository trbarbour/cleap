import Cleap.Bridge.REP2Follows
import Cleap.Tests.GeneratedTrace

/-!
# Cleap.Tests.REP2Labels: one generated program, two labelled terms (step REP2, test T4)

doc/TASK-REP2.md, item 2 and T4. `gTwo` stays as it is, and only the term supplied to the checker changes: `relabelled`
is `p5` with its two labels exchanged. The translation doesn't read labels, so both are followed. This isn't
the mutant of step REP1 (`exchangedGen`), where the program changes and the term stays.
-/

namespace Cleap.Tests.REP2Labels

open Cleap.Trace Cleap.Tests.TraceCount Cleap.Tests.GeneratedTrace
open KicsLean (Answer Supply)

/-- `p5` with its labels exchanged. -/
def relabelled : Tm [] Bits := .pair (coin 2) (coin 1)

/-- The two have one translation. -/
example : program gen relabelled = program gen p5 := rfl

/-- **The same generated program follows both.** -/
theorem relabelled_follows (n : Nat) : Follows out (gTwo.L n Supply.root) relabelled n :=
  follows_of_eq relabelled n rfl
example (n : Nat) : Follows out (gTwo.L n Supply.root) p5 n := two_follows n

/-- Values, alternatives and counts agree. -/
example : traces relabelled 2 = traces p5 2 := rfl

/-- **The two sources begin at different places.** -/
example : events p5 [false, true] = [⟨1, false⟩, ⟨2, true⟩] := rfl
example : events relabelled [false, true] = [⟨2, false⟩, ⟨1, true⟩] := rfl

/-- That the labels differ from each other holds of both. -/
example : p5.labels = [1, 2] ∧ relabelled.labels = [2, 1] := ⟨rfl, rfl⟩
example : p5.labels.Nodup ∧ relabelled.labels.Nodup := by decide

/-- An answer of `gTwo`, for `(false, true)`. -/
def mixedAnswer : Answer Pairs := ⟨out.lit (false, true), [(.prog [1], dec true), (.prog [0], dec false)]⟩

theorem mixedAnswer_derives (n : Nat) : Derives out (gTwo.L n Supply.root) (false, true) mixedAnswer :=
  (two_iff n (false, true) _).mpr rfl

/-- **Only labels that are fixed apart tell them apart**: against `twoSites` the events of `p5` agree, and the
first event of `relabelled` is at another place. -/
theorem relabelled_places :
    mismatch ((events p5 [false, true]).map eventView) (demands twoSites mixedAnswer) = none ∧
    mismatch ((events relabelled [false, true]).map eventView) (demands twoSites mixedAnswer) =
      some (0, some 2, some 1) := by decide

/-- Against labels read off the supplied term itself, both agree: such a check says nothing. -/
theorem read_off :
    mismatch ((events p5 [false, true]).map eventView) (demands (placeOf p5) mixedAnswer) = none ∧
    mismatch ((events relabelled [false, true]).map eventView) (demands (placeOf relabelled) mixedAnswer) =
      none := by decide

/-- **The other way round**: the generated program with its places exchanged fails against `p5`, whose labels
stay (step REP1). -/
example (n : Nat) : ¬ Follows out (exchangedGen n Supply.root) p5 n := exchanged_refused n

/-! ## One named choice that runs twice

Its two runs have one label and two identities, so labels needn't be distinct. -/

example : (events twice [false, true]).map Event.site = [1, 1] := rfl
example : placeOf twice (.prog [0, 0]) = some 1 ∧ placeOf twice (.prog [0, 1]) = some 1 := by decide

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP2Labels.relabelled_follows' does not depend on any axioms -/
#guard_msgs in #print axioms relabelled_follows

end Cleap.Tests.REP2Labels
