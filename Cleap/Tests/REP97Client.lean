import Cleap.Bridge.REP97Move
import Cleap.Tests.REP76Queries
import Cleap.Tests.REP77Client

/-!
# Cleap.Tests.REP97Client: typed counts at another place (step REP97)

doc/TASK-LEAN-AFTER-976.md, "REP97"; `Cleap/Bridge/REP97Move.lean`; doc/reports/REPORT-REP97.md. The sources are those of
`Cleap/Tests/REP77Client.lean`, and this module imports them.

1. The same counts, flags, nodes and costs at three places. The empty path changes nothing.
2. **The controls**: a name left over from the root, an unrelated unknown with a moved name, and a move that isn't injective. The
   client of step REP69 calls wrong numbers exact each time.
3. The guard's name, which only fits the root, and a generated query that starts at another place.
-/

namespace Cleap.Tests.REP97Client

open Cleap.REP31 (bit)
open Cleap.REP51 Cleap.REP59 Cleap.REP69 Cleap.REP77 Cleap.REP97
open Cleap.Tests.REP51Nested Cleap.Tests.REP59Nested
open Cleap.Tests.REP77Client hiding Said
open KicsLean (searchAt Supply)

/-- Everything that a client says but the names. -/
structure Said where
  /-- The raw flags. -/
  fuel : Bool
  cut : Bool
  exact : Bool
  /-- The counts of `true` and `false`. -/
  counts : Nat × Nat
  /-- The nodes, the weighed paths, and the looks into them. -/
  cost : Nat × Nat × Nat
  deriving DecidableEq

def all (c : Count) : Said :=
  ⟨c.reply.flags.narrowingCut, c.reply.flags.budgetCut, c.exact, (c.low true, c.low false), (c.reply.nodes, c.sizes, c.looks)⟩

/-- What the client for a place says of the text's own world there. -/
def saysAt {Γ : Ctx} (p : Src Γ none) (s : Supply) (budget : Nat) : Option Said :=
  match countedAt p s (worldAt s Γ) budget with
  | .ok c => some (all c)
  | .error _ => none
def faultAt {Γ : Ctx} (p : Src Γ none) (s : Supply) (W : World) : Option Fault :=
  match countedAt p s W 60 with
  | .ok _ => none
  | .error e => some e
/-- What the client of step REP69 says in a world that it is given: `exact` and the counts. -/
def believesAt {Γ : Ctx} (p : Src Γ none) (s : Supply) (W : World) : Bool × Nat × Nat :=
  let c := count W bit (p.programAt s) 0 60
  (c.exact, c.low true, c.low false)

/-! ## Three places -/

/-- The world of `belowS` at the place `[3, 1]`. -/
theorem moved_world : worldAt [3, 1] [opt empty, outer] = [([0, 3, 1], opt empty), ([1, 3, 1], outer)] := rfl

/-- **By computation**, for four sources, a small and a large budget: an empty type, a sibling with values after a cut, an
equality, and an arm that is never reached. -/
theorem places : ∀ s ∈ [[], [1], [3, 1]], saysAt belowS s 60 = some ⟨false, true, true, (6, 0), (2, 3, 7)⟩ ∧
    saysAt siblingS s 2 = some ⟨false, true, false, (1, 0), (2, 4, 6)⟩ ∧
    saysAt equalS s 60 = some ⟨false, false, true, (5, 5), (4, 4, 10)⟩ ∧
    saysAt againS s 60 = some ⟨false, false, true, (5, 1), (5, 5, 10)⟩ := by decide +kernel

/-- **The empty path changes nothing**: the world, the term, and the client. -/
theorem nothing_moves (Γ : Ctx) : worldAt [] Γ = world 0 Γ := by
  unfold worldAt mvW
  rw [behind_nil]; exact List.map_id (world 0 Γ)

/-- **By the theorem, at every place and budget**, whatever list is accepted: an exact count is 6 and 0. -/
theorem below_everywhere (s : Supply) {W : World} {budget : Nat} {c : Count} (h : countedAt belowS s W budget = .ok c)
    (he : c.exact = true) (v : Bool) : c.low v = if v then 6 else 0 :=
  (countedAt_exact belowS s h he v).trans (source_counts.2.1 v)

/-! ## The controls -/

/-- **A name left over from the root.** The world of the root for the term at `[1]`, then the moved name with the root's one
beside it. Right are 5 and 1. All are called exact, and refused by the check. -/
theorem stale_root : believesAt oneS [1] (world 0 [outer]) = (true, 12, 6) ∧
    believesAt oneS [1] (worldAt [1] [outer] ++ world 0 [outer]) = (true, 30, 6) ∧
    faultAt oneS [1] (world 0 [outer]) = some (.missing [0, 1] outer) ∧
    faultAt oneS [1] (worldAt [1] [outer] ++ world 0 [outer]) = some (.extra [0] outer) := by decide +kernel

/-- **By the theorem**, any world with a name that doesn't end in `[1]` is refused, at every budget. -/
theorem stale_always (W : World) (h : ([0], outer) ∈ W) (budget : Nat) : ∃ e, countedAt oneS [1] W budget = .error e :=
  stale_refused oneS [1] (fun p hp => by
    have := congrArg List.length hp
    rw [show (behind [1] p).length = p.length + 1 from List.length_append] at this
    cases p with
    | nil => cases hp
    | cons => cases this) h budget

/-- An unknown of another query that is called `[0, 1]`, and one that is called `[1, 7]`. -/
def colliding : World := [([0, 1], two)]
def apart : World := [([1, 7], two)]

/-- **An unrelated unknown with a moved name.** At the root the two stand side by side, and each count is multiplied by its
five values. Moved to `[1]` they have one name, in either order the counts are wrong, and they are called exact. -/
theorem collision : ((world 0 [outer] ++ colliding).map Prod.fst).Nodup ∧
    believesAt oneS [] (world 0 [outer] ++ colliding) = (true, 25, 5) ∧
    ¬ ((worldAt [1] [outer] ++ colliding).map Prod.fst).Nodup ∧
    believesAt oneS [1] (worldAt [1] [outer] ++ colliding) = (true, 9, 2) ∧
    believesAt oneS [1] (colliding ++ worldAt [1] [outer]) = (true, 9, 2) ∧
    faultAt oneS [1] (worldAt [1] [outer] ++ colliding) = some (.extra [0, 1] two) := by decide +kernel

/-- An unrelated unknown with another path does no harm. -/
theorem no_collision : ((worldAt [1] [outer] ++ apart).map Prod.fst).Nodup ∧
    believesAt oneS [1] (worldAt [1] [outer] ++ apart) = (true, 25, 5) := by decide +kernel

/-- Whether two bits differ. -/
def differS : Src [bitTy, bitTy] none :=
  onBit .z (onBit (.s .z) (.ret false) (.ret true)) (onBit (.s .z) (.ret true) (.ret false))

/-- **A move that isn't injective** gives both unknowns one name, and a bit never differs from itself. So `count_mv` needs its
premise. -/
theorem not_injective : believes differS (world 0 [bitTy, bitTy]) 60 = (true, 2, 2) ∧
    (let c := count (mvW (fun _ => [0]) (world 0 [bitTy, bitTy])) bit (fun _ _ => mvL (fun _ => [0]) differS.term) 0 60;
      (c.exact, c.low true, c.low false)) = (true, 0, 2) := by decide +kernel

/-! ## The root in the language, and in the search -/

def guardName : Ref → Option KicsLean.ID
  | .guard g _ _ => some g
  | _ => none

/-- `x =:= y`. -/
def sameS : Src [bitTy, bitTy] none := .same .z (.s .z) (.ret true)

/-- **`Src.lift` calls the guard by the root**, also if the unknowns are elsewhere. So the text at the moved places isn't the
moved term. Every probe gives the same, by `lift_probe`. -/
theorem guard_name : guardName (sameS.lift fun x => mv (behind [1]) (top 0 x)) = some (.prog []) ∧
    guardName (sameS.termAt [1]) = some (.prog [1]) ∧
    ∀ D, KicsLean.Bool.L.probe D (sameS.termAt [1]) = KicsLean.Bool.L.probe D (sameS.lift fun x => mv (behind [1]) (top 0 x)) :=
  ⟨rfl, rfl, lift_probe sameS (top 0)⟩

/-- A generated query of step REP76, started at the place `s`. The client always starts a program at the root, so this one drops
the place that it gets. -/
def startedAt (s : Supply) : KicsLean.Program Ref := fun n _ => (Cleap.Tests.REP76Queries.twoDraws.L n s).toRef

/-- **The generator's names move in the same way.** The query has two bits, and 1 and 3 are right. In the world for its place the
client finds them. In the world of the root it says 4 and 8, and calls them exact. This is a computation at one fuel. -/
theorem generated : (∀ s ∈ [[], [1], [3, 1]], all (count (worldAt s [bitTy, bitTy]) bit (startedAt s) 1 60) =
      ⟨false, false, true, (1, 3), (5, 5, 10)⟩) ∧
    all (count (world 0 [bitTy, bitTy]) bit (startedAt [1]) 1 60) = ⟨false, false, true, (4, 8), (5, 5, 10)⟩ := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP97.count_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_mv
/-- info: 'Cleap.REP97.countedAt_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms countedAt_exact
/-- info: 'Cleap.REP97.stale_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stale_refused
/-- info: 'Cleap.REP97.lift_probe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lift_probe
/-- info: 'Cleap.REP97.places_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms places_apart

end Cleap.Tests.REP97Client
