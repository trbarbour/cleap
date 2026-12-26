import Cleap.Bridge.REP36Budget
import Cleap.Tests.REP31Links

/-!
# Cleap.Tests.REP36Nodes: the node budget of a source program against the nodes that the search visits (step REP36)

doc/TASK-LEAN-AFTER-654.md, "REP36"; `Cleap/Bridge/REP36Budget.lean`; doc/reports/REPORT-REP36.md.

1. Programs that need exactly the bound: with one node less the run is cut.
2. Failed work, and many paths with one result: few answers don't mean few nodes.
3. Where the bound is too large: refused guards, a draw that nobody reads, and alternatives behind a match.
4. Six generated queries never need more than seven nodes, at any fuel.
-/

namespace Cleap.Tests.REP36Nodes

open Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP36
open Cleap.Tests.REP28Guards Cleap.Tests.REP31Links
open KicsLean (searchAt Supply)

/-- The bound, the nodes that the runtime visits with that budget, and the answers that it finds. -/
def seen (p : Src 0) : Nat × Nat × Nat :=
  let r := searchAt p.run 1 (nodes p)
  (nodes p, r.nodes, r.answers.length)

def cutAt (p : Src 0) (budget : Nat) : Bool := (searchAt p.run 1 budget).flags.budgetCut

def coin {Γ : Nat} (k : Nat) : Src Γ := .or k ff tt
/-- `a` and `b` differ. -/
def diff {Γ : Nat} (a b : Src Γ) : Src Γ := .test a (.test b ff tt) (.test b tt ff)

/-! ## Exact cases -/

/-- `let x := (false <|> true <|> true); let y := free; x differs from y`. The larger draw is asked first. -/
def down : Src 0 := .bind (.pick 0 false [true, true]) (.bind (.free 1) (diff (.var 1) (.var 0)))
/-- `let x := (false <|> true); x differs from x`: one draw, read twice. -/
def shared : Src 0 := .bind (coin 0) (diff (.var 0) (.var 0))

/-- **Tight, and one node short.** A literal, one shared draw, two unknown bits, and a draw of three before a bit: the search
visits exactly the bound, and with one node less it is cut. -/
theorem tight : seen (.lit true) = (1, 1, 1) ∧ seen shared = (3, 3, 2) ∧ seen (bits2 differ) = (7, 7, 4) ∧
    seen down = (10, 10, 6) ∧ cutAt (.lit true) 0 = true ∧ cutAt shared 2 = true ∧ cutAt (bits2 differ) 6 = true ∧
    cutAt down 9 = true := by decide +kernel

/-- **So the count of two unknown bits needs no premise about the run**, at every fuel from one on. -/
theorem two_count (n : Nat) (v : Bool) : (bits2 differ).ways v = shares ((bits2 differ).world .top)
    (occurrences REP31.bit v (searchAt (bits2 differ).run (n + 1) 7).answers) :=
  count_nodes (p := bits2 differ) (by decide) (by decide) n (by decide +kernel) v

/-- `down` with the smaller draw first: 9 nodes. **The order matters**, and the bound takes the worst one, 10. -/
def up : Src 0 := .bind (.pick 0 false [true, true]) (.bind (.free 1) (diff (.var 0) (.var 1)))

theorem order : seen up = (10, 9, 6) ∧ full [2, 3] = 9 ∧ full [3, 2] = 10 ∧ most [2, 3] = 10 := by decide +kernel

/-! ## Failed work, and one result many times -/

/-- Three unknown bits, all read, and then `v`. -/
def three (v : Src 3) : Src 0 :=
  let last := Src.test (.var 2) v v
  let more := Src.test (.var 1) last last
  .bind (.free 0) (.bind (.free 1) (.bind (.free 2) (.test (.var 0) more more)))

/-- **Few answers don't mean few nodes.** The first program has one value, found eight times; the second refuses each of its
eight paths and has no answer. Both visit 15 nodes, and a budget of eight cuts them. -/
theorem same_work : seen (three tt) = (15, 15, 8) ∧ (three tt).ways true = 8 ∧ (three tt).ways false = 0 ∧
    seen (three (.eq 9 tt ff)) = (15, 15, 0) ∧ cutAt (three tt) 8 = true ∧ cutAt (three (.eq 9 tt ff)) 14 = true := by
  decide +kernel

/-! ## Loose cases -/

/-- **Guards that refuse.** In `neverS` the third equality contradicts the first two: 3 nodes of 7 and no answer. `fixedS` has
an alias, a fixed bit and an unread draw: 6 nodes of 46. The bound doesn't know what a guard excludes. -/
theorem refused : seen neverS = (7, 3, 0) ∧ seen fixedS = (46, 6, 3) ∧ seen sameS = (7, 2, 1) := by decide +kernel

/-- `let x := free; let y := free; match y with | true => true | false => false`. -/
def unreadS : Src 0 := bits2 (.test vy tt ff)

/-- **A draw that nobody reads** counts in the bound, and costs no node. -/
theorem unread : seen unreadS = (7, 3, 2) := by decide +kernel

/-- Two unknown bits, and a draw of three with a bit. -/
def left {Γ : Nat} : Src Γ := .bind (.free 1) (.bind (.free 2) (diff (.var 1) (.var 0)))
def right {Γ : Nat} : Src Γ := .bind (.pick 3 false [true, true]) (.bind (.free 4) (diff (.var 1) (.var 0)))
/-- The two as alternatives, and the two as branches of a match on an unknown bit. -/
def head : Src 0 := .or 0 left right
def inner : Src 0 := .test (.free 0) left right

/-- **Unused branches.** No path uses both sides. At the head of the program the bound adds them and is exact, `1 + 7 + 10`.
Behind a match it takes all five draws as if one path asked them. The search does the same work for both. -/
theorem branches : seen head = (18, 18, 10) ∧ cutAt head 17 = true ∧ seen inner = (94, 18, 10) ∧
    most (head.draws.map Prod.snd) = 94 := by decide +kernel

/-! ## Fuel, and generated queries -/

/-- Without fuel the paths stop at the unknown bits, and the same budget is enough. The other flag tells. -/
theorem no_fuel : (searchAt (bits2 differ).run 0 7).flags = ⟨true, false, false⟩ ∧
    (searchAt (bits2 differ).run 0 7).nodes = 3 := by decide +kernel

theorem query_enough {P : KicsLean.Program Bool.L} {p : Src 0} (hF : p.Fresh)
    (h : ∀ n, (P n Supply.root).toRef = p.lift .top n nobody) (n : Nat) :
    (searchAt P n (nodes p)).flags.budgetCut = false :=
  takes_enough (takes_ref Bool.L.refMaps (N := nodes p)
    (show Takes (P n Supply.root).toRef [[]] (nodes p) by rw [h]; exact root_takes hF n)) (Nat.le_refl _)

/-- **Six generated queries need at most seven nodes, at every fuel.** A fact about these six, by REP31's `translations`. -/
theorem queries (n : Nat) : (searchAt same.L n 7).flags.budgetCut = false ∧ (searchAt sameChosen.L n 7).flags.budgetCut = false ∧
    (searchAt sameRead.L n 7).flags.budgetCut = false ∧ (searchAt never.L n 7).flags.budgetCut = false ∧
    (searchAt sometimes.L n 7).flags.budgetCut = false ∧ (searchAt lazyAnd.L n 7).flags.budgetCut = false :=
  ⟨query_enough (p := sameS) (by decide) (fun n => (translations n _).1) n,
    query_enough (p := chosenS) (by decide) (fun n => (translations n _).2.1) n,
    query_enough (p := readS) (by decide) (fun n => (translations n _).2.2.1) n,
    query_enough (p := neverS) (by decide) (fun n => (translations n _).2.2.2.1) n,
    query_enough (p := sometimesS) (by decide) (fun n => (translations n _).2.2.2.2.1) n,
    query_enough (p := lazyS) (by decide) (fun n => (translations n _).2.2.2.2.2) n⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP36.most_perm' depends on axioms: [propext] -/
#guard_msgs in #print axioms most_perm
/-- info: 'Cleap.REP36.most_ge' depends on axioms: [propext] -/
#guard_msgs in #print axioms most_ge
/-- info: 'Cleap.REP36.takes_done' depends on axioms: [propext] -/
#guard_msgs in #print axioms takes_done
/-- info: 'Cleap.REP36.takes_nodes' depends on axioms: [propext] -/
#guard_msgs in #print axioms takes_nodes
/-- info: 'Cleap.REP36.takes_ref' does not depend on any axioms -/
#guard_msgs in #print axioms takes_ref
/-- info: 'Cleap.REP36.within_takes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms within_takes
/-- info: 'Cleap.REP36.takes_or' depends on axioms: [propext] -/
#guard_msgs in #print axioms takes_or
/-- info: 'Cleap.REP36.need_takes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms need_takes
/-- info: 'Cleap.REP36.nodes_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nodes_enough
/-- info: 'Cleap.REP36.nodes_visited' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nodes_visited
/-- info: 'Cleap.REP36.count_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_nodes
/-- info: 'Cleap.Tests.REP36Nodes.tight' depends on axioms: [propext] -/
#guard_msgs in #print axioms tight
/-- info: 'Cleap.Tests.REP36Nodes.two_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_count
/-- info: 'Cleap.Tests.REP36Nodes.order' depends on axioms: [propext] -/
#guard_msgs in #print axioms order
/-- info: 'Cleap.Tests.REP36Nodes.same_work' depends on axioms: [propext] -/
#guard_msgs in #print axioms same_work
/-- info: 'Cleap.Tests.REP36Nodes.refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms refused
/-- info: 'Cleap.Tests.REP36Nodes.unread' depends on axioms: [propext] -/
#guard_msgs in #print axioms unread
/-- info: 'Cleap.Tests.REP36Nodes.branches' depends on axioms: [propext] -/
#guard_msgs in #print axioms branches
/-- info: 'Cleap.Tests.REP36Nodes.no_fuel' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_fuel
/-- info: 'Cleap.Tests.REP36Nodes.queries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms queries

end Cleap.Tests.REP36Nodes
