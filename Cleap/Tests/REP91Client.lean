import Cleap.Bridge.REP76Agree
import Cleap.Bridge.REP91Join
import Cleap.Tests.REP91Queries

/-!
# Cleap.Tests.REP91Client: generated queries counted in the world of their typed text (step REP91)

doc/TASK-LEAN-AFTER-928.md, "REP91"; `Cleap/Bridge/REP91Join.lean`; doc/reports/REPORT-REP91.md. The queries are in
`Cleap/Tests/REP91Queries.lean`, and this module imports them.

1. Four generated queries, each with the agreement proof of `agreement%`, and their counts whenever the client says `exact`.
2. A path that ends early, and a budget that is too small: the client doesn't say `exact`.
3. Wrong worlds, all refused. Without the check the client of step REP69 calls three wrong counts exact.
4. The last demand changed in three ways.
5. Where the two steps don't fit: fuel 0, another place in the supply, and three texts of step REP76's fragment.
-/

namespace Cleap.Tests.REP91Client

open Cleap.REP31 (bit)
open Cleap.REP51 (bitTy)
open Cleap.REP69 Cleap.REP76 Cleap.REP77 Cleap.REP91 Cleap.Tests.REP91Queries
open KicsLean (Program Supply)

/-! ## The generated queries and their counts -/

abbrev earlyS := ofTm (source% early)
abbrev idleS := ofTm (source% idle)
abbrev unreadS := ofTm (source% unread)
abbrev readS := ofTm (source% read)
abbrev askedS := ofTm (source% asked)
abbrev coinS := ofTm (source% coin)
abbrev fixedS := ofTm (source% fixed)
abbrev namedS := ofTm (source% named)

theorem early_follows : Follows early.L earlyS := agreement% early
theorem idle_follows : Follows idle.L idleS := agreement% idle
theorem unread_follows : Follows unread.L unreadS := agreement% unread
theorem read_follows : Follows read.L readS := agreement% read
theorem asked_follows : Follows asked.L askedS := agreement% asked

/-- The unknown bits with these names. -/
def world (l : List Nat) : REP51.World := l.map fun k => ([k], bitTy)

/-- **For every fuel, budget and list of unknowns**: if the client accepts and says `exact`, the counts are 5 and 1. The proof
runs nothing. -/
theorem early_count {W : REP51.World} {n budget : Nat} {c : Count} (h : countQuery early.L earlyS W n budget = .ok c)
    (he : c.exact = true) (v : Bool) : c.low v = if v then 5 else 1 :=
  (countQuery_exact early_follows h he v).trans (by revert v; decide +kernel)
theorem idle_count {W : REP51.World} {n budget : Nat} {c : Count} (h : countQuery idle.L idleS W n budget = .ok c)
    (he : c.exact = true) (v : Bool) : c.low v = 2 :=
  (countQuery_exact idle_follows h he v).trans (by revert v; decide +kernel)

/-- **The count of step REP76**, in its own world and from its own node bound on, is the one that the client reports. -/
theorem one_count {W : REP51.World} {n budget : Nat} {c : Count} (h : countQuery early.L earlyS W n budget = .ok c)
    (he : c.exact = true) {b : Nat} (hb : 15 ≤ b) (v : Bool) :
    REP67.total _root_.Bool.L.refIso (REP76.world earlyS .root) (REP67.started early.L .root) (n + 1) b v = c.low v :=
  countQuery_total early_follows (by decide) h he (Nat.le_trans (by decide) hb) v

/-- What an accepted client says. -/
structure Said where
  /-- The runtime's own flag. -/
  cut : Bool
  exact : Bool
  /-- The counts of `true` and `false`. -/
  counts : Nat × Nat
  wait : Nat
  nodes : Nat
  deriving DecidableEq

def said (c : Count) : Said := ⟨c.reply.flags.budgetCut, c.exact, (c.low true, c.low false), c.wait, c.reply.nodes⟩
def says (q : Program _root_.Bool.L) (o : Option (REP35.Raw 0)) (W : REP51.World) (budget : Nat) : Option Said :=
  match countQuery q o W 0 budget with
  | .ok c => some (said c)
  | .error _ => none
def refusal (q : Program _root_.Bool.L) (o : Option (REP35.Raw 0)) (W : REP51.World) (budget : Nat) : Option Refusal :=
  match countQuery q o W 0 budget with
  | .ok _ => none
  | .error e => some e

/-- **A check from outside**: the client, run on the generated programs. -/
theorem runs : says early.L earlyS (world [0, 1, 2]) 20 = some ⟨false, true, (5, 1), 0, 6⟩ ∧
    says idle.L idleS (world [0, 1]) 20 = some ⟨false, true, (2, 2), 0, 3⟩ ∧
    says read.L readS (world [0, 1]) 20 = some ⟨false, true, (1, 1), 0, 4⟩ := by decide +kernel

/-! ## A path that ends early -/

/-- **An answer that leaves two unknowns open** stands for four inputs, and the client counts it so. After three nodes two inputs
still wait, so the client doesn't say `exact`, and `early_count` says nothing. The numbers so far are lower bounds. -/
theorem early_path : says early.L earlyS (world [0, 1, 2]) 3 = some ⟨true, false, (4, 0), 2, 3⟩ ∧
    says early.L earlyS (world [0, 1, 2]) 5 = some ⟨true, false, (4, 1), 1, 5⟩ := by decide +kernel

/-! ## A wrong world -/

/-- An unknown left out, a stale name, another order, another type: each is refused, and the fault is named. -/
theorem wrong_world : refusal early.L earlyS (world [0, 1]) 20 = some (.world (.missing [2] bitTy)) ∧
    refusal idle.L idleS (world [0]) 20 = some (.world (.missing [1] bitTy)) ∧
    refusal early.L earlyS (world [0, 1, 2, 7]) 20 = some (.world (.extra [7] bitTy)) ∧
    refusal early.L earlyS (world [1, 0, 2]) 20 = some (.world .order) ∧
    refusal read.L readS [([0], bitTy), ([1], .data .none)] 20 = some (.world (.missing [1] bitTy)) := by decide +kernel

/-- **Without the check the numbers are wrong and called exact**: half of the ways, or twice as many. -/
theorem believed : said (count (world [0, 1]) bit (refer early.L) 1 20) = ⟨false, true, (3, 1), 0, 6⟩ ∧
    said (count (world [0]) bit (refer idle.L) 1 20) = ⟨false, true, (1, 1), 0, 3⟩ ∧
    said (count (world [0, 1, 2, 7]) bit (refer early.L) 1 20) = ⟨false, true, (10, 2), 0, 6⟩ := by decide +kernel

/-- **By the theorem, at every fuel and budget.** -/
theorem idle_needed (n budget : Nat) : ∃ f, countQuery idle.L idleS (world [0]) n budget = .error (.world f) := by
  have h : (joined idleS).isSome = true ∧ ∀ p ∈ joined idleS, world [0] ≠ REP77.world 0 (bits p.1) := by decide +kernel
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h.1
  exact countQuery_refused hp (h.2 p hp) n budget

/-! ## Another last demand -/

/-- **Nothing reads the result**: step REP76's proof exists, its check `reads` says no, and there is no typed text. -/
theorem no_demand : reads unreadS = false ∧ refusal unread.L unreadS (world [0, 1]) 20 = some .text := by decide +kernel

/-- **A match that asks for `true` only**: the text has another count, and the client follows it: 1 and 0, where `read` has 1 and
1. -/
theorem other_demand : (∀ v, ways askedS v = if v then 1 else 0) ∧ (∀ v, ways readS v = 1) ∧
    says asked.L askedS (world [0, 1]) 20 = some ⟨false, true, (1, 0), 0, 4⟩ := by decide +kernel

/-- **The proof ties the text to the program.** With the text of `read`, the program `asked` would be accepted, and its count of
`false` isn't that of the text. So `asked` doesn't follow that text. -/
theorem other_text : ¬ Follows asked.L readS := fun h => by
  have hc : ∀ c, countQuery asked.L readS (world [0, 1]) 0 20 = .ok c → c.exact = true → c.low false = ways readS false :=
    fun c hc he => countQuery_exact h hc he false
  have : (match countQuery asked.L readS (world [0, 1]) 0 20 with
    | .ok c => c.exact && c.low false != ways readS false
    | .error _ => false) = true := by decide +kernel
  split at this
  · next c e =>
    obtain ⟨he, hn⟩ := (Bool.and_eq_true _ _).mp this
    rw [hc c e he] at hn
    rw [bne_self_eq_false] at hn; cases hn
  · cases this

/-! ## Where the two steps don't fit -/

/-- **Fuel 0.** The typed text has no fuel, and its search is that of a query with fuel. Without fuel the runtime cuts the match
on `x`, and the two searches differ. Nothing waits, so the client of step REP69 would call 0 and 0 exact, with the raw flag for
the fuel set. `countQuery` can't be asked for this round. -/
theorem no_fuel : said (count (world [0, 1, 2]) bit (refer early.L) 0 20) = ⟨false, true, (0, 0), 0, 3⟩ ∧
    (count (world [0, 1, 2]) bit (refer early.L) 0 20).reply.flags.narrowingCut = true := by decide +kernel

/-- **Another place in the supply.** Step REP76 counts at every place, and step REP77 only at the root, because its names are
paths of length one. For the query started at the place `[1]` the names are `[0, 1]`, `[1, 1]`, `[2, 1]`, and in the root's world
the count is 16 and 8 and called exact. -/
theorem other_place : (REP76.world earlyS [1]).map Prod.fst = [.prog [0, 1], .prog [1, 1], .prog [2, 1]] ∧
    said (count (world [0, 1, 2]) bit (fun n _ => refer early.L n [1]) 1 20) = ⟨false, true, (16, 8), 0, 6⟩ := by decide +kernel

/-- **The first text that isn't shared.** Each of these is in step REP76's fragment, and step REP77's language can't say it: a
coin, a value in an equality, a name for a result. -/
theorem not_shared : (coinS.isSome ∧ reads coinS ∧ joined coinS = none) ∧ (fixedS.isSome ∧ reads fixedS ∧ joined fixedS = none) ∧
    (namedS.isSome ∧ reads namedS ∧ joined namedS = none) := by
  have h : ∀ {o : Option (REP35.Raw 0)}, (o.isSome && reads o && (joined o).isNone) = true →
      o.isSome ∧ reads o ∧ joined o = none := fun h => by
      obtain ⟨h, h'⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).mp h
      exact ⟨h₁, h₂, Option.isNone_iff_eq_none.mp h'⟩
  exact ⟨h (by decide +kernel), h (by decide +kernel), h (by decide +kernel)⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP91.opened_probe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP91.opened_probe
/-- info: 'Cleap.REP91.joined_search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP91.joined_search
/-- info: 'Cleap.REP91.joined_client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP91.joined_client
/-- info: 'Cleap.REP91.joined_world' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP91.joined_world
/-- info: 'Cleap.REP91.joined_ways' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP91.joined_ways
/-- info: 'Cleap.REP91.countQuery_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP91.countQuery_exact
/-- info: 'Cleap.REP91.countQuery_reply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP91.countQuery_reply
/-- info: 'Cleap.REP91.countQuery_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP91.countQuery_total
/-- info: 'Cleap.REP91.countQuery_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP91.countQuery_refused
/-- info: 'Cleap.Tests.REP91Client.early_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms early_follows
/-- info: 'Cleap.Tests.REP91Client.early_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms early_count
/-- info: 'Cleap.Tests.REP91Client.one_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_count
/-- info: 'Cleap.Tests.REP91Client.runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms runs
/-- info: 'Cleap.Tests.REP91Client.early_path' depends on axioms: [propext] -/
#guard_msgs in #print axioms early_path
/-- info: 'Cleap.Tests.REP91Client.wrong_world' depends on axioms: [propext] -/
#guard_msgs in #print axioms wrong_world
/-- info: 'Cleap.Tests.REP91Client.believed' does not depend on any axioms -/
#guard_msgs in #print axioms believed
/-- info: 'Cleap.Tests.REP91Client.idle_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms idle_needed
/-- info: 'Cleap.Tests.REP91Client.no_demand' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_demand
/-- info: 'Cleap.Tests.REP91Client.other_demand' depends on axioms: [propext] -/
#guard_msgs in #print axioms other_demand
/-- info: 'Cleap.Tests.REP91Client.other_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms other_text
/-- info: 'Cleap.Tests.REP91Client.no_fuel' does not depend on any axioms -/
#guard_msgs in #print axioms no_fuel
/-- info: 'Cleap.Tests.REP91Client.other_place' depends on axioms: [propext] -/
#guard_msgs in #print axioms other_place
/-- info: 'Cleap.Tests.REP91Client.not_shared' depends on axioms: [propext] -/
#guard_msgs in #print axioms not_shared

end Cleap.Tests.REP91Client
