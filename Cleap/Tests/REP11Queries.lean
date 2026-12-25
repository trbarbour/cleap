import Cleap.Bridge.REP11Four
import Cleap.Bridge.REP6Follows
import Cleap.Tests.REP5Independent

/-!
# Cleap.Tests.REP11Queries: REP5's four tests as generated queries (step REP11, items 1, 2 and 4)

doc/TASK-LEAN-AFTER-476.md, REP11; `Cleap/Bridge/REP11See.lean`, `REP11Rounds.lean`, `REP11Four.lean`. Two closed
pairs, the diagonal ones of step REP3: `let x := coin; (x, x)` and `(false, false) <|> (true, true)`. Each has four
queries of its own, and each query its own proof. The terms are written by hand.

The witnesses of step REP5, with two coins at one place, are in `Cleap/Tests/REP11Witnesses.lean`.
-/

namespace Cleap.Tests.REP11Queries

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.See Cleap.Tests.TraceCount
open KicsLean (ID Supply Flags searchAt Normalize)

/-! ## The choice outside: `(false, false) <|> (true, true)` -/

/-- The term. -/
def outside : Tm [] Bits := .choice 1 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit true))

@[logic] def outW : Bool × Bool := (false, false) <|> (true, true)
@[logic] def outF : Bool := match (false, false) <|> (true, true) with | (a, _) => a
@[logic] def outS : Bool := match (false, false) <|> (true, true) with | (_, b) => b
/-- **The reverse test**: the pair is bound once, and its second bit asked for first. -/
@[logic] def outR : Bool × Bool := let p := (false, false) <|> (true, true); (p.2, p.1)

#guard_msgs (drop info) in
#logic_follows_match outW against outside as follows
#guard_msgs (drop info) in
#logic_follows_match outF against (.fst outside) as follows
#guard_msgs (drop info) in
#logic_follows_match outS against (.snd outside) as follows
#guard_msgs (drop info) in
#logic_follows_match outR against (.letS outside backward) as follows

/-- The four queries, at every level. -/
def outQ (n : Nat) : Queries outside n :=
  ⟨outW.L, outF.L, outS.L, outR.L, outW.follows n, outF.follows n, outS.follows n, outR.follows n⟩

/-! ## The choice inside: `let x := false <|> true; (x, x)` -/

def inside : Tm [] Bits := .letS (coin 1) (.pair (.var .here) (.var .here))

@[logic] def inW : Bool × Bool := let x := (false <|> true); (x, x)
@[logic] def inF : Bool := match (let x := (false <|> true); (x, x)) with | (a, _) => a
@[logic] def inS : Bool := match (let x := (false <|> true); (x, x)) with | (_, b) => b
@[logic] def inR : Bool × Bool := let p := (let x := (false <|> true); (x, x)); (p.2, p.1)

#guard_msgs (drop info) in
#logic_follows_match inW against inside as follows
#guard_msgs (drop info) in
#logic_follows_match inF against (.fst inside) as follows
#guard_msgs (drop info) in
#logic_follows_match inS against (.snd inside) as follows
#guard_msgs (drop info) in
#logic_follows_match inR against (.letS inside backward) as follows

def inQ (n : Nat) : Queries inside n :=
  ⟨inW.L, inF.L, inS.L, inR.L, inW.follows n, inF.follows n, inS.follows n, inR.follows n⟩

/-! ## The scrutinee of the reverse test is shared -/

/-- **One pair, asked twice**: both fields of the generated result are projections of the same value, with the same
identities. That value is the whole query's. -/
theorem outR_shares (n : Nat) (s : Supply) :
    outR.L n s = .mk (Prod.L.sndO (outW.L n s)) (Prod.L.fstO (outW.L n s)) := rfl

/-- The same test by one `match`. The generated function gets the pair as one argument. -/
@[logic] def outX : Bool × Bool := match (false, false) <|> (true, true) with | (a, b) => (b, a)
theorem outX_shares (n : Nat) (s : Supply) : outX.L n s = outX.M1.L n (fun a b => .mk b a) (outW.L n s) := rfl
theorem outX_reads : ∀ n, Demand.Reads (fun x y => .mk y x) (outX.M1.L n fun a b => .mk b a) := reads_levels
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
/-- **It follows the reverse test too**, though its value has another shape: the choice stands outside. -/
theorem outX_follows (n : Nat) : Follows (Own.outputs Bits) (outX.L n Supply.root) (.letS outside backward) n :=
  follows_swap (program_alike outside n Supply.root) (outX_reads n)

/-! ### Negative control: the pair allocated twice -/

/-- The pair as named code. -/
@[logic] def outCode : Bool × Bool := (false, false) <|> (true, true)
/-- **Two runs of the pair**, one for each field. -/
@[logic] def outTwice : Bool × Bool := (outCode.2, outCode.1)
/-- Its own term: named code, called twice. -/
def twiceT : Tm [] Bits := .letN outside (.pair (.snd (.call .here)) (.fst (.call .here)))
#guard_msgs (drop info) in
#logic_follows_match outTwice against twiceT as follows

/-- The two fields are projections of two values, with identities below `0` and below `1`. -/
theorem outTwice_apart (n : Nat) (s : Supply) : outTwice.L n s =
    .mk (Prod.L.sndO (outW.L n (Cleap.Supply.site 0 s))) (Prod.L.fstO (outW.L n (Cleap.Supply.site 1 s))) := rfl

-- The command refutes it against the reverse test.
#guard_msgs (drop error) in
#logic_follows_match outTwice against (.letS outside backward) as wrong
/-- **Refuted at every level**: the first request has another identity. -/
theorem twice_refused (n : Nat) :
    ¬ Follows (Own.outputs Bits) (outTwice.L n Supply.root) (.letS outside backward) n := fun h => by
  have h := h 0 [] List.mem_cons_self
  cases n <;> exact nomatch h

/-- **And a client sees it without comparing identities**: `(false, true)` has a run, with two events at one place. With
the pair shared it has none. -/
theorem twice_mixes : traces (.letS outside backward) 2 =
      some [([false], (false, false)), ([true], (true, true))] ∧
    (traces twiceT 2).map (·.map Prod.snd) = some [(false, false), (false, true), (true, false), (true, true)] ∧
    events twiceT [false, true] = [⟨1, false⟩, ⟨1, true⟩] := ⟨rfl, rfl, rfl⟩

/-! ## The transfer, on the two pairs -/

/-- The place of the one choice, fixed by hand. -/
def oneSite : ID → Option Nat
  | .prog [0] => some 1
  | _ => none

theorem outside_origins : Origins oneSite outside :=
  origins_of fun
    | 0, [], _, _, h => h
    | 0, _ :: _, _, _, h => nomatch h
    | _ + 1, _, _, hk, _ => absurd (Nat.lt_of_succ_lt_succ hk) (Nat.not_lt_zero _)

theorem inside_origins : Origins oneSite inside :=
  origins_of fun
    | 0, [], _, _, h => h
    | 0, _ :: _, _, _, h => nomatch h
    | _ + 1, _, _, hk, _ => absurd (Nat.lt_of_succ_lt_succ hk) (Nat.not_lt_zero _)

/-- **The four generated queries are seen the same** for the two pairs, at any two levels, from finitely many runs of
the sources. -/
theorem diagonal_same (n n' : Nat) : (inQ n).Same oneSite (outQ n') oneSite :=
  ((inQ n).same_iff (outQ n') inside_origins outside_origins).mpr
    ⟨agree_of_bound 1 (by decide), agree_of_bound 1 (by decide), agree_of_bound 1 (by decide),
      agree_of_bound 1 (by decide)⟩

/-- So every client of the source language agrees on the two. The theorem is about source clients. -/
theorem diagonal_clients {b : Ty} (t : Tm [.shared Bits] b) : Agree (.letS inside t) (.letS outside t) :=
  ((queries_iff_clients (inQ 0) (outQ 0) inside_origins outside_origins).mp (diagonal_same 0 0)).1 t

/-! ### A generated client beyond the four -/

set_option linter.unusedVariables false in
@[logic] def inC : Bool := match (let x := (false <|> true); (x, x)) with | (_, _) => false
@[logic] def outC : Bool := match (false, false) <|> (true, true) with | (_, _) => false

/-- **The constructor test tells the two apart**, at every level and through any view of identities: the first has a
value at once, and the second asks. No term of C6 is that test (`seen_not_definable`, step REP5), so the transfer says
nothing of it. A generated context needn't be a source client. -/
theorem constructor_tells {β : Type} (P P' : ID → β) (n n' : Nat) :
    ¬ SeesSame (Own.outputs Bit) P (inC.L n Supply.root) (Own.outputs Bit) P' (outC.L n' Supply.root) := fun h => by
  have h := h []
  cases n <;> cases n' <;> exact nomatch h

/-! ## Rounds -/

/-- **The rounds of `outside`'s queries are complete with three nodes**, at every level. Four premises, each by its own
computation at level zero. -/
theorem outQ_complete (n : Nat) : (outQ n).Complete 3 where
  whole := (congrArg (·.2.1.budgetCut) (round_level outW.follows n 3)).trans (by decide +kernel)
  first := (congrArg (·.2.1.budgetCut) (round_level outF.follows n 3)).trans (by decide +kernel)
  second := (congrArg (·.2.1.budgetCut) (round_level outS.follows n 3)).trans (by decide +kernel)
  reverse := (congrArg (·.2.1.budgetCut) (round_level outR.follows n 3)).trans (by decide +kernel)

theorem inQ_complete (n : Nat) : (inQ n).Complete 3 where
  whole := (congrArg (·.2.1.budgetCut) (round_level inW.follows n 3)).trans (by decide +kernel)
  first := (congrArg (·.2.1.budgetCut) (round_level inF.follows n 3)).trans (by decide +kernel)
  second := (congrArg (·.2.1.budgetCut) (round_level inS.follows n 3)).trans (by decide +kernel)
  reverse := (congrArg (·.2.1.budgetCut) (round_level inR.follows n 3)).trans (by decide +kernel)

/-- **From the eight rounds alone**, computed by the kernel at level zero and read with the places: every source client
agrees on the two pairs, those that run the pair at each use included. No run of a source is used. -/
theorem diagonal_rounds : (inQ 0).SameAnswers oneSite 3 (outQ 0) oneSite 3 where
  whole x := iff_of_eq (congrArg (x ∈ ·) (by decide +kernel))
  first x := iff_of_eq (congrArg (x ∈ ·) (by decide +kernel))
  second x := iff_of_eq (congrArg (x ∈ ·) (by decide +kernel))
  reverse x := iff_of_eq (congrArg (x ∈ ·) (by decide +kernel))
example {b : Ty} (t : Tm [.code Bits] b) : Agree (.letN inside t) (.letN outside t) :=
  ((rounds_iff_clients (inQ 0) (outQ 0) inside_origins outside_origins (inQ_complete 0) (outQ_complete 0)).mp
    diagonal_rounds).2 t

/-- What a client sees of the reverse test's complete round: each value, with its decision at the place 1. -/
theorem outR_round (n : Nat) : viewRound (Own.outputs Bits) (placeOf (.letS outside backward)) (searchAt outR.L n 3) =
    ([(some (false, false), [(some 1, false)]), (some (true, true), [(some 1, true)])], Flags.none, 3) :=
  (round_level outR.follows n 3).trans <| @of_decide_eq_true _ (instDecidableEqProd _ _) (by decide +kernel)

/-- **Equal budgets**: at any budget, two nodes included, the reverse tests of the two pairs have the same round. The
premises are the steps of `inR` and of `outR` at the maps that their own searches reach. -/
theorem reverse_equal_budget (n n' b : Nat) :
    viewRound (Own.outputs Bits) oneSite (searchAt inR.L n b) =
      viewRound (Own.outputs Bits) oneSite (searchAt outR.L n' b) :=
  sees_equal_budget (Follows.plain (inR.follows n)) (Follows.plain (outR.follows n')) (diagonal_same n n').reverse b

/-- `(false, false) <|> (false, false)`. -/
def outsideF : Tm [] Bits := .choice 1 (.pair (.lit false) (.lit false)) (.pair (.lit false) (.lit false))
@[logic] def outFF : Bool × Bool := (false, false) <|> (false, false)
#guard_msgs (drop info) in
#logic_follows_match outFF against outsideF as follows

/-- **A cut round decides nothing.** With two nodes the two programs show the same answer, the same flags and the same
cost. The sources disagree, and three nodes show it. -/
theorem cut_round (n n' : Nat) :
    viewRound (Own.outputs Bits) oneSite (searchAt outW.L n 2) =
      viewRound (Own.outputs Bits) oneSite (searchAt outFF.L n' 2) ∧
    ¬ Agree outside outsideF ∧
    viewRound (Own.outputs Bits) oneSite (searchAt outW.L n 3) ≠
      viewRound (Own.outputs Bits) oneSite (searchAt outFF.L n' 3) := by
  have hF : Origins oneSite outsideF := outside_origins
  have l (b) : viewRound (Own.outputs Bits) oneSite (searchAt outW.L n b) =
      viewRound (Own.outputs Bits) oneSite (searchAt outW.L 0 b) :=
    agree_equal_budget (outW.follows n) (outW.follows 0) outside_origins outside_origins (.refl _) b
  have l' (b) : viewRound (Own.outputs Bits) oneSite (searchAt outFF.L n' b) =
      viewRound (Own.outputs Bits) oneSite (searchAt outFF.L 0 b) :=
    agree_equal_budget (outFF.follows n') (outFF.follows 0) hF hF (.refl _) b
  rw [l, l, l', l']
  exact ⟨by decide +kernel, REP5Independent.not_agree [true] (by decide), by decide +kernel⟩

@[logic] def twoW : Bool × Bool := (false <|> true, false <|> true)
@[logic] def twoF : Bool := match (false <|> true, false <|> true) with | (a, _) => a

/-- **A budget that is enough for one test needn't be for another**: of `(coin, coin)` the first projection is complete
with three nodes, and the whole pair is cut. -/
theorem budgets_apart : (searchAt twoF.L 0 3).flags.budgetCut = false ∧
    (searchAt twoW.L 0 3).flags.budgetCut = true := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP11Queries.outR.follows' does not depend on any axioms -/
#guard_msgs in #print axioms outR.follows
/-- info: 'Cleap.Tests.REP11Queries.outX_follows' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms outX_follows
/-- info: 'Cleap.Tests.REP11Queries.diagonal_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms diagonal_same
/-- info: 'Cleap.Tests.REP11Queries.cut_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cut_round

end Cleap.Tests.REP11Queries
