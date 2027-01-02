import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M226Graph

/-!
# Cleap.Tests.M226Tests: the ordinary commands on queries with a `match` on a number (step M226)

doc/TASK-LEAN-AFTER-1702.md M226; doc/reports/REPORT-M226.md. Each query gets its graph by the private `#m226_graph`. Its table, `#logic_neg_find` and `#logic_neg_show` are the public commands, unchanged.
-/

open Cleap.Std
open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Iter linVal)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M226Number

namespace Cleap.Tests.M226Tests

/-! ## The games evening

The page scripts/lu13/NEAREST.md asks these two questions. Two teams play, or three teams with one referee. The command left 14 and 16 open there, since it didn't read the second way. -/

@[logic] def games : N :=
  let seats : N := free
  let team : N := free
  atom!(1 ≤ team) &> atom!(team ≤ seats) &>
    (add team team <|>
      (match add team (add team team) with | .zero => .zero | .succ rest => rest))

/--
info: Cleap.Tests.M226Tests.games: a graph with a case for each value
alternative 1 of 3: alternative 1 of the query's 2
alternative 2 of 3: alternative 2 of the query's 2, number 1 is 0
alternative 3 of 3: alternative 2 of the query's 2, number 1 is a successor
-/
#guard_msgs in
#m226_graph games public seats
#guard_msgs (drop info) in
#logic_neg_table games rules [guardAtom, letFree, guardsClash, alternatives]

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 2: unknown 1 ≤ 4
  the requested value: 14 ≤ 2·unknown 1
alternative 2 of 3, since these can't hold together:
  guard 1: 1 ≤ unknown 1
  guard 3: 3·unknown 1 ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 2: unknown 1 ≤ 4
  guard 3: unknown 2 + 1 ≤ 3·unknown 1
  the requested value: 14 ≤ unknown 2
seats, for the result 14: exactly 1 more is enough (5), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := seats) games.reply (Request.value (games.input 4) (.ofNat 14)) ⟨0, defaultSchedule, 2⟩

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 2: unknown 1 ≤ 4
  the requested value: 16 ≤ 2·unknown 1
alternative 2 of 3, since these can't hold together:
  guard 1: 1 ≤ unknown 1
  guard 3: 3·unknown 1 ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 2: unknown 1 ≤ 4
  guard 3: unknown 2 + 1 ≤ 3·unknown 1
  the requested value: 16 ≤ unknown 2
seats, for the result 16: exactly 4 more is enough (8), by alternative 1 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := seats) games.reply (Request.value (games.input 4) (.ofNat 16)) ⟨0, defaultSchedule, 2⟩

/-! The two numbers themselves, and the one below the second. -/

/--
info: has a result: 14, by alternative 3 of 3, with unknown 1 = 5 and unknown 2 = 14
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find games.reply (Request.value (games.input 5) (.ofNat 14)) ⟨0, defaultSchedule, 2⟩

/--
info: has a result: 16, by alternative 1 of 3, with unknown 1 = 8
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find games.reply (Request.value (games.input 8) (.ofNat 16)) ⟨0, defaultSchedule, 2⟩

/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 2: unknown 1 ≤ 7
  the requested value: 16 ≤ 2·unknown 1
alternative 2 of 3, since these can't hold together:
  guard 1: 1 ≤ unknown 1
  guard 3: 3·unknown 1 ≤ 0
alternative 3 of 3, since these can't hold together:
  guard 3: 3·unknown 1 ≤ unknown 2 + 1
  guard 3: unknown 2 + 1 ≤ 3·unknown 1
  the requested value: unknown 2 ≤ 16
  the requested value: 16 ≤ unknown 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find games.reply (Request.value (games.input 7) (.ofNat 16)) ⟨0, defaultSchedule, 2⟩

/-- **The graph is the source's**, at every total input. -/
example (u : games.sel.PEnv) (hu : Graph.PEnvTotal games.sel u) (v : Val .nat) : Graph.selGraph games.sel games.body u v ↔ Total v ∧ Graph.Fixed games.sel u .nil (source% games) v := games.source u hu v

example : games.body = M226Number.split games.written := games.cases

/-! **The page's second query, `ruled`, is the same query**: its `match` written by hand as a guard. The proof about `games` uses the `match` as it was written, and no case of this step. -/

@[logic] def ruled : N :=
  let seats : N := free
  let team : N := free
  let rest : N := free
  atom!(1 ≤ team) &> atom!(team ≤ seats) &>
    (add team team <|> (atom!(rest + 1 = 3 * team) &> rest))

#guard_msgs (drop info) in
#logic_graph ruled public seats

theorem add_iff {Γ : Ctx} {ρ : Env Γ} {x : Var Γ .nat} {z : Tm Γ .nat} {a b : Nat} (hx : ρ.get x = .ofNat a) (hz : ∀ w, Derives ρ z w ↔ w ⊑ .ofNat b) (w : Val .nat) :
    Derives ρ (.recNat (.var x) z (.succ (.var .here))) w ↔ w ⊑ .ofNat (b + a) := by
  have run : ∀ (a : Nat) (w : Val .nat), Iter ρ z (.succ (.var .here)) (.ofNat a) w ↔ w ⊑ .ofNat (b + a) := by
    intro a
    induction a with
    | zero =>
      intro w
      refine ⟨fun h => ?_, fun h => .zero ((hz w).mpr h)⟩
      cases h with
      | bot => exact .bot
      | zero h => exact (hz w).mp h
    | succ a ih =>
      intro w
      constructor
      · intro h
        cases h with
        | bot => exact .bot
        | succ hi hd =>
          rcases Derives.succ_iff.mp hd with rfl | ⟨w, rfl, hw⟩
          · exact .bot
          · exact .succ ((Derives.var_iff.mp hw).trans ((ih _).mp hi))
      · intro h
        cases h with
        | bot => exact .bot
        | succ h => exact .succ ((ih _).mpr (.refl _)) (.succ (.var h))
  rw [Derives.recNat_iff, ← run]
  constructor
  · rintro ⟨n, hn, hi⟩; exact hi.le (hx ▸ Derives.var_iff.mp hn)
  · exact fun hi => ⟨_, .var (by rw [hx]; exact .refl _), hi⟩

/-- The result of the second way, in the query's own `match`. -/
theorem referee {Γ : Ctx} {ρ : Env Γ} {x : Var Γ .nat} {team v : Nat} (hx : ρ.get x = .ofNat team) (h1 : 1 ≤ team) :
    Derives ρ (.caseNat (.let_ (.recNat (.var x) (.var x) (.succ (.var .here))) (.recNat (.var (.there x)) (.var .here) (.succ (.var .here)))) .nzero (.var .here)) (.ofNat v) ↔ v + 1 = 3 * team := by
  have sum (w : Val .nat) : Derives ρ (.let_ (.recNat (.var x) (.var x) (.succ (.var .here))) (.recNat (.var (.there x)) (.var .here) (.succ (.var .here)))) w ↔ w ⊑ .ofNat (team + team + team) := by
    have two := add_iff (z := .var x) hx (fun _ => by rw [Derives.var_iff, hx])
    have three := add_iff (ρ := .cons (.ofNat (team + team)) ρ) (x := .there x) (z := .var .here) hx (fun _ => Derives.var_iff) w
    rw [Derives.let_iff, ← three]
    exact ⟨fun ⟨u, hu, h⟩ => h.env_mono (.cons ((two u).mp hu) fun _ _ => .refl _), fun h => ⟨_, (two _).mpr (.refl _), h⟩⟩
  obtain ⟨k, hk⟩ : ∃ k, team + team + team = k + 1 := ⟨team + team + team - 1, by omega⟩
  rw [Derives.caseNat_iff, sum, hk]
  constructor
  · rintro (h | ⟨h, _⟩ | ⟨u, h, hd⟩)
    · have := Total.ofNat v; rw [h] at this; cases this
    · cases h
    · rw [sum, hk] at h
      have hd := Derives.var_iff.mp hd
      cases h with
      | succ h =>
        have := M50Numbers.ofNat_inj ((Total.ofNat v).le_eq (hd.trans h))
        omega
  · intro h
    have : v = k := by omega
    subst this
    exact .inr (.inr ⟨.ofNat v, (sum _).mpr (hk ▸ .refl _), .var (.refl _)⟩)

/-- The guards and the unknown of both queries, on plain numbers. -/
theorem bench {seats : Nat} {e : Tm [.nat, .nat] .nat} {v : Nat} :
    Derives (.cons (.ofNat seats) .nil) (.let_ .free (.guard (.atom .le [(Int.negSucc 0, .here)] (Int.ofNat 1)) (.guard (.atom .le [(Int.ofNat 1, .here), (Int.negSucc 0, .there .here)] (Int.ofNat 0)) e))) (.ofNat v) ↔
      ∃ team, 1 ≤ team ∧ team ≤ seats ∧ Derives (.cons (.ofNat team) (.cons (.ofNat seats) .nil)) e (.ofNat v) := by
  have hv : (Val.ofNat v : Val .nat) ≠ .bot := fun h => by have := Total.ofNat v; rw [h] at this; cases this
  have low (team : Nat) : Derives (.cons (.ofNat team) (.cons (.ofNat seats) .nil)) (.atom .le [(Int.negSucc 0, .here)] (Int.ofNat 1)) .one ↔ 1 ≤ team := by
    rw [Derives.atom_one_iff]
    simp only [linVal, Env.get, PairSound.num?_ofNat, Option.some.injEq, exists_eq_left', Source.Rel.test, decide_eq_true_eq, Int.ofNat_eq_natCast]
    exact ⟨fun h => by omega, fun h => by omega⟩
  have high (team : Nat) : Derives (.cons (.ofNat team) (.cons (.ofNat seats) .nil)) (.atom .le [(Int.ofNat 1, .here), (Int.negSucc 0, .there .here)] (Int.ofNat 0)) .one ↔ team ≤ seats := by
    rw [Derives.atom_one_iff]
    simp only [linVal, Env.get, PairSound.num?_ofNat, Option.some.injEq, exists_eq_left', Source.Rel.test, decide_eq_true_eq, Int.ofNat_eq_natCast]
    exact ⟨fun h => by omega, fun h => by omega⟩
  simp only [Derives.let_iff, Derives.guard_iff, hv, false_or]
  constructor
  · rintro ⟨t, _, h1, h2, h⟩
    obtain ⟨_, hs, _⟩ := Derives.atom_one_iff.mp h1
    obtain ⟨team, _, ht, _, _⟩ := M154Named.linVal_cons.mp hs
    change t = .ofNat team at ht
    subst ht
    exact ⟨team, (low _).mp h1, (high _).mp h2, h⟩
  · rintro ⟨team, h1, h2, h⟩; exact ⟨_, .free, (low _).mpr h1, (high _).mpr h2, h⟩

/-- **The games query on plain numbers.** -/
theorem games_iff (seats v : Nat) : Graph.selGraph games.sel games.body (.ofNat seats, ()) (.ofNat v) ↔ ∃ team, 1 ≤ team ∧ team ≤ seats ∧ (v = team + team ∨ v + 1 = 3 * team) := by
  refine (games.source _ ⟨Total.ofNat _, trivial⟩ _).trans ((Graph.selGraph_iff_fixed games.opened _ _).symm.trans ((and_iff_right (Total.ofNat v)).trans (bench.trans ?_)))
  refine exists_congr fun team => and_congr_right fun h1 => and_congr_right fun _ => ?_
  rw [Derives.choice_iff, referee rfl h1, add_iff rfl fun _ => Derives.var_iff]
  exact or_congr_left ⟨fun h => M50Numbers.ofNat_inj ((Total.ofNat v).le_eq h), fun h => h ▸ .refl _⟩

/-- **The two queries of the page have the same results at every number of seats.** -/
theorem games_ruled (seats v : Nat) : Graph.selGraph games.sel games.body (.ofNat seats, ()) (.ofNat v) ↔ Graph.selGraph ruled.sel ruled.body (.ofNat seats, ()) (.ofNat v) := by
  rw [games_iff, ruled.graph_iff]
  constructor
  · rintro ⟨team, h1, h2, h | h⟩
    · exact ⟨team, 0, h1, h2, .inl h⟩
    · exact ⟨team, v, h1, h2, .inr ⟨h, rfl⟩⟩
  · rintro ⟨team, rest, h1, h2, h | ⟨h, rfl⟩⟩
    · exact ⟨team, h1, h2, .inl h⟩
    · exact ⟨team, h1, h2, .inr h⟩

/-! ## Two matches on one number

Both have the same predecessor. So the result is 5 at `n = 0` and `2·n - 1` otherwise, and never an even number. A new predecessor for each `match` would give 4. -/

@[logic] def twice : N :=
  let limit : N := free
  let n : N := free
  atom!(n ≤ limit) &> add (match n with | .zero => .succ (.succ .zero) | .succ p => p) (match n with | .zero => .succ (.succ (.succ .zero)) | .succ p => .succ p)

/--
info: Cleap.Tests.M226Tests.twice: a graph with a case for each value
alternative 1 of 2: number 1 is 0
alternative 2 of 2: number 1 is a successor
-/
#guard_msgs in
#m226_graph twice public limit
#guard_msgs (drop info) in
#logic_neg_table twice rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: has a result: 7, by alternative 2 of 2, with unknown 1 = 4 and unknown 2 = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.reply (Request.value (twice.input 6) (.ofNat 7)) ⟨0, defaultSchedule, 2⟩
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  the requested value: 5 ≤ 4
alternative 2 of 2, since these can't hold together:
  the requested value: 2·unknown 2 + 1 ≤ 4
  the requested value: 4 ≤ 2·unknown 2 + 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find twice.reply (Request.value (twice.input 6) (.ofNat 4)) ⟨0, defaultSchedule, 2⟩
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 2, since these can't hold together:
  the requested value: 7 ≤ 5
alternative 2 of 2, since these can't hold together:
  guard 1: unknown 2 + 1 ≤ unknown 1
  guard 2: unknown 1 ≤ 2
  the requested value: 7 ≤ 2·unknown 2 + 1
limit, for the result 7: exactly 2 more is enough (4), by alternative 2 of 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := limit) twice.reply (Request.value (twice.input 2) (.ofNat 7)) ⟨0, defaultSchedule, 2⟩

/-! ## A predecessor that can't be

`n` is 0, and only a successor has a result. The case of the successor is there, and its guards exclude it. -/

@[logic] def never : N :=
  let limit : N := free
  let n : N := free
  atom!(n ≤ limit) &> atom!(n = 0) &> (match n with | .zero => Logic.failed | .succ p => p)

/--
info: Cleap.Tests.M226Tests.never: a graph with a case for each value
alternative 1 of 2: number 1 is 0
alternative 2 of 2: number 1 is a successor
-/
#guard_msgs in
#m226_graph never public limit
#guard_msgs (drop info) in
#logic_neg_table never rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: no result at this input, since no alternative has one:
alternative 1 of 2, since these can't hold together:
  guard 4: 1 ≤ 0
alternative 2 of 2, since these can't hold together:
  guard 1: unknown 2 + 1 ≤ unknown 1
  guard 3: unknown 1 ≤ 0
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find never.replyAny (Request.any (never.input 3)) ⟨0, defaultSchedule, 2⟩
/--
info: certified: no result at this input, by the rule alternatives (tree alternatives(guardsClash(guard 4, private numbers at least 0), guardsClash(guard 3, private numbers at least 1, 0)); every total output excluded)
reason: none of the 2 alternatives has a result:
  alternative 1 (left): no result, since guard 4 fails at private numbers 0 and above, where the other guards allow nothing smaller
  alternative 2 (right): no result, since guard 3 fails at private numbers 1, 0 and above, where the other guards allow nothing smaller
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show never.replyAny (Request.any (never.input 3)) ⟨0, defaultSchedule, 2⟩

/-! ## A match inside a match, and on an input -/

@[logic] def nested : N :=
  let n : N := free
  (match n with | .zero => .succ .zero | .succ .zero => .succ (.succ .zero) | .succ (.succ w) => .succ (.succ (.succ w)))

/--
info: Cleap.Tests.M226Tests.nested: a graph with a case for each value
alternative 1 of 3: number 1 is 0
alternative 2 of 3: number 1 is a successor, number 2 is 0
alternative 3 of 3: number 1 is a successor, number 2 is a successor
-/
#guard_msgs in
#m226_graph nested public n
#guard_msgs (drop info) in
#logic_neg_table nested rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: has a result: 7, by alternative 3 of 3, with unknown 1 = 5 and unknown 2 = 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find nested.reply (Request.value (nested.input 6) (.ofNat 7)) ⟨0, defaultSchedule, 2⟩
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  guard 1: 1 ≤ 0
alternative 2 of 3, since these can't hold together:
  the requested value: 7 ≤ 2
alternative 3 of 3, since these can't hold together:
  guard 1: unknown 2 + 1 ≤ unknown 1
  guard 2: unknown 1 ≤ 0
n, for the result 7: exactly 5 more is enough (6), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := n) nested.reply (Request.value (nested.input 1) (.ofNat 7)) ⟨0, defaultSchedule, 2⟩

/-! ## A branch with an unknown of its own, and a second match only there -/

@[logic] def within : N :=
  let limit : N := free
  let n : N := free
  atom!(n ≤ limit) &>
    (match n with
      | .zero => .zero
      | .succ p => let k : N := free; atom!(k ≤ p) &> (match k with | .zero => .succ .zero | .succ r => add p r))

/--
info: Cleap.Tests.M226Tests.within: a graph with a case for each value
alternative 1 of 3: number 1 is 0
alternative 2 of 3: number 1 is a successor, number 2 is 0
alternative 3 of 3: number 1 is a successor, number 2 is a successor
-/
#guard_msgs in
#m226_graph within public limit
#guard_msgs (drop info) in
#logic_neg_table within rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: has a result: 5, by alternative 3 of 3, with unknown 1 = 4, unknown 2 = 3, unknown 3 = 3 and unknown 4 = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find within.reply (Request.value (within.input 4) (.ofNat 5)) ⟨0, defaultSchedule, 2⟩
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 3, since these can't hold together:
  the requested value: 8 ≤ 0
alternative 2 of 3, since these can't hold together:
  the requested value: 8 ≤ 1
alternative 3 of 3, since these can't hold together:
  guard 1: unknown 2 + 1 ≤ unknown 1
  guard 2: unknown 1 ≤ 4
  guard 3: unknown 4 + 1 ≤ unknown 3
  guard 4: unknown 3 ≤ unknown 2
  the requested value: 8 ≤ unknown 2 + unknown 4
limit, for the result 8: exactly 2 more is enough (6), by alternative 3 of 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := limit) within.reply (Request.value (within.input 4) (.ofNat 8)) ⟨0, defaultSchedule, 2⟩

/-! ## Names that are only matched on, and a `match` inside a sum

`y` has a guard of its own, and the query looks only at its constructor. In the sum the branch for 0 has a guard, and the other one fails. So `M226Front.front` has to bring all of them in front. -/

@[logic] def behind : N :=
  let limit : N := free
  let n : N := free
  let y : N := atom!(2 ≤ n) &> .succ n
  atom!(n ≤ limit) &> add (match y with | .zero => .zero | .succ _ => .succ .zero) (match limit with | .zero => Logic.failed | .succ r => atom!(3 ≤ r) &> n)

/--
info: Cleap.Tests.M226Tests.behind: a graph with a case for each value
alternative 1 of 4: number 1 is 0, number 2 is 0
alternative 2 of 4: number 1 is 0, number 2 is a successor
alternative 3 of 4: number 1 is a successor, number 2 is 0
alternative 4 of 4: number 1 is a successor, number 2 is a successor
-/
#guard_msgs in
#m226_graph behind public limit
#guard_msgs (drop info) in
#logic_neg_table behind rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: has a result: 3, by alternative 4 of 4, with unknown 1 = 4, unknown 2 = 2 and unknown 3 = 2
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find behind.reply (Request.value (behind.input 5) (.ofNat 3)) ⟨0, defaultSchedule, 2⟩
/--
info: this value is excluded, since no alternative has it:
alternative 1 of 4, since these can't hold together:
  guard 1: 2 ≤ 0
alternative 2 of 4, since these can't hold together:
  guard 1: 2 ≤ 0
alternative 3 of 4, since these can't hold together:
  guard 2: 2 ≤ unknown 2
  guard 3: unknown 2 + 1 ≤ 0
alternative 4 of 4, since these can't hold together:
  guard 1: unknown 1 ≤ 1
  guard 5: 3 ≤ unknown 1
limit, for the result 3: exactly 2 more is enough (4), by alternative 4 of 4
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := limit) behind.reply (Request.value (behind.input 2) (.ofNat 3)) ⟨0, defaultSchedule, 2⟩

/-! ## A choice that is read only in part

The second way is a product, which no reader reads. It stays open, and nothing is claimed of the whole. -/

@[logic] def times (a : N) : N → N
  | .zero => .zero
  | .succ b => add a (times a b)

@[logic] def partly : N :=
  let limit : N := free
  let n : N := free
  atom!(n ≤ limit) &> ((match n with | .zero => .zero | .succ p => p) <|> times n n)

/--
info: Cleap.Tests.M226Tests.partly: a graph with a case for each value
alternative 1 of 3: alternative 1 of the query's 2, number 1 is 0
alternative 2 of 3: alternative 1 of the query's 2, number 1 is a successor
alternative 3 of 3: alternative 2 of the query's 2
-/
#guard_msgs in
#m226_graph partly public limit
#guard_msgs (drop info) in
#logic_neg_table partly rules [guardAtom, letFree, guardsClash, alternatives]
/--
info: has a result: 3, by alternative 2 of 3, with unknown 1 = 4 and unknown 2 = 3
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find partly.reply (Request.value (partly.input 4) (.ofNat 3)) ⟨0, defaultSchedule, 2⟩
/--
info: undecided by the fast search:
alternative 1 of 3 hasn't this value, since these can't hold together (checked by the kernel):
  the requested value: 7 ≤ 0
alternative 2 of 3 hasn't this value, since these can't hold together (checked by the kernel):
  guard 1: unknown 2 + 1 ≤ unknown 1
  guard 2: unknown 1 ≤ 4
  the requested value: 7 ≤ unknown 2
alternative 3 of 3 is open, since it isn't a plain list of guards with a sum as its result
asked the query's table, as `#logic_neg_show` does, since not every alternative is decided:
unanswered: no rule of the table applies (the checker is exact for the table at this input)
reason: alternative 3 is undecided: the result is not read (a sum of numbers that reads one private unknown, or each of two once)
cuts of the round, beside the outcome: budget cut at stage 2
limit, for the result 7: the fast search hasn't decided about 4 itself; 4 more is enough (8), by alternative 2 of 3; whether a smaller change is enough is undecided, since alternative 3 of 3 is open from 5 up to 7 (it isn't a plain list of guards with a sum as its result); whether less helps is undecided, since alternative 3 of 3 is open from 3 down to 0 (it isn't a plain list of guards with a sum as its result)
-/
#guard_msgs in
#logic_neg_find (changing := limit) partly.reply (Request.value (partly.input 4) (.ofNat 7)) ⟨0, defaultSchedule, 2⟩

/-! ## More than eight cases

Four numbers have sixteen cases. So the body stays as it was written, and the readers say that they don't read it. -/

@[logic] def many : N :=
  let limit : N := free
  let a : N := free
  let b : N := free
  let c : N := free
  let d : N := free
  atom!(a ≤ limit) &> add (match a with | .zero => .zero | .succ p => p)
    (add (match b with | .zero => .zero | .succ p => p) (add (match c with | .zero => .zero | .succ p => p) (match d with | .zero => .zero | .succ p => p)))

/--
info: Cleap.Tests.M226Tests.many: a graph of the query as it was written, since it has 16 alternatives and the search reads 8
-/
#guard_msgs in
#m226_graph many public limit
example : many.body = many.written := rfl

/-! ## Where no total number is there

The name's value is the successor of nothing. Its `match` can take the successor's branch all the same, and the result there is 0. The guard `x = p + 1` would lose it, so the `match` stays. -/

/-- `let x := succ failed; match x with | 0 => 1 | succ _ => 0`. -/
def hollow : Tm [] .nat := .let_ (.succ .failed) (.caseNat (.var .here) (.succ .nzero) .nzero)

example : Derives .nil hollow (.ofNat 0) := .let_ (.succ .bot) (.caseSucc (.var (.refl _)) .nzero)
example : full (inputs []) (.succ .failed : Tm [] .nat) = false := rfl
example : (cases (inputs []) most [] (name hollow)).map (·.1) = [[]] := rfl
example : Derives .nil (split hollow) (.ofNat 0) := (split_iff hollow (fun _ x => nomatch x) (Total.ofNat 0)).mpr (.let_ (.succ .bot) (.caseSucc (.var (.refl _)) .nzero))
/-- The case of the successor by itself would have no result. -/
example (v : Val .nat) (hv : Total v) : ¬ Derives .nil (.let_ (.succ .failed) (succAt .here (.caseNat (.var .here) (.succ .nzero) .nzero))) v := by
  intro h
  obtain ⟨u, hu, h⟩ := Derives.let_iff.mp h
  obtain ⟨⟨w, hw, hx⟩, _⟩ := (succAt_iff hv).mp h
  cases hx
  rcases Derives.succ_iff.mp hu with h | ⟨_, h, hd⟩
  · cases h
  · cases h
    cases Derives.failed_iff.mp hd
    cases hw

/-! ## What the proofs use -/

/--
info: 'Cleap.Bridge.M226Number.split_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M226Number.split_iff
/--
info: 'Cleap.Tests.M226Tests.games.source' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms games.source
/--
info: 'Cleap.Tests.M226Tests.games_ruled' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms games_ruled

end Cleap.Tests.M226Tests
