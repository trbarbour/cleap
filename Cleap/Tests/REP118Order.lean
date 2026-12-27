import Cleap.Bridge.REP118Faces
import Cleap.Tests.REP109Seven

/-!
# Cleap.Tests.REP118Order: the tight parts for seven fields, and small tables (step REP118)

doc/TASK-LEAN-AFTER-1147.md; results in doc/reports/REPORT-REP118.md.

* **`seven`** (an importing client): 1,959 tails for seven fields whose two extra lists have four fields or more each. After one
  renaming all pairs run along `0 1 2 3 4 5 6`, and each part without a whole extra list is a tight table in normal form.
* `sizes`: how many parts with six fields and how many with five there are, for each of the review's seven shapes.
  **`nine`**: the shape (4, 4, 1), for any fields. `nine_parts`: the nine for one choice of the two lists. Leaving out any
  other two fields doesn't do (`others`).
* Five fields, where such tables exist. `long_line`: two lists with four fields each. `split`: a table with a part of
  `cross`. `split_counted`: which of its parts are tight, found by counting. That is what `split_parts` says without counting.
* **Four fields are needed.** `three_cycle`: a table for three fields with one absent list of three. Its pairs are a cycle.
  **`cycle`**: a table for five fields in which no tail can be left out. One absent list has four fields and the other
  three, and the pairs of these three are a cycle. `two_ways`: a list with two fields that is there leaves both orders of
  its pair.
-/

namespace Cleap.Tests.REP118Order

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.FieldsEnv.Extra (clean)
open Cleap.Tests.REP100Cases (table counts counts_iff Settled)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Seven fields -/

/-- **1,959 tails with two long extra lists.** One renaming `f` is enough for all tight parts. -/
theorem seven {ws : List (List (Fin 7))} {p q : List (Fin 7)} (h : Residue ws (digits 7) p q) (hp : 4 ≤ p.length)
    (hq : 4 ≤ q.length) : ∃ f : Fin 7 → Fin 7, (∀ x y, f x = f y → x = y) ∧
      let vs := ws.map (List.map f)
      Rest.Surplus vs (digits 7) [p.map f, q.map f] ∧ Runs vs (digits 7) ∧
        ∀ ts : List (Fin 7), ts.Sublist (digits 7) → 2 ≤ ts.length → (¬ ∀ x ∈ p, f x ∈ ts) → (¬ ∀ x ∈ q, f x ∈ ts) →
          Tight (keep ts vs) ts ∧ Runs (keep ts vs) ts := by
  have hn : (digits 7).Nodup := List.nodup_finRange 7
  have both {P : List (Fin 7) → Prop} (a : P p) (b : P q) : ∀ r ∈ [p, q], P r := fun r hr =>
    (List.mem_cons.mp hr).elim (· ▸ a) fun hr => List.mem_singleton.mp hr ▸ b
  obtain ⟨S, _, R, _, T⟩ := normal_parts h.surplus hn h.empty (both h.hp.2 h.hq.2) (both ⟨h.hp.1, hp⟩ ⟨h.hq.1, hq⟩)
  refine ⟨rename ws (digits 7), move_inj (arrange_perm ws _) hn, S, R, fun ts hs h₂ np nq => T ts hs h₂ fun r hr a => ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact np fun x hx => a _ (List.mem_map_of_mem hx)
  · cases List.mem_singleton.mp hr
    exact nq fun x hx => a _ (List.mem_map_of_mem hx)

/-- The review's shapes: the two lengths and the number of common fields. -/
def shapes : List (Nat × Nat × Nat) := [(4, 4, 1), (4, 4, 2), (4, 4, 3), (5, 4, 2), (5, 4, 3), (5, 5, 3), (6, 4, 3)]

/-- Two lists of numbers with this shape. -/
def sample (s : Nat × Nat × Nat) : List Nat × List Nat :=
  (List.range s.1, List.range s.2.2 ++ (List.range (s.2.1 - s.2.2)).map (· + s.1))

/-- **How many tight parts there are with six fields, and how many with five that lie in none of these.** -/
theorem sizes : shapes.map (fun s => ((common (sample s).1 (sample s).2).length,
    (cross (List.range 7) (sample s).1 (sample s).2).length)) =
      [(1, 9), (2, 4), (3, 1), (2, 6), (3, 2), (3, 4), (3, 3)] ∧
    shapes.all (fun s => (sample s).1.length == s.1 && (sample s).2.length == s.2.1 &&
      ((sample s).1 ++ (sample s).2).all (· < 7) && decide (sample s).1.Nodup && decide (sample s).2.Nodup) = true := by
  decide +kernel

/-- **The shape (4, 4, 1)**: one tight part with six fields, and nine different ones with five. -/
theorem nine {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α} (S : Rest.Surplus ws xs [p, q]) (hn : xs.Nodup)
    (h₇ : xs.length = 7) (ho : [] ∈ ws) (hp : p.Nodup ∧ ∀ x ∈ p, x ∈ xs) (hq : q.Nodup ∧ ∀ x ∈ q, x ∈ xs)
    (lp : p.length = 4) (lq : q.length = 4) (c : (common p q).length = 1) :
    (∃ m, common p q = [m] ∧ (without m xs).length = 6 ∧ Tight (keep (without m xs) ws) (without m xs)) ∧
      (cross xs p q).length = 9 ∧ (cross xs p q).Nodup ∧
        ∀ ts ∈ cross xs p q, ts.length = 5 ∧ Tight (keep ts ws) ts := by
  obtain ⟨m, hm⟩ := List.length_eq_one_iff.mp c
  have mm : m ∈ common p q := hm ▸ List.mem_cons_self
  have a := only_length (p := p) (q := q)
  have swap : (common q p).length = 1 := by
    rw [← c]
    refine (Extra.same_perm (hp.1.sublist List.filter_sublist) (hq.1.sublist List.filter_sublist) fun x => ?_).length_eq
    exact mem_common.trans (and_comm.trans mem_common.symm)
  have b := only_length (p := q) (q := p)
  refine ⟨⟨m, hm, ?_, common_tight S hn (by rw [h₇]; decide) ho hp.2 hq.2 m mm⟩, ?_, cross_nodup hp.1 hq.1 hp.2 hq.2, fun ts h => ?_⟩
  · have := without_length hn (hp.2 m (mem_common.mp mm).1); omega
  · rw [cross_length, show (only p q).length = 3 by omega, show (only q p).length = 3 by omega]
  · obtain ⟨_, l, t⟩ := cross_tight S hn (by rw [h₇]; decide) ho hp.2 hq.2 ts h
    exact ⟨by omega, t⟩

/-- The nine for `0 1 2 3` and `3 4 5 6`. -/
theorem nine_parts : common [0, 1, 2, 3] ([3, 4, 5, 6] : List (Fin 7)) = [3] ∧
    cross (digits 7) [0, 1, 2, 3] [3, 4, 5, 6] =
      [[1, 2, 3, 5, 6], [1, 2, 3, 4, 6], [1, 2, 3, 4, 5], [0, 2, 3, 5, 6], [0, 2, 3, 4, 6], [0, 2, 3, 4, 5],
        [0, 1, 3, 5, 6], [0, 1, 3, 4, 6], [0, 1, 3, 4, 5]] := by decide +kernel

/-- **Two fields that only one of the lists has don't do**: the other list is left. The part without them isn't tight. -/
theorem others {ws : List (List (Fin 7))} (S : Rest.Surplus ws (digits 7) [[0, 1, 2, 3], [3, 4, 5, 6]]) (ho : [] ∈ ws) :
    ¬ Tight (keep [2, 3, 4, 5, 6] ws) [2, 3, 4, 5, 6] := fun t =>
  (keep_tight S (List.nodup_finRange 7) ho (by decide) (fun x _ => List.mem_finRange x) (by decide)).mp t _
    (List.mem_cons_of_mem _ List.mem_cons_self) (by decide)

/-! ## Five fields -/

/- `scripts/rep118/tables.py` finds and counts these tables. Nothing here depends on that. -/

/-- **Two lists with four fields each** (step REP109's table): the pairs run along one listing. -/
theorem long_line : Line REP109Seven.longTable (digits 5) ∧ arrange REP109Seven.longTable (digits 5) = [0, 1, 4, 3, 2] ∧
    Runs REP109Seven.longTable [0, 1, 4, 3, 2] :=
  have S : Rest.Surplus REP109Seven.longTable (digits 5) [[0, 1, 2, 3], [1, 0, 3, 2]] := counts_iff (by decide +kernel)
  have L := S.line (List.nodup_finRange 5) (by decide +kernel) (by decide)
  have e : arrange REP109Seven.longTable (digits 5) = [0, 1, 4, 3, 2] := by decide +kernel
  ⟨L, e, e ▸ L.runs (List.nodup_finRange 5) fun _ h => h⟩

def splitTable : List (List (Fin 5)) := table [
  0, 21, 31, 32, 41, 42, 43, 51, 52, 53, 54, 123, 124, 125, 134, 135, 145, 234, 235, 245, 345, 1423, 1523, 2134, 2135,
  2154, 2431, 2531, 3124, 3125, 3154, 3254, 3421, 3521, 4132, 4152, 4153, 4251, 4253, 4351, 4352, 5132, 5142, 5143,
  5241, 5243, 5341, 5342, 12435, 12534, 13425, 13524, 15432, 21453, 23415, 23514, 25413, 31452, 32451, 35412, 41235,
  43215, 45213, 45312, 51234, 53214, 54231]

/-- **Three common fields, and one more in each list.** No tail can be left out. -/
theorem split : Settled splitTable [0, 1, 2, 3] [0, 1, 2, 4] ∧ [0, 1, 2, 3] ∉ splitTable ∧ [0, 1, 2, 4] ∉ splitTable :=
  have a : [0, 1, 2, 3] ∉ splitTable ∧ [0, 1, 2, 4] ∉ splitTable := by decide +kernel
  ⟨REP100Cases.settled (by decide +kernel) (by decide +kernel) (by decide +kernel) (.inl a), a⟩

/-- The tight parts by the theorem: three with four fields, and one with three. -/
theorem split_parts : (∀ m ∈ [0, 1, 2], Tight (keep (without m (digits 5)) splitTable) (without m (digits 5))) ∧
    cross (digits 5) [0, 1, 2, 3] [0, 1, 2, 4] = [[0, 1, 2]] ∧ Tight (keep [0, 1, 2] splitTable) [0, 1, 2] :=
  have S := split.1.surplus
  have ho := split.1.two.passes.1
  have hn : (digits 5).Nodup := List.nodup_finRange 5
  have all (r : List (Fin 5)) : ∀ x ∈ r, x ∈ digits 5 := fun x _ => List.mem_finRange x
  have e : cross (digits 5) [0, 1, 2, 3] [0, 1, 2, 4] = [[0, 1, 2]] := by decide +kernel
  ⟨common_tight S hn (by decide) ho (all _) (all _), e,
    (cross_tight S hn (by decide) ho (all _) (all _) _ (e ▸ List.mem_cons_self)).2.2⟩

/-- **The same by counting**, for all parts with two fields or more. The tight ones are those that lack a field of each list. -/
theorem split_counted : ((parts (digits 5)).filter fun ts => decide (2 ≤ ts.length)).all (fun ts =>
    (quick (keep ts splitTable) ts && decide ((keep ts splitTable).length ≤ low ts.length)) ==
      !(([0, 1, 2, 3] : List (Fin 5)).all (ts.contains ·) || ([0, 1, 2, 4] : List (Fin 5)).all (ts.contains ·))) = true := by
  decide +kernel

/-! ## Lists that are too short -/

/-- What is checked for a table with three fields. -/
def three (ws rs : List (List (Fin 3))) : Bool := ws.all (fun w => decide w.Nodup) &&
  (digits 3).all fun m => REP84Supports.uses (ws.map (without m)) (rs.map (without m) ++ Extra.targets (digits 3) m)

theorem three_iff {ws rs : List (List (Fin 3))} (h : three ws rs = true) : Rest.Surplus ws (digits 3) rs :=
  have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  ⟨fun w hw => of_decide_eq_true (List.all_eq_true.mp h₁ w hw), fun _ _ x _ => List.mem_finRange x,
    fun m hm => REP84Supports.uses_perm (List.all_eq_true.mp h₂ m hm)⟩

/-- **One absent list with three fields.** The pairs `0 1`, `1 2` and `2 0` are a cycle. The part with all three isn't tight, since
the list lies in it. -/
theorem three_cycle : let ws : List (List (Fin 3)) := [[], [0, 1], [1, 2], [2, 0], [0, 2, 1], [1, 0, 2]]
    Rest.Surplus ws (digits 3) [[0, 1, 2]] ∧ [0, 1, 2] ∉ ws ∧ ¬ Line ws (digits 3) :=
  ⟨three_iff (by decide +kernel), by decide, fun L =>
    absurd (L.trans 0 (by decide) 1 (by decide) 2 (by decide) (by decide) (by decide)) (by decide)⟩

/-- **A list with two fields** that is in the table: both orders of this pair are there. -/
theorem two_ways : let ws : List (List (Fin 3)) := [[], [0, 1], [0, 2], [1, 0], [1, 2], [2, 0, 1]]
    Rest.Surplus ws (digits 3) [[0, 1]] ∧ [0, 1] ∈ ws ∧ [1, 0] ∈ ws :=
  ⟨three_iff (by decide +kernel), by decide, by decide⟩

def cycleTable : List (List (Fin 5)) := table [
  0, 12, 23, 31, 41, 42, 43, 51, 52, 53, 54, 132, 134, 135, 145, 213, 214, 215, 245, 324, 325, 345, 1243, 1253, 1254,
  1452, 2341, 2351, 2451, 2543, 3142, 3152, 3154, 3542, 4123, 4125, 4153, 4235, 4321, 4351, 4532, 5123, 5124, 5143,
  5234, 5321, 5341, 5421, 12345, 14325, 15324, 15423, 21354, 21453, 24315, 25314, 31245, 32541, 34215, 34512, 35214,
  41352, 42513, 45231, 51342, 52413, 54312]

/-- **One list with three fields and one with four isn't enough.** Both are absent, and no tail can be left out. The pairs have
no order. -/
theorem cycle : Settled cycleTable [0, 1, 2] [0, 1, 3, 4] ∧ [0, 1, 2] ∉ cycleTable ∧ [0, 1, 3, 4] ∉ cycleTable ∧
    ([0, 1] ∈ cycleTable ∧ [1, 2] ∈ cycleTable ∧ [2, 0] ∈ cycleTable) ∧ ¬ Line cycleTable (digits 5) ∧
      ∀ ys : List (Fin 5), ys.Perm (digits 5) → ¬ Runs cycleTable ys := by
  have a : [0, 1, 2] ∉ cycleTable ∧ [0, 1, 3, 4] ∉ cycleTable := by decide +kernel
  have b : [0, 1] ∈ cycleTable ∧ [1, 2] ∈ cycleTable ∧ [2, 0] ∈ cycleTable := by decide +kernel
  have c : [1, 0] ∉ cycleTable ∧ [2, 1] ∉ cycleTable ∧ [0, 2] ∉ cycleTable := by decide +kernel
  refine ⟨REP100Cases.settled (by decide +kernel) (by decide +kernel) (by decide +kernel) (.inl a), a.1, a.2, b, fun L => ?_,
    fun ys hy R => ?_⟩
  · exact c.2.2 (L.trans 0 (List.mem_finRange _) 1 (List.mem_finRange _) 2 (List.mem_finRange _) b.1 b.2.1)
  · -- In a listing one of the three comes first.
    have all : ∀ ys : List (Fin 5), Runs cycleTable ys → 0 ∈ ys → 1 ∈ ys → 2 ∈ ys → False := by
      intro ys
      induction ys with
      | nil => exact fun _ h => nomatch h
      | cons y ys ih =>
        intro R h₀ h₁ h₂
        obtain ⟨r, R⟩ := List.pairwise_cons.mp R
        rcases List.mem_cons.mp h₀ with rfl | t₀
        · exact c.2.2 (r 2 ((List.mem_cons.mp h₂).resolve_left (by decide)))
        rcases List.mem_cons.mp h₁ with rfl | t₁
        · exact c.1 (r 0 ((List.mem_cons.mp h₀).resolve_left (by decide)))
        rcases List.mem_cons.mp h₂ with rfl | t₂
        · exact c.2.1 (r 1 ((List.mem_cons.mp h₁).resolve_left (by decide)))
        · exact ih R t₀ t₁ t₂
    have m (x : Fin 5) : x ∈ ys := hy.mem_iff.mpr (List.mem_finRange x)
    exact all ys R (m 0) (m 1) (m 2)

/-- Other lists, or a table without one of its tails, are refused. -/
theorem wrong : counts cycleTable [[0, 1, 2], [0, 1, 4, 3]] = false ∧ counts splitTable [[0, 1, 2, 3], [0, 1, 4, 2]] = false ∧
    counts (cycleTable.drop 1) [[0, 1, 2], [0, 1, 3, 4]] = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.keep_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.keep_tight
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.few_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.few_tight
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.three_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.three_tight
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.two_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.two_mem
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.pair_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.pair_ne
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.line
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.line_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.line_three
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Line.place_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Line.place_runs
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Line.runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Line.runs
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Line.unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Line.unique
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.runs_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.runs_keep
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.common_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.common_order
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.normal_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.normal_parts
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.mem_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.mem_only
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.only_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.only_length
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.mem_picks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.mem_picks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.cross_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.cross_length
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.mem_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.mem_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.cross_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.cross_nodup
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.two_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.two_length
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.cross_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.cross_tight
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.tight_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.tight_covers
/-- info: 'Cleap.Tests.REP118Order.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.seven
/-- info: 'Cleap.Tests.REP118Order.sizes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.sizes
/-- info: 'Cleap.Tests.REP118Order.nine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.nine
/-- info: 'Cleap.Tests.REP118Order.nine_parts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.nine_parts
/-- info: 'Cleap.Tests.REP118Order.others' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.others
/-- info: 'Cleap.Tests.REP118Order.long_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.long_line
/-- info: 'Cleap.Tests.REP118Order.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.split
/-- info: 'Cleap.Tests.REP118Order.split_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.split_parts
/-- info: 'Cleap.Tests.REP118Order.split_counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.split_counted
/-- info: 'Cleap.Tests.REP118Order.three_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.three_iff
/-- info: 'Cleap.Tests.REP118Order.three_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.three_cycle
/-- info: 'Cleap.Tests.REP118Order.two_ways' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.two_ways
/-- info: 'Cleap.Tests.REP118Order.cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.cycle
/-- info: 'Cleap.Tests.REP118Order.wrong' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP118Order.wrong
