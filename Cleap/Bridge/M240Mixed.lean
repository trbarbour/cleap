import Cleap.Bridge.M229Handover
import Cleap.Bridge.M230Rounds
import Cleap.Bridge.M231Rounds

/-!
# Cleap.Bridge.M240Mixed: the steps of the first half of the command's search, where some unknowns have a limit and some don't (step M240, an experiment)

doc/TASK-LEAN-AFTER-1763.md M240; doc/reports/REPORT-M240.md. Step M229 counts the steps of `#logic_neg_find`'s first half from the request alone, if every unknown grows for ever. Here an unknown may have a largest value instead.

* `bound_floor`: the fact of a bound is `j ≤ q`, where `q` is the largest value rounded down, and not less. With step M230's `bound_exact` this leaves for `q` only the numbers between two that are known beforehand.
* `Goes`: what is asked of each unknown, a direction or two such numbers. `Mixed`: what is asked of the guards. All rows that a round can add are in one list, `extra`.
* `most`: **the steps of `k` rounds**, if the facts can't be more than `top`. It is never more than step M229's `total` (`most_total`), and smaller where the limit on the rounds ends the search.
* `Mixed.handed`: **the first half uses at most `most` steps, however it ends and whatever its limits are.** No run is assumed.
* `Mixed.accepted`, `Mixed.twice`: the theorems of steps M222 and M231 on the command, without their premise on a run.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M240Mixed

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M30Bound (Tab Eqn State implied start push lowest tryPoint)
open Cleap.Bridge.M41Pair (Direction)
open Cleap.Bridge.M46Allow (largest)
open Cleap.Bridge.M83Sums (firstHalf)
open Cleap.Bridge.M92Joint (Limits Inner Notes Kept)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M204Bound
open Cleap.Bridge.M213Fact
open Cleap.Bridge.M213Replay (fact)
open Cleap.Bridge.M213Second (kept_add walk_count side_cap)
open Cleap.Bridge.M222Later (Pairs Limited handed stepsFor cost sumsOf)
open Cleap.Bridge.M222Sum (Seat amount)
open Cleap.Bridge.M223Rounds (top)
open Cleap.Bridge.M223Steps (way way_mono)
open Cleap.Bridge.M229Handover (round total)
open Cleap.Bridge.M229Steps
open Cleap.Bridge.M230First (bound_exact)
open Cleap.Bridge.M230Rounds (add_cases cap_largest)
open Cleap.Bridge.AbsCases (unit)

variable {ν μ : Type} {n j : Nat} {gs : List Con} {st st₀ : State} {u : Tab} {lifted : List Nat} {extra : List Row}

/-! ## The fact of a bound, from below -/

/-- The row `j ≤ q` that a sum's division makes says no less than the equation: its largest value is below `q + 1`. -/
theorem raw_floor {den const : Int} {r : Row} {q : Nat} (h : Raw n j den const r) (pos : 0 < den)
    (e : (if (r.1.getD j 0).toNat ≤ 1 then r else divide (r.1.getD j 0).toNat r) = cap n j q) : const < (q + 1 : Int) * den := by
  obtain ⟨g, hg, hs⟩ := h.scale
  have hg : (0 : Int) < g := Int.ofNat_lt.mpr hg
  have h1 : (g : Int) * r.1.getD j 0 = den := by
    have := hs (j + 1)
    rwa [ite_eq_left rfl, show e0 (j + 1) = 0 from rfl, Int.mul_zero, Int.sub_zero] at this
  have h2 : (g : Int) * r.2 = -const := by
    have := hs 0
    rw [ite_eq_right (Nat.succ_ne_zero j).symm, show e0 0 = 1 from rfl, Int.mul_one, Int.zero_sub] at this
    exact this
  have hd : 0 < r.1.getD j 0 := Int.not_le.mp fun c => by have := Int.mul_nonneg (Int.le_of_lt hg) (Int.neg_nonneg_of_nonpos c); rw [Int.mul_neg] at this; omega
  have h3 : -r.2 < (q + 1 : Int) * r.1.getD j 0 := by
    have e := congrArg Prod.snd e
    split at e
    · have e : r.2 = -(q : Int) := e
      have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ r.1.getD j 0 by omega) (show (0 : Int) ≤ (q : Int) + 1 by omega)
      omega
    · have e : -(-r.2 / ((r.1.getD j 0).toNat : Int)) = -(q : Int) := e
      rw [Int.toNat_of_nonneg (Int.le_of_lt hd)] at e
      have := Int.lt_mul_ediv_self_add (x := -r.2) hd
      rw [show -r.2 / r.1.getD j 0 = q by omega] at this
      rw [Int.add_mul, Int.one_mul, Int.mul_comm]; exact this
  have := Int.mul_lt_mul_of_pos_left h3 hg
  rw [Int.mul_neg, h2, Int.neg_neg, Int.mul_left_comm, h1] at this
  exact this

/-- **The number of a bound is no less than the largest value rounded down.** `st₀` is the state that the round began with. -/
theorem bound_floor (told : Told n gs st) (long : Longer st₀ st) (S : Stand n gs st₀ u) (hj : j < n) {r : Eqn} (hr : r ∈ u.eqns) (ho : r.owner = .unknown j) (none_ : u.enters r (· < 0) = none)
    {ls : List Line} {x : Src × Row} (e : fact n gs st.lines (lowest (u.parts r)) (fun row => (row.1.getD j 0).toNat) = some (ls, x)) {q : Nat} (hq : x.2 = cap n j q) : r.const < (q + 1 : Int) * u.den := by
  let ρ := meaning n gs st₀
  have real : Real n gs st ρ u := S.fit.real.longer long
  have low : ∀ p ∈ lowest (u.parts r), 0 ≤ p.1 ∧ Knows n gs st ρ p.2 := fun p hp => by
    have known : ∀ p ∈ u.parts r, 0 ≤ p.1 ∧ Knows n gs st ρ p.2 := fun p hp => by
      have hz := List.of_mem_zip (List.mem_filter.mp hp).1
      exact ⟨M162Clash.enters_none (real.good.wide r hr) none_ _ hz.1, real.columns _ hz.2⟩
    obtain ⟨q, hq, e⟩ := lowest_names _ p hp
    exact ⟨M187Enough.lowest_nonneg (fun p hp => (known p hp).1) p hp, e ▸ (known q hq).2⟩
  obtain ⟨row, h⟩ := M187Enough.total_ok (n := n) fun p hp => (⟨(low p hp).1, (low p hp).2.imp fun _ h => h.1⟩ : 0 ≤ p.1 ∧ ∃ r, say n gs st.lines p.2 = .ok r)
  obtain ⟨ls', s, sum, h1, h2, h3⟩ := summed_some h fun p hp => (low p hp).2.imp fun _ h => h.1
  obtain ⟨g, hg, h4⟩ := lowest_combine (u.parts r)
  have raw : Raw n j u.den r.const sum := ⟨h3.elim (fun h => M80Support.total_wide (fun _ _ => say_even told.even) h) (fun ⟨s, _, h⟩ => say_even told.even h), g, hg, fun i => by
    rw [sum_vec told (ρ := ρ) (fun p hp r' e' => by obtain ⟨_, a, b⟩ := (low p hp).2; rw [a] at e'; cases e'; exact b) h3 i, h4, real.says.parts real.good.wide hr i, ho]
    have : ρ (.unknown j) = vec (unit n j (-1), 0) := by show meaning n gs st₀ _ = _; unfold meaning; rw [say_unknown hj]
    rw [this, unit_vec]
    by_cases e : i = j + 1
    · rw [ite_eq_left ⟨e, hj⟩, ite_eq_left e, Int.mul_neg, Int.mul_one, Int.neg_neg]
    · rw [ite_eq_right fun h => e h.1, ite_eq_right e, Int.mul_zero]; rfl⟩
  refine raw_floor raw real.good.pos (Eq.trans ?_ hq)
  unfold fact at e
  rw [h1] at e
  have e : (if (sum.1.getD j 0).toNat ≤ 1 then some (ls', s, sum) else push n gs ls' (.div (sum.1.getD j 0).toNat s)) = some (ls, x) := e
  split at e
  · next c => rw [ite_eq_left c]; cases e; rfl
  · next c =>
    rw [ite_eq_right c]
    have := (push_say (s := x.1) (r := x.2) e).1
    unfold derive at this
    dsimp only at this
    rw [ite_eq_right (by omega), h2] at this
    dsimp only at this
    split at this
    · cases this
    · exact Except.ok.inj this

/-- **A point of the facts stays below a new bound**, rounded down. -/
theorem floor_point (told₀ : Told n gs st₀) (S : Seat n gs st₀ u) (hj : j < n) {r : Eqn} (hr : r ∈ u.eqns) (ho : r.owner = .unknown j) (up : ∀ x ∈ r.entries, 0 ≤ x) {q lo h : Nat} {X : Nat → Nat}
    (F : Feasible (st₀.facts.map (·.2)) X h) (hl : lo * h ≤ X j) (hq : r.const < (q + 1 : Int) * u.den) : lo ≤ q := by
  have pos := S.stand.fine.good.pos
  have hh : (0 : Int) < h := Int.ofNat_lt.mpr F.pos
  have h1 := (S.aimed told₀ hj).most (fun cj m => by rw [List.mem_singleton.mp m]; exact hj) hr ho up (Y := fun i => X i) (h := h) (fun _ => Int.natCast_nonneg _)
    fun f hf => F.holds _ (List.mem_map_of_mem hf)
  rw [show amount [(1, j)] (fun i => (X i : Int)) = X j by show 1 * (X j : Int) + 0 = _; omega] at h1
  have h2 := Int.mul_lt_mul_of_pos_right hq hh
  have h3 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hl) (Int.le_of_lt pos)
  refine Nat.le_of_lt_succ (Int.ofNat_lt.mp (Int.lt_of_mul_lt_mul_right (a := (h : Int) * u.den) ?_ (Int.le_of_lt (Int.mul_pos hh pos))))
  show (lo : Int) * (h * u.den) < ((q : Int) + 1) * (h * u.den)
  rw [Int.natCast_mul, Int.mul_assoc] at h3
  rw [Int.mul_assoc, Int.mul_comm u.den] at h2
  omega

/-! ## The premise -/

/-- **What is asked of one unknown.** `rows` are the guards, and `extra` the rows that a round may add. -/
inductive Goes (n : Nat) (rows extra : List Row) (j : Nat) : Prop where
  /-- **It grows for ever**, and no row of either list stops it. -/
  | free (y : Nat → Nat) (grows : Grows (rows ++ extra) j y)
  /-- **It has a largest value.** In whole numbers a bound is between `lo` and `hi`: the guards have the limit `hi`, and a point of both lists has `lo` for this unknown, or `lo` is 0. Each such bound is listed, or a guard has it already. -/
  | held (lo hi : Nat) (high : Under rows j hi) (low : lo = 0 ∨ ∃ X h, Feasible (rows ++ extra) X h ∧ lo * h ≤ X j)
      (all : ∀ q, q < hi + 1 → lo ≤ q → cap n j q ∈ extra ∨ ∃ g ∈ rows, implied (cap n j q) g = true)

/-- **What is asked of the guards.** No part of it speaks of the search. -/
structure Mixed (n : Nat) (gs : List Con) (lifted : List Nat) (extra : List Row) : Prop where
  wide : ∀ g ∈ gs, g.cs.length = n
  goes : ∀ j, j < n → Goes n (rowsOf gs) extra j
  /-- Some unknowns that are above 0 wherever the guards hold. The list may be empty: each of them makes the number of steps smaller. -/
  lifts : lifted.Nodup ∧ ∀ i ∈ lifted, i < n ∧ Above (rowsOf gs) i
  /-- **Divisions**: each one of a guard or of a listed row is listed, or a guard has it already. -/
  closed : ∀ r ∈ rowsOf gs ++ extra, ∀ d, d < largest r + 1 → 1 < d → divide d r ∈ extra ∨ ∃ g ∈ rowsOf gs, implied (divide d r) g = true

/-! ## The count -/

/-- **The steps of `k` rounds**, if there can be at most `top` facts and `e` of these are still to come. Each round but the last one has a new fact, so the last `k` rounds are the longest ones. -/
def most (n l : Nat) : (k top e : Nat) → Nat
  | 0, _, _ => 0
  | _ + 1, top, 0 => round n l top
  | k + 1, top, e + 1 => round n l top + most n l k (top - 1) e

theorem round_mono {l m m' : Nat} (h : m ≤ m') : round n l m ≤ round n l m' := by
  unfold round near
  have h1 := way_mono (n := n) h
  have h2 := choose_mono n (show n + m - l ≤ n + m' - l by omega)
  exact Nat.add_le_add h1 (Nat.mul_le_mul_left n (Nat.sub_le_sub_right h2 1))

/-- One more round, with fewer facts than all later ones. -/
theorem most_round {l m : Nat} : ∀ (k top e : Nat), m + e + 1 ≤ top → round n l m + most n l k top e ≤ most n l (k + 1) top (e + 1)
  | 0, _, _, h => Nat.add_le_add_right (round_mono (by omega)) 0
  | k + 1, top, 0, h => by
    show _ + round n l top ≤ round n l top + round n l (top - 1)
    have := round_mono (n := n) (l := l) (show m ≤ top - 1 by omega); omega
  | k + 1, top, e + 1, h => by
    have := most_round (l := l) (m := m) k (top - 1) e (by omega)
    show _ + (round n l top + most n l k (top - 1) e) ≤ round n l top + most n l (k + 1) (top - 1) (e + 1)
    omega

/-- Fewer facts that are still to come leave fewer steps. -/
theorem most_fewer {l : Nat} : ∀ (k top e e' : Nat), e ≤ e' → most n l k top e ≤ most n l k top e'
  | 0, _, _, _, _ => Nat.le_refl _
  | _ + 1, _, 0, 0, _ => Nat.le_refl _
  | _ + 1, _, 0, _ + 1, _ => Nat.le_add_right ..
  | k + 1, top, e + 1, e' + 1, h => Nat.add_le_add_left (most_fewer k (top - 1) e e' (Nat.le_of_succ_le_succ h)) _

theorem total_last (n l : Nat) : ∀ (m e : Nat), total n l m (e + 1) = total n l m e + round n l (m + e + 1)
  | _, 0 => rfl
  | m, e + 1 => by
    show round n l m + total n l (m + 1) (e + 1) = round n l m + total n l (m + 1) e + _
    rw [total_last n l (m + 1) e, ← Nat.add_assoc, show m + 1 + e + 1 = m + (e + 1) + 1 by omega]

/-- **It is no more than step M229's count**, for any number of rounds. -/
theorem most_total (n l : Nat) : ∀ (k m e : Nat), most n l k (m + e) e ≤ total n l m e
  | 0, _, _ => Nat.zero_le _
  | _ + 1, _, 0 => Nat.le_refl _
  | k + 1, m, e + 1 => by
    rw [total_last, Nat.add_comm (total n l m e)]
    exact Nat.add_le_add_left (most_total n l k m e) _

/-! ## What holds after each round -/

/-- **A state of the first half**: the guards, and then rows of the list, none of them twice. -/
structure Held (n : Nat) (gs : List Con) (extra : List Row) (st : State) : Prop where
  told : Told n gs st
  facts : ∃ xs, st.facts = (M46Allow.initial gs).facts ++ xs ∧ (xs.map (·.2)).Nodup ∧ ∀ x ∈ xs, x.2 ∈ extra

theorem Held.start (M : Mixed n gs lifted extra) : Held n gs extra (M46Allow.initial gs) := ⟨M97Rounds.initial_told M.wide, [], (List.append_nil _).symm, .nil, nofun⟩

theorem Held.guards (H : Held n gs extra st) : ∀ r ∈ rowsOf gs, r ∈ st.facts.map (·.2) := fun r hr => by
  obtain ⟨xs, e, -⟩ := H.facts
  rw [e, List.map_append, M196Round.initial_rows]; exact List.mem_append_left _ hr

/-- No fact is anything else than a guard or a listed row. -/
theorem Held.within (H : Held n gs extra st) : ∀ r ∈ st.facts.map (·.2), r ∈ rowsOf gs ++ extra := fun r hr => by
  obtain ⟨xs, e, -, sub⟩ := H.facts
  rw [e, List.map_append, M196Round.initial_rows] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ hr
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact List.mem_append_right _ (sub x hx)

/-- **The number of facts** is known beforehand. -/
theorem Held.count (H : Held n gs extra st) : st.facts.length ≤ gs.length + extra.length := by
  obtain ⟨xs, e, nd, sub⟩ := H.facts
  have := M204Bound.nodup_le nd fun r hr => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact sub x hx
  rw [List.length_map] at this
  rw [e, List.length_append, M196Round.initial_length]; exact Nat.add_le_add_left this _

/-- **A new fact keeps it**, if its row is listed or a guard has it. In the second case nothing is added. -/
theorem Held.add (H : Held n gs extra st) (limit : Nat) {parts : List (Int × Src)} {d : Row → Nat}
    (h : ∀ ls x, fact n gs st.lines parts d = some (ls, x) → x.2 ∈ extra ∨ ∃ g ∈ rowsOf gs, implied x.2 g = true) :
    Held n gs extra (st.add n gs limit parts d) ∧ ∃ xs, (st.add n gs limit parts d).facts = st.facts ++ xs := by
  have told := (add_facts H.told limit parts d).1
  rcases add_cases (n := n) (gs := gs) limit st parts d with same | ⟨ls, x, e, new, more⟩
  · exact ⟨⟨told, same ▸ H.facts⟩, [], by rw [same, List.append_nil]⟩
  · obtain ⟨xs, e', nd, sub⟩ := H.facts
    have new : ∀ r ∈ st.facts.map (·.2), implied x.2 r ≠ true := fun r hr => Bool.eq_false_iff.mp (List.any_eq_false.mp new r hr |> Bool.eq_false_iff.mpr)
    have listed : x.2 ∈ extra := (h ls x e).resolve_right fun ⟨g, hg, i⟩ => new g (H.guards g hg) i
    refine ⟨⟨told, xs ++ [x], by rw [more, e', List.append_assoc], ?_, fun y hy => ?_⟩, [x], more⟩
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨nd, List.nodup_cons.mpr ⟨nofun, .nil⟩, fun a ha b hb e => ?_⟩
      rw [List.mem_singleton.mp hb] at e
      refine new a ?_ (e ▸ M106Order.implied_refl _)
      rw [e', List.map_append]; exact List.mem_append_right _ ha
    · rcases List.mem_append.mp hy with hy | hy
      · exact sub y hy
      · rw [List.mem_singleton.mp hy]; exact listed

/-- **A division keeps it.** -/
theorem Held.divide (M : Mixed n gs lifted extra) (H : Held n gs extra st) {f : Src × Row} (hf : f ∈ st.facts) {d : Nat} (h1 : 1 < d) (h2 : d ≤ largest f.2) (limit : Nat) :
    let st' := st.add n gs limit (M46Allow.cut f.1 f.2 d).1 fun _ => d
    Held n gs extra st' ∧ ∃ xs, st'.facts = st.facts ++ xs :=
  H.add limit fun ls x e => by
    obtain ⟨ls', s, made, -⟩ := M175Cut.cut_proposed (gs := gs) h1 (H.told.facts f hf) (H.told.even.facts f hf)
    have made : fact n gs st.lines (M46Allow.cut f.1 f.2 d).1 (fun _ => d) = some (st.lines ++ ls', s, M23Round.divide d f.2) := made
    rw [made] at e; cases e
    exact M.closed _ (H.within _ (List.mem_map_of_mem hf)) d (Nat.lt_succ_of_le h2) h1

/-- **The bound of an unknown keeps it.** An unknown that grows has none, and for the others `bound_exact` and `bound_floor` leave only listed rows. -/
theorem Held.bound (M : Mixed n gs lifted extra) (H₀ : Held n gs extra st₀) (H : Held n gs extra st) (long : Longer st₀ st) {t : Tab} (St : Seat n gs st₀ t) (hj : j < n) {fuel left : Nat} {r : Eqn}
    (e : t.bound j fuel = (.bounded u r, left)) (limit : Nat) :
    let st' := st.add n gs limit (lowest (u.parts r)) fun row => (row.1.getD j 0).toNat
    Held n gs extra st' ∧ ∃ xs, st'.facts = st.facts ++ xs :=
  H.add limit fun ls x made => by
    have S := St.bound j fuel
    have shape := ends_shape j fuel e
    rw [e] at S
    obtain ⟨S, hr, ho⟩ := S
    have none_ : u.enters r (· < 0) = none := by have h := shape.1; unfold grows at h; rw [shape.2] at h; exact h
    cases M.goes j hj with
    | free y G => exact absurd e (never_bounded H₀.told St hj ⟨G.up, fun r hr => G.flat r (H₀.within r hr)⟩)
    | held lo hi high low all =>
      obtain ⟨q, hq, below⟩ := bound_exact H.told long S.stand hj hr ho none_ made
      have h1 := below hi fun Y h hh hY hold => high Y h hh hY fun r hr => hold r (H₀.guards r hr)
      have h2 : lo ≤ q := low.elim (fun h => h ▸ Nat.zero_le _) fun ⟨X, h, F, hl⟩ =>
        floor_point H₀.told S hj hr ho (M222Later.ends_up S.stand.fine.good hr e) ⟨F.pos, fun r hr => F.holds r (H₀.within r hr)⟩ hl (bound_floor H.told long S.stand hj hr ho none_ made hq)
      rw [hq]; exact all q (Nat.lt_succ_of_le h1) h2

/-! ## The rounds -/

section Rounds

variable {limit : Nat} {early : M63Joined.Early} {c : Inner} {w : Notes ν μ}

/-- **All bounds of a round**, `near` steps for each. They end early only with a solution or at a limit. -/
theorem bounds_go (M : Mixed n gs lifted extra) (H₀ : Held n gs extra st₀) : ∀ (js : List Nat) (fuel : Nat) {t : Tab} (a : Kept State ν μ),
    (∀ j ∈ js, j < n) → Seat n gs st₀ t → Held n gs extra a.held.st → Longer st₀ a.held.st →
    let x := M92Joint.bounds (firstHalf n gs limit early) n gs c w js fuel t a
    fuel ≤ x.2.1 + js.length * near n lifted.length st₀.facts.length ∧ (x.1 = none → Held n gs extra x.2.2.held.st ∧ ∃ xs, x.2.2.held.st.facts = a.held.st.facts ++ xs)
  | [], _, _, _, _, _, H, _ => ⟨Nat.le_add_right .., fun _ => ⟨H, [], (List.append_nil _).symm⟩⟩
  | j :: js, fuel, t, a, hj, S, H, long => by
    have jn := hj j (.head _)
    have uses := near_uses M.lifts.1 (fun i hi => ⟨(M.lifts.2 i hi).1, (M.lifts.2 i hi).2.more H₀.guards⟩) S.stand j fuel
    have S' := S.bound j fuel
    unfold M92Joint.bounds
    rw [List.length_cons, Nat.succ_mul]
    dsimp only
    split
    · exact ⟨Nat.le_add_right .., nofun⟩
    · next left s h =>
      rw [M92Joint.bound_ok (g := (w.meter c).toGauge) h] at uses
      dsimp only at uses ⊢
      exact ⟨by omega, nofun⟩
    · next u left s h =>
      rw [M92Joint.bound_ok (g := (w.meter c).toGauge) h] at uses S'
      have held := (M92Joint.visit_plain (n := n) (gs := gs) (w := w) u { a with tables := s }).2
      dsimp only at uses
      split
      · dsimp only; exact ⟨by omega, nofun⟩
      · next b v =>
        rw [v] at held
        have held : b.held = a.held := held
        have := bounds_go M H₀ js left (t := u) b (fun j h => hj j (.tail _ h)) S' (held ▸ H) (held ▸ long)
        rw [held] at this
        exact ⟨by have := this.1; omega, this.2⟩
    · next u r left s h =>
      have h := M92Joint.bound_ok (g := (w.meter c).toGauge) h
      have one : ∀ a₁ : Kept State ν μ, a₁ = Kept.add (firstHalf n gs limit early) n gs c w (M92Joint.note w (.terms (u.parts r)) { a with tables := s }) (.bound j) (lowest (u.parts r)) (fun row => (row.1.getD j 0).toNat) →
          (Held n gs extra a₁.held.st ∧ ∃ xs, a₁.held.st.facts = a.held.st.facts ++ xs) ∧ Longer st₀ a₁.held.st := fun a₁ ea => by
        rw [ea, kept_add]
        split
        · exact ⟨H₀.bound M H long S jn h limit, long.trans (add_facts H.told limit _ _).2.1⟩
        · exact ⟨⟨H, [], (List.append_nil _).symm⟩, long⟩
      rw [h] at uses S'
      dsimp only at uses
      generalize ea : Kept.add (firstHalf n gs limit early) n gs c w _ (.bound j) (lowest (u.parts r)) _ = a₁
      obtain ⟨⟨H₁, ys, ey⟩, long₁⟩ := one a₁ ea.symm
      have held := (M92Joint.visit_plain (n := n) (gs := gs) (w := w) u a₁).2
      split
      · dsimp only; exact ⟨by omega, nofun⟩
      · next b v =>
        rw [v] at held
        have held : b.held = a₁.held := held
        have := bounds_go M H₀ js left (t := u) b (fun j h => hj j (.tail _ h)) S'.1 (held ▸ H₁) (held ▸ long₁)
        rw [held] at this
        exact ⟨by have := this.1; omega, fun e => by obtain ⟨X, xs, ex⟩ := this.2 e; exact ⟨X, ys ++ xs, by rw [← List.append_assoc, ← ey]; exact ex⟩⟩

/-- **The rounds use at most `most` steps**, however they end: with an answer, at a limit, or because nothing is new. By induction on the rounds that are allowed. -/
theorem rounds_go (M : Mixed n gs lifted extra) : ∀ (k fuel allow : Nat) (left : Option M63Joined.Left) (a : Kept State ν μ) (e : Nat), Held n gs extra a.held.st →
    a.held.st.facts.length + e = gs.length + extra.length →
    fuel ≤ (M92Joint.rounds (firstHalf n gs limit early) n gs c w k fuel allow left a).pivots + most n lifted.length k (gs.length + extra.length) e
  | 0, _, _, _, _, _, _, _ => Nat.le_add_right ..
  | k + 1, fuel, allow, left, a, e, H, he => by
    have one : way n a.held.st.facts.length + n * near n lifted.length a.held.st.facts.length ≤ most n lifted.length (k + 1) (gs.length + extra.length) e := by
      have := round_mono (n := n) (l := lifted.length) (show a.held.st.facts.length ≤ gs.length + extra.length by omega)
      cases e with
      | zero => exact this
      | succ e => exact Nat.le_trans this (Nat.le_add_right ..)
    have first : fuel ≤ ((start n ((firstHalf n gs limit early).facts a.held.st)).settle fuel).2 + way n a.held.st.facts.length := settle_uses H.told fuel
    generalize hr : M92Joint.rounds (firstHalf n gs limit early) n gs c w k = rest
    unfold M92Joint.rounds
    rw [hr]
    split
    · exact Nat.le_add_right ..
    · next left' s h => rw [M92Joint.solve_ok h] at first; dsimp only at first ⊢; omega
    · next u r left' s h => rw [M92Joint.solve_ok h] at first; dsimp only at first ⊢; omega
    · next u left' s h =>
      have h := M92Joint.solve_ok h
      rw [h] at first
      dsimp only at first
      have held := (M92Joint.visit_plain (n := n) (gs := gs) (w := w) u { a with tables := s }).2
      split
      · dsimp only; omega
      · next b v =>
        rw [v] at held
        have held : b.held = a.held := held
        have bs := bounds_go (limit := limit) (early := early) (c := c) (w := w) M H (List.range n) left' b (fun _ h => List.mem_range.mp h) (Seat.settle H.told h) (held ▸ H) (held ▸ .refl _)
        rw [List.length_range, held] at bs
        split
        · next o left'' b' e' => rw [e'] at bs; have := bs.1; dsimp only at this ⊢; omega
        · next left'' b' e' =>
          rw [e'] at bs
          obtain ⟨b1, b2⟩ := bs
          dsimp only at b1
          have b2 : Held n gs extra b'.held.st ∧ ∃ xs, b'.held.st.facts = a.held.st.facts ++ xs := b2 rfl
          rw [show (firstHalf n gs limit early).dirs = [] from rfl]
          unfold M92Joint.sums
          dsimp only
          rw [show (firstHalf n gs limit early).facts a.held.st = a.held.st.facts from rfl]
          obtain ⟨-, ⟨W, xs, ex⟩, -, -⟩ := walk_count (stop := fun a => (firstHalf n gs limit early).idle a.held.st) (f := Kept.cut (firstHalf n gs limit early) n gs c w)
            (R := fun _ x => Held n gs extra x.held.st ∧ ∃ xs, x.held.st.facts = a.held.st.facts ++ xs) a.held.st.facts allow 0 b'
            (fun f hf _ d x h1 h2 ⟨X, xs, ex⟩ => by
              unfold Kept.cut
              rw [kept_add]
              split
              · obtain ⟨X', ys, ey⟩ := X.divide M (show f ∈ x.held.st.facts by rw [ex]; exact List.mem_append_left _ hf) h1 h2 limit
                exact ⟨X', xs ++ ys, by rw [← List.append_assoc, ← ex]; exact ey⟩
              · exact ⟨X, xs, ex⟩) b2
          generalize M63Joined.walk _ _ a.held.st.facts allow b' = x at W ex ⊢
          split
          · dsimp only; omega
          · next new =>
            have new : ¬ x.1.held.st.facts.length = a.held.st.facts.length := fun h => new (decide_eq_true h)
            have more : x.1.held.st.facts.length = a.held.st.facts.length + xs.length := by rw [ex, List.length_append]
            have top := W.count
            obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
            have ih := rounds_go M k left'' x.2.1 (left <|> x.2.2) x.1 (gs.length + extra.length - x.1.held.st.facts.length) W (by omega)
            have fewer := most_fewer (n := n) (l := lifted.length) k (gs.length + extra.length) _ e (show gs.length + extra.length - x.1.held.st.facts.length ≤ e by omega)
            have step := most_round (n := n) (l := lifted.length) (m := a.held.st.facts.length) k (gs.length + extra.length) e (by omega)
            rw [hr] at ih
            unfold round at step
            omega

end Rounds

/-! ## The command -/

/-- **The steps that the second half gets, from the request alone.** All but `most` of them are left, whatever the limits are and however the first half ends. -/
theorem Mixed.handed (M : Mixed n gs lifted extra) (lim : Limits) : lim.pivots ≤ handed n gs lim + most n lifted.length lim.rounds (gs.length + extra.length) extra.length := by
  have := rounds_go (limit := lim.facts) (early := lim.early) (c := lim.caps.inner) (w := Notes.none) M lim.rounds lim.pivots lim.divisors none ⟨{ st := M46Allow.initial gs }, (), ()⟩ extra.length
    (Held.start M) (by rw [M196Round.initial_length])
  unfold M222Later.handed M92Joint.firstPart
  dsimp only
  omega

/-- The same with step M229's count, for any limit on the rounds. -/
theorem Mixed.handed_total (M : Mixed n gs lifted extra) (lim : Limits) : lim.pivots ≤ M222Later.handed n gs lim + total n lifted.length gs.length extra.length :=
  Nat.le_trans (M.handed lim) (Nat.add_le_add_left (most_total ..) _)

variable {b : Nat} {lim : Limits} {caps : List (Direction × Int)} {spared : List Direction}

/-- **`#logic_neg_find`'s search says no, and its evidence is accepted for the guards as written**: step M222's theorem, where the steps of both halves are counted from the request. Nothing is run. -/
theorem Mixed.accepted (M : Mixed n (gs.map M174Divide.tight) lifted extra) (P : Pairs n (gs.map M174Divide.tight) lim b spared) (L : Limited n (rowsOf (gs.map M174Divide.tight)) caps spared)
    (steps : most n lifted.length lim.rounds (gs.length + extra.length) extra.length + stepsFor n (rowsOf (gs.map M174Divide.tight)) (cost spared (sumsOf n)) ≤ lim.pivots) :
    ∃ D, (M182Retry.look n gs lim ()).1 = .no D ∧ M23Round.check n gs D = none :=
  P.accepted L (by have := M.handed lim; rw [List.length_map] at this; omega)

/-- **The same for any number of levels of limits of sums**: step M231's theorem without its premise on a run. -/
theorem Mixed.twice {levels : List (List (Direction × Int))} (M : Mixed n (gs.map M174Divide.tight) lifted extra) (T : M231Rounds.Twice n (gs.map M174Divide.tight) lim b caps spared levels.length)
    (c : M231Rounds.Levels n (rowsOf (gs.map M174Divide.tight)) (caps :: levels)) (sp : ∀ d ∈ spared, M222Sum.Spared n (rowsOf (gs.map M174Divide.tight)) d)
    (steps : most n lifted.length lim.rounds (gs.length + extra.length) extra.length + M231Rounds.stepsOf n (top (gs.map M174Divide.tight)) (rowsOf (gs.map M174Divide.tight)) caps spared levels.length ≤ lim.pivots) :
    ∃ D, (M182Retry.look n gs lim ()).1 = .no D ∧ M23Round.check n gs D = none :=
  T.accepted c sp (by have := M.handed lim; rw [List.length_map] at this; omega)

end Cleap.Bridge.M240Mixed
