import Cleap.Bridge.M187Enough
import Cleap.Bridge.M182Retry

/-!
# Cleap.Bridge.M196Round: what one round of the command's finder guarantees (step M196)

doc/TASK-LEAN-AFTER-1440.md M196; doc/reports/REPORT-M196.md. Step M187 bounds the simplex steps of one sum that has no other limit. Here the same is shown of the first round of `#logic_neg_find`'s finder as it is, with all its limits.

* `Room`: what is asked of a request and the limits. It can be checked before the search. `command_room`: the command's limits have room for up to ten unknowns and guards together with numbers of up to 46 bits.
* `Room.solve`: then no table of the first round is refused and the steps suffice. It ends in a contradiction exactly if no fractions of 0 or more satisfy the rows.
* `Room.closes`: the last sum and its check pass their limit too, so the contradiction becomes evidence.
* `Room.one`: **a search with one round says no if and only if no fractions of 0 or more satisfy its rows.** `one_against`: under any limits it says no to nothing else.
* `side_tight`, `against_tight`, `against_none`: the rows before and after step M174's division, in fractions and in whole numbers.
* `Room.command`: **the command's search says no wherever no fractions of 0 or more satisfy the divided rows.**

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M196Round

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Tab Eqn State Corner start push pruned lowest named)
open Cleap.Bridge.M57Bits (Gauge numbers len len_le longest longest_le le_longest)
open Cleap.Bridge.M76Loop (Meter)
open Cleap.Bridge.M95Reach (Reach)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M113Look (small small_size small_facts InRound room room_ok)
open Cleap.Bridge.M162Corner

variable {ν : Type} {n b : Nat} {gs : List Con} {t u : Tab}

/-! ## The size of the tables -/

/-- **After the look no step is refused.** -/
theorem settle_free {g : Gauge ν} {facts : List (Src × Row)} (h : small b n facts = true) (hd : 2 * (b * (n + 1)) + 1 ≤ g.digits) :
    ∀ (fuel : Nat) {t : Tab} (s : ν), InRound n facts t → ∃ s', g.settle fuel t s = .ok (t.settle fuel, s') := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s _
    unfold Gauge.settle Tab.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨_, rfl⟩
    | some r => dsimp only; cases t.enters r (· < 0) <;> exact ⟨_, rfl⟩
  | succ fuel ih =>
    intro t s r
    unfold Gauge.settle Tab.settle
    dsimp only
    generalize e1 : t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨_, rfl⟩
    | some p =>
      have hp : p ∈ t.eqns := by
        refine M87Run.picked (fun b r a h => ?_) e1
        split at h
        · exact .inl h
        · split at h
          · split at h
            · cases h; exact .inr rfl
            · exact .inl h
          · cases h; exact .inr rfl
      dsimp only
      cases e2 : t.enters p (· < 0) with
      | none => exact ⟨_, rfl⟩
      | some q =>
        have nz : p.entries.getD q 0 ≠ 0 := by have := of_decide_eq_true (M57Bits.enters_ok e2); omega
        have need : (M57Bits.Op.pivot t p q).need ≤ g.digits := Nat.le_trans (M57Bits.need_size hp) (by have := small_size h r; omega)
        have e : g.pivot t p q s = .ok (t.pivot p q, g.note (.pivot t p q) s) := by
          unfold M57Bits.Gauge.pivot M57Bits.Gauge.allow
          rw [ite_eq_right nz, ite_eq_left need]
        dsimp only
        rw [e]
        exact ih _ (let ⟨k, r⟩ := r; ⟨k + 1, r.pivot hp nz⟩)

theorem solve_free {g : Meter ν} {facts : List (Src × Row)} (h : small b n facts = true) (hd : 2 * (b * (n + 1)) + 1 ≤ g.digits) (fuel : Nat) (s : ν) :
    ∃ s', g.solve fuel (start n facts) s = .ok ((start n facts).settle fuel, s') := by
  have r : InRound n facts (start n facts) := ⟨0, .refl⟩
  unfold Meter.solve Meter.enter
  rw [ite_eq_left (Nat.le_trans (small_size h r) (by omega))]
  obtain ⟨s', e⟩ := settle_free h hd fuel (g.begin (start n facts) s) r
  exact ⟨s', by dsimp only; rw [e]; rfl⟩

/-! ## The size of the last sum -/

theorem size_len (z : Int) : M66Width.size z.natAbs = len z := rfl

/-- A row with small numbers in it. -/
def Below (b : Nat) (r : Row) : Prop := (∀ c ∈ r.1, len c ≤ b) ∧ len r.2 ≤ b

theorem nat_mem_sum : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.sum
  | y :: ys, x, h => by
    rw [List.sum_cons]
    cases h with
    | head => omega
    | tail _ h => have := nat_mem_sum h; omega

theorem below_total {r : Row} (h : M95Reach.total r < 2 ^ b) : Below b r := by
  unfold M95Reach.total at h
  refine ⟨fun c hc => len_le.mpr ?_, len_le.mpr (by omega)⟩
  have := nat_mem_sum (List.mem_map_of_mem (f := Int.natAbs) hc)
  omega

theorem below_unit (hb : 1 ≤ b) (n j : Nat) : Below b (AbsCases.unit n j (-1), 0) := by
  refine ⟨?_, Nat.zero_le _⟩
  have one : len (-1) ≤ b := hb
  induction n generalizing j with
  | zero => exact fun _ h => nomatch h
  | succ n ih =>
    intro c hc
    cases j with
    | zero => cases hc with
      | head => exact one
      | tail _ hc => rw [List.eq_of_mem_replicate hc]; exact Nat.zero_le _
    | succ j => cases hc with
      | head => exact Nat.zero_le _
      | tail _ hc => exact ih j c hc

theorem lowest_le {ps : List (Int × Src)} {k : Nat} (h : ∀ p ∈ ps, len p.1 ≤ k) : ∀ p ∈ lowest ps, len p.1 ≤ k := by
  intro p hp
  unfold lowest at hp
  dsimp only at hp
  split at hp
  · exact h p hp
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact Nat.le_trans (M57Bits.len_div ..) (h q hq)

theorem lowest_length (ps : List (Int × Src)) : (lowest ps).length = ps.length := by
  unfold lowest; dsimp only; split
  · rfl
  · exact List.length_map ..

theorem parts_length (t : Tab) (r : Eqn) : (t.parts r).length ≤ t.columns.length :=
  Nat.le_trans (List.length_filter_le ..) (by rw [List.length_zip]; exact Nat.min_le_right ..)

theorem exponent_le (n : Nat) : M66Width.exponent (n + 1) ≤ n := by
  show M66Width.size n ≤ n
  exact M66Width.size_le.mpr Nat.lt_two_pow_self

theorem lens_mul {x y : Int} {j k : Nat} (hx : len x ≤ j) (hy : len y ≤ k) : len (x * y) ≤ j + k := by
  refine Nat.le_trans (M57Bits.len_mul x y) ?_
  unfold M57Bits.times
  split <;> omega

/-- Where nothing was derived yet, a name is a row or an unknown, and has small numbers. -/
theorem say_below {facts : List (Src × Row)} (hb : 1 ≤ b) (hf : facts = (M46Allow.initial gs).facts) (h : ∀ f ∈ facts, Below b f.2) {s : Src} {r : Row} (e : say n gs [] s = .ok r) : Below b r := by
  unfold say at e
  cases s with
  | line i => cases e
  | unknown j =>
    dsimp only [M23Round.find] at e
    split at e
    · cases e; exact below_unit hb n j
    · cases e
  | row i =>
    dsimp only [M23Round.find] at e
    split at e
    · next c hc =>
      split at e
      · cases e
        exact h (.row i, (c.cs, c.k)) (hf ▸ List.mem_map.mpr ⟨(c, i), List.mem_zipIdx_iff_getElem?.mpr hc, rfl⟩)
      · cases e
    · cases e

theorem say_named {s : Src} {r : Row} (e : say n gs [] s = .ok r) : named s = [] := by
  cases s with
  | line i => cases e
  | row | unknown => rfl

/-- **The last sum of a first round needs no more bits than its tables.** -/
theorem need_last {parts : List (Int × Src)} (hs : ∀ s r, say n gs [] s = .ok r → Below b r) (hm : ∀ p ∈ parts, len p.1 ≤ b * (n + 1)) (hl : parts.length ≤ n + 1) (hb : 1 ≤ b) :
    M66Find.needSum n gs [] parts ≤ 2 * (b * (n + 1)) + 1 := by
  unfold M66Find.needSum
  split
  · next l e =>
    have h1 := M66Width.width_le (w := b * (n + 1) + b) e fun m s r hp hr => by
      have h2 := hs s r hr
      exact ⟨fun c hc => lens_mul (hm _ hp) (h2.1 c hc), lens_mul (hm _ hp) h2.2⟩
    have h2 := Nat.le_trans (M66Width.exponent_mono hl) (exponent_le n)
    have h3 : n * 1 ≤ n * b := Nat.mul_le_mul_left n hb
    have h4 : b * (n + 1) = n * b + b := by rw [Nat.mul_succ, Nat.mul_comm]
    omega
  · exact Nat.zero_le _

/-- The table's terms are small as well. -/
theorem parts_len {r : Eqn} (hr : r ∈ t.eqns) : ∀ p ∈ lowest ((t.den, r.owner) :: t.parts r), len p.1 ≤ M57Bits.Tab.size t :=
  lowest_le fun p hp => by
    cases hp with
    | head => exact le_longest (.head _)
    | tail _ hp => exact M76Loop.parts_fits hr p hp

/-! ## One line -/

/-- A derivation of one line without a name of another line stays as it is. -/
theorem pruned_one {ps : List (Int × Src)} {row : Row} (h : ∀ p ∈ ps, named p.2 = []) : pruned ⟨[⟨.sum ps, row⟩], .line 0⟩ = ⟨[⟨.sum ps, row⟩], .line 0⟩ := by
  have none_ : M30Bound.Rule.named (.sum ps) = [] := List.flatMap_eq_nil_iff.mpr h
  have used : ([(⟨.sum ps, row⟩, 0)] : List (Line × Nat)).foldr (init := named (.line 0)) (fun (l, i) used => if used.contains i then M30Bound.Rule.named l.how ++ used else used) = [0] := by
    show M30Bound.Rule.named (.sum ps) ++ [0] = [0]
    rw [none_]; rfl
  unfold pruned
  dsimp only [List.zipIdx]
  rw [used]
  refine congrArg (fun x => (⟨[⟨.sum x, row⟩], .line 0⟩ : Derivation)) ((List.map_congr_left fun p hp => ?_).trans (List.map_id' ps))
  obtain ⟨m, s⟩ := p
  have := h _ hp
  cases s with
  | line => cases this
  | row | unknown => rfl

/-- Without a name of a line the lines don't matter. -/
theorem loads_same {ls ls' : List Line} {k k' : Nat} : ∀ {ps : List (Int × Src)}, (∀ p ∈ ps, named p.2 = []) →
    M66Width.loads n (M23Round.find n gs ls k) ps = M66Width.loads n (M23Round.find n gs ls' k') ps
  | [], _ => rfl
  | (m, s) :: ps, h => by
    have e : M23Round.find n gs ls k s = M23Round.find n gs ls' k' s := by
      have := h _ (.head _)
      cases s with
      | line => cases this
      | row | unknown => rfl
    rw [M66Width.loads, M66Width.loads, e, loads_same fun p hp => h p (.tail _ hp)]

/-- **A sum within the limit whose row says that a positive number is 0 or less is an answer.** -/
theorem finish_one {parts : List (Int × Src)} {row : Row} {c f : Nat} (h : total n (say n gs []) parts = .ok row) (never : M70Before.Never row)
    (names : ∀ p ∈ parts, named p.2 = []) (hf : M66Find.needSum n gs [] parts ≤ f) :
    ∃ e, M83Sums.finish (some c) (some f) [] (.clash parts) = .said (.replied (.excluded (n := n) (gs := gs) ⟨[⟨.sum parts, row⟩], .line 0⟩ e)) := by
  have hp : push n gs [] (.sum parts) = some ([⟨.sum parts, row⟩], .line 0, row) := by
    unfold push; rw [show derive n (M23Round.find n gs [] ([] : List Line).length) (.sum parts) = .ok row from h]; rfl
  have right := M70Before.Right.push (n := n) (gs := gs) (ls := []) (how := .sum parts) nofun h
  have hc : check n gs ⟨[⟨.sum parts, row⟩], .line 0⟩ = none := M160Replay.check_one right.1 right.2 never
  refine ⟨hc, ?_⟩
  unfold M83Sums.finish
  dsimp only
  rw [ite_eq_left hf, hp]
  dsimp only
  rw [pruned_one names]
  have made : M66Width.checkWithin (max c f) n gs ⟨[⟨.sum parts, row⟩], .line 0⟩ = .made none := by
    have small : M66Width.deriveWithin (max c f) n (M23Round.find n gs [⟨.sum parts, row⟩] 0) (.sum parts) = .made (.ok row) := by
      have e := loads_same (n := n) (gs := gs) (ls := [⟨.sum parts, row⟩]) (ls' := []) (k := 0) (k' := 0) names
      have same : total n (M23Round.find n gs [⟨.sum parts, row⟩] 0) parts = .ok row :=
        M70Before.total_more (fun s r h => M70Before.find_more (ls := []) (more := [⟨.sum parts, row⟩]) (Nat.le_refl 0) h) h
      unfold M66Width.deriveWithin M66Width.sumWithin
      dsimp only
      rw [e]
      unfold M66Find.needSum at hf
      split
      · next w hl => have := M66Width.loads_error.mp hl; rw [show total n (M23Round.find n gs [] 0) parts = _ from h] at this; cases this
      · next l hl =>
        rw [show M66Width.loads n (M23Round.find n gs [] ([] : List Line).length) parts = .ok l from hl] at hf
        rw [ite_eq_left (Nat.le_trans hf (Nat.le_max_right ..)), same]
    match e : M66Width.checkWithin (max c f) n gs ⟨[⟨.sum parts, row⟩], .line 0⟩ with
    | .made a => rw [M66Width.checkWithin_made e, hc]
    | .wide k =>
      unfold M66Width.checkWithin M66Width.firstWrongWithin at e
      dsimp only at e
      rw [small] at e
      dsimp only at e
      rw [ite_eq_left rfl] at e
      cases e
  show M83Sums.acceptWithin n gs (max c f) _ = _
  unfold M83Sums.acceptWithin
  split
  · rfl
  · next h => rw [made] at h; cases h
  · next h => rw [made] at h; cases h

theorem total_known {look : Src → Except Why Row} : ∀ {ps : List (Int × Src)} {r : Row}, total n look ps = .ok r → ∀ p ∈ ps, ∃ r, look p.2 = .ok r
  | [], _, _ => nofun
  | (m, s) :: ps, r, h => by
    unfold total at h
    split at h
    · cases h
    · split at h
      · next r' t hr ht => intro p hp; cases hp with
        | head => exact ⟨_, hr⟩
        | tail _ hp => exact total_known ht p hp
      · cases h
      · cases h

/-! ## The first round -/

open Cleap.Bridge.M92Joint (Limits Caps Notes Kept Way Out)
open Cleap.Bridge.M83Sums (Engine firstHalf secondHalf)
open Cleap.Bridge.NegFind (Found)
open Cleap.Bridge.M25Box (rowsOf)

theorem initial_rows (gs : List Con) : (M46Allow.initial gs).facts.map (·.2) = rowsOf gs := by
  show (gs.zipIdx.map _).map _ = _
  rw [List.map_map]
  exact (List.map_map (f := Prod.fst) (g := fun c : Con => ((c.cs, c.k) : Row))).symm.trans (congrArg (List.map _) (List.zipIdx_map_fst ..))

theorem initial_length (gs : List Con) : (M46Allow.initial gs).facts.length = gs.length := by
  show (gs.zipIdx.map _).length = _; rw [List.length_map, List.length_zipIdx]

/-- **What the theorems ask of a request and the limits.** All of it can be checked before the search (`Room.check`). -/
structure Room (n : Nat) (gs : List Con) (lim : Limits) : Prop where
  /-- Each row has a coefficient for each unknown. -/
  width : ∀ g ∈ gs, g.cs.length = n
  /-- The numbers of each row have a small sum: step M113's look. -/
  size : small (room lim.caps.table n) n (M46Allow.initial gs).facts = true
  /-- The last sum may be as long as the tables. -/
  last : lim.caps.table ≤ lim.caps.final
  /-- Step M187's number of steps. -/
  steps : 2 ^ (n + gs.length) ≤ lim.pivots + 1
  rounds : 0 < lim.rounds

def Room.check (n : Nat) (gs : List Con) (lim : Limits) : Bool :=
  gs.all (·.cs.length == n) && small (room lim.caps.table n) n (M46Allow.initial gs).facts && decide (lim.caps.table ≤ lim.caps.final) && decide (2 ^ (n + gs.length) ≤ lim.pivots + 1) &&
    decide (0 < lim.rounds)

theorem Room.check_iff {lim : Limits} : Room.check n gs lim = true ↔ Room n gs lim := by
  unfold Room.check
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, List.all_eq_true]
  exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨fun g hg => eq_of_beq (a g hg), b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨⟨⟨⟨fun g hg => beq_iff_eq.mpr (a g hg), b⟩, c⟩, d⟩, e⟩⟩

instance {lim : Limits} : Decidable (Room n gs lim) := decidable_of_iff _ Room.check_iff

variable {μ : Type} {lim : Limits}

theorem Room.told (R : Room n gs lim) : Told n gs (M46Allow.initial gs) := M97Rounds.initial_told R.width

/-- **The simplex steps of the first round are never refused and never run out.** They end in a contradiction exactly if no fractions of 0 or more satisfy the rows, and at a corner if some do. -/
theorem Room.solve (R : Room n gs lim) {g : Meter ν} (hg : g.digits = lim.caps.table) (s : ν) :
    ∃ s', (∃ u r j, g.solve lim.pivots (start n (M46Allow.initial gs).facts) s = .ok ((.clash u r, j), s') ∧ (start n (M46Allow.initial gs).facts).settle lim.pivots = (.clash u r, j) ∧ Against (rowsOf gs)) ∨
      ∃ u j, g.solve lim.pivots (start n (M46Allow.initial gs).facts) s = .ok ((.reached u, j), s') ∧ ¬ Against (rowsOf gs) := by
  obtain ⟨s', e⟩ := solve_free (g := g) R.size (by rw [hg]; exact room_ok (small_facts R.size).1) lim.pivots s
  refine ⟨s', ?_⟩
  rw [e, ← initial_rows gs]
  rcases M187Enough.settle_decides R.told (fuel := lim.pivots) (by rw [initial_length]; exact R.steps) with ⟨u, r, j, h, a⟩ | ⟨u, j, h, a⟩
  · exact .inl ⟨u, r, j, by rw [h], h, a⟩
  · exact .inr ⟨u, j, by rw [h], a⟩

/-- **The last sum passes too**, and its check: the clash is turned into evidence. -/
theorem Room.closes (R : Room n gs lim) {u : Tab} {r : Eqn} {j fuel : Nat} (e : (start n (M46Allow.initial gs).facts).settle fuel = (.clash u r, j)) :
    ∃ D h, M83Sums.finish (some lim.caps.rounds) (some lim.caps.final) [] (.clash (lowest ((u.den, r.owner) :: u.parts r))) = .said (.replied (.excluded (n := n) (gs := gs) D h)) := by
  obtain ⟨row, h, never⟩ := M187Enough.clash_sum R.told e
  have hb := small_facts R.size
  obtain ⟨f, hr, -, -⟩ := M162Clash.settle_clash (P := Fit n gs (M46Allow.initial gs)) (fun t p q f hp nz => f.pivot hp nz) fuel (.start R.told) e
  obtain ⟨i, -, reach⟩ := M95Reach.settle_reach (place := n) (w := 2) fuel (.refl (t := start n (M46Allow.initial gs).facts)) u (by rw [e]; rfl)
  have size := small_size R.size ⟨_, reach⟩
  have wide : u.columns.length = n := by
    have g := M87Exact.start_good (n := n) (facts := (M46Allow.initial gs).facts) R.told.even.facts
    rw [(reach.good g).2]
    show ((List.range n).map Src.unknown).length = n
    rw [List.length_map, List.length_range]
  have need := need_last (n := n) (gs := gs) (b := room lim.caps.table n) (parts := lowest ((u.den, r.owner) :: u.parts r))
    (fun s r => say_below (by omega) rfl fun f hf => below_total (hb.2.2 f hf)) (fun p hp => Nat.le_trans (parts_len hr p hp) size)
    (by rw [lowest_length]; exact Nat.succ_le_succ (wide ▸ parts_length u r)) (by omega)
  obtain ⟨h', e'⟩ := finish_one (c := lim.caps.rounds) (f := lim.caps.final) h never (fun p hp => let ⟨_, h⟩ := total_known h p hp; say_named h)
    (Nat.le_trans need (Nat.le_trans (room_ok hb.1) R.last))
  exact ⟨_, h', e'⟩

/-- **Every contradiction in fractions is found in the first round.** -/
theorem Room.first (R : Room n gs lim) (a : Against (rowsOf gs)) (w : Notes ν μ) (s : ν) (e : μ) :
    ∃ D h, (M92Joint.firstPart n gs lim w s e).told = .closed (.said (.replied (.excluded D h))) ∧ (M92Joint.firstPart n gs lim w s e).ending.rounds = lim.rounds := by
  obtain ⟨s', ⟨u, r, j, h1, h2, -⟩ | ⟨u, j, -, h⟩⟩ := R.solve (g := w.meter lim.caps.inner) rfl s
  · obtain ⟨D, h, h3⟩ := R.closes h2
    refine ⟨D, h, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, lim.rounds = k + 1 := ⟨lim.rounds - 1, by have := R.rounds; omega⟩
    unfold M92Joint.firstPart
    dsimp only
    rw [hk]
    unfold M92Joint.rounds
    rw [show (w.meter lim.caps.inner).solve lim.pivots (start n ((firstHalf n gs lim.facts lim.early).facts (⟨{ st := M46Allow.initial gs }, s, e⟩ : Kept _ ν μ).held.st))
      (⟨{ st := M46Allow.initial gs }, s, e⟩ : Kept M30Bound.State ν μ).tables = _ from h1]
    exact ⟨congrArg M92Joint.Told.closed h3, rfl⟩
  · exact absurd a h

/-- **So the finder says no**, whatever its other limits are. -/
theorem Room.run (R : Room n gs lim) (a : Against (rowsOf gs)) : ∃ D, (M144Stops.look n gs lim ()).1 = .no D := by
  obtain ⟨D, h, e, -⟩ := R.first a Notes.none () ()
  refine ⟨M108Support.trim D, ?_⟩
  show M144Stops.foundOf (M113Look.run n gs lim) = _
  rw [M113Look.run_same]
  unfold M92Joint.run M92Joint.find
  dsimp only
  rw [ite_eq_left (by rw [e]; rfl)]
  unfold M144Stops.foundOf M92Joint.one
  dsimp only
  rw [e]
  rfl

/-! ## Nothing more is found in one round -/

section One

variable {σ : Type} {E : Engine σ} {c : M92Joint.Inner} {w : Notes ν μ}

/-- A reply that isn't a no. -/
def Quiet : Option (Out n gs) → Prop
  | some (.reply r) => r.excludes = false
  | _ => True

theorem visit_quiet {t : Tab} {a b : Kept σ ν μ} {r : M30Bound.Reply n gs} (h : M92Joint.visit n gs w t a = (some r, b)) : r.excludes = false := by
  have h := congrArg Prod.fst h
  unfold M92Joint.visit at h
  split at h
  · cases h
  · unfold M30Bound.tryPoint at h
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h

theorem bounds_quiet : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a : Kept σ ν μ), Quiet (M92Joint.bounds E n gs c w js fuel t a).1
  | [], _, _, _ => trivial
  | j :: js, fuel, t, a => by
    unfold M92Joint.bounds
    dsimp only
    split
    · trivial
    · exact rfl
    all_goals
      split
      · next h => exact visit_quiet h
      · exact bounds_quiet js ..

theorem sums_quiet : ∀ (ds : List M41Pair.Direction) (fuel : Nat) (t : Tab) (a : Kept σ ν μ), Quiet (M92Joint.sums E n gs c w ds fuel t a).1
  | [], _, _, _ => trivial
  | d :: ds, fuel, t, a => by
    unfold M92Joint.sums
    dsimp only
    split
    · split
      · trivial
      · exact rfl
      all_goals
        split
        · next h => exact visit_quiet h
        · exact sums_quiet ds ..
    · trivial

/-- The end of a round that found no contradiction. -/
def Open : Way n gs → Prop
  | .met (.reply r) => r.excludes = false
  | .met (.clash _) => False
  | _ => True

theorem Quiet.way {o : Out n gs} (h : Quiet (some o)) : Open o.way := by cases o <;> exact h

/-- **One round whose table has no contradiction doesn't say no**, whatever stops it. -/
theorem round_open (fuel allow : Nat) (left : Option M63Joined.Left) (a : Kept σ ν μ) (h : ∀ u r j, (start n (E.facts a.held.st)).settle fuel ≠ (.clash u r, j)) :
    Open (M92Joint.rounds E n gs c w 1 fuel allow left a).way := by
  unfold M92Joint.rounds
  split
  · trivial
  · exact rfl
  · next e => exact (h _ _ _ (M92Joint.solve_ok e)).elim
  · next t fuel s _ =>
    have v : ∀ r b, M92Joint.visit n gs w t { a with tables := s } = (some r, b) → r.excludes = false := fun _ _ => visit_quiet
    generalize M92Joint.visit n gs w t { a with tables := s } = x at v ⊢
    obtain ⟨o, b⟩ := x
    cases o with
    | some r => exact v _ _ rfl
    | none =>
      dsimp only
      have q := bounds_quiet (E := E) (n := n) (gs := gs) (c := c) (w := w) (List.range n) fuel t b
      generalize M92Joint.bounds E n gs c w (List.range n) fuel t b = x at q ⊢
      obtain ⟨o, f, b⟩ := x
      cases o with
      | some o => exact q.way
      | none =>
        dsimp only
        have q := sums_quiet (E := E) (n := n) (gs := gs) (c := c) (w := w) E.dirs f t b
        generalize M92Joint.sums E n gs c w E.dirs f t b = x at q ⊢
        obtain ⟨o, f, b⟩ := x
        cases o with
        | some o => exact q.way
        | none =>
          dsimp only
          split
          · dsimp only
            generalize E.quiet _ = z
            cases z with
            | none => trivial
            | some => exact rfl
          · exact rfl

/-- A half that says no. -/
def no : M92Joint.Told n gs → Bool
  | .closed (.said (.replied (.excluded ..))) => true
  | _ => false

theorem Open.told {e : M92Joint.End n gs σ ν μ} (h : Open e.way) (E : Engine σ) (c : Caps) : no (e.told E c) = false := by
  unfold M92Joint.End.told
  generalize e.way = x at h ⊢
  cases x with
  | table => rfl
  | met m => cases m with
    | clash => exact h.elim
    | archive => rfl
    | reply r => cases r with
      | excluded => cases h
      | _ => rfl

end One

theorem conclude_no {x y : Option M83Sums.Wide} {l : Option M63Joined.Left} {k : M83Sums.Closed n gs} {D : Derivation} {r : M92Joint.Result n gs Unit Unit}
    (hr : r.found = .sums (M83Sums.conclude x y l k)) (h : M144Stops.foundOf r = .no D) : no (.closed k) = true := by
  unfold M144Stops.foundOf at h
  rw [hr] at h
  cases k with
  | wide => cases h
  | said f => cases f with
    | archive => cases x <;> cases y <;> cases l <;> cases h
    | replied f => cases f with
      | excluded => rfl
      | point => cases h
      | stopped z => cases x <;> cases y <;> cases l <;> cases z <;> cases h

theorem one_no {a : M92Joint.Part n gs M30Bound.State Unit Unit} {D : Derivation} {r : M92Joint.Result n gs Unit Unit} (hr : r.found = M92Joint.one a) (h : M144Stops.foundOf r = .no D) :
    no a.told = true := by
  unfold M92Joint.one at hr
  generalize a.told = x at hr ⊢
  cases x with
  | closed => exact conclude_no hr h
  | table => unfold M144Stops.foundOf at h; rw [hr] at h; cases h

theorem two_no {a : M92Joint.Part n gs M30Bound.State Unit Unit} {b : M92Joint.Part n gs M51Retire.State Unit Unit} {D : Derivation} {r : M92Joint.Result n gs Unit Unit}
    (hr : r.found = M92Joint.two a b) (h : M144Stops.foundOf r = .no D) : no b.told = true := by
  unfold M92Joint.two at hr
  generalize a.told.halt = x, b.told = y at hr ⊢
  cases y with
  | table => unfold M144Stops.foundOf at h; rw [hr] at h; cases x <;> cases h
  | closed c => cases x with
    | none => exact conclude_no hr h
    | some z =>
      dsimp only at hr
      split at hr
      · exact conclude_no hr h
      · unfold M144Stops.foundOf at h; rw [hr] at h; cases h

/-- **What one round can say no to**, under any limits: only rows that no fractions of 0 or more satisfy. -/
theorem one_against (hn : ∀ g ∈ gs, g.cs.length = n) (h1 : lim.rounds = 1) {D : Derivation} (h : (M144Stops.look n gs lim ()).1 = .no D) : Against (rowsOf gs) := by
  intro Y d hd hY hold
  have none_ : ∀ (fuel : Nat) u r j, (start n (M46Allow.initial gs).facts).settle fuel ≠ (.clash u r, j) := fun fuel u r j e => by
    have a := M162Clash.clash_against (M97Rounds.initial_told hn : Told n gs (M46Allow.initial gs)) e
    exact (initial_rows gs ▸ a : Against (rowsOf gs)) Y d hd hY hold
  have facts : (M51Retire.initial gs).facts.map M51Retire.Fact.pair = (M46Allow.initial gs).facts := List.map_map
  have first : no (M92Joint.firstPart n gs lim Notes.none () ()).told = false := by
    unfold M92Joint.firstPart
    dsimp only
    rw [h1]
    exact (round_open _ _ _ _ (none_ _)).told _ _
  have later : no (M92Joint.laterPart n gs lim Notes.none (M92Joint.firstPart n gs lim Notes.none () ())).told = false := by
    unfold M92Joint.laterPart
    dsimp only
    rw [h1]
    refine (round_open _ _ _ _ ?_).told _ _
    show ∀ u r j, (start n ((M51Retire.initial gs).facts.map M51Retire.Fact.pair)).settle _ ≠ (.clash u r, j)
    rw [facts]
    exact none_ _
  rw [show (M144Stops.look n gs lim ()).1 = M144Stops.foundOf (M113Look.run n gs lim) from rfl, M113Look.run_same] at h
  unfold M92Joint.run M92Joint.find at h
  dsimp only at h
  split at h
  · rw [one_no rfl h] at first; cases first
  · rw [two_no rfl h] at later; cases later

/-- **What one round guarantees.** -/
theorem Room.one (R : Room n gs lim) (h1 : lim.rounds = 1) : (∃ D, (M144Stops.look n gs lim ()).1 = .no D) ↔ Against (rowsOf gs) :=
  ⟨fun ⟨_, h⟩ => one_against R.width h1 h, R.run⟩

/-! ## Rows before and after their constants are rounded -/

open Cleap.Bridge.M174Divide (tight)
open Cleap.Bridge.M87Exact (view Vec)
open Cleap.Bridge.M20Linear (gcds)

theorem view_div {g : Int} {C : Nat → Vec} : ∀ {xs : List Int}, (∀ x ∈ xs, g ∣ x) → g * view C (xs.map (· / g)) 0 = view C xs 0
  | [], _ => Int.mul_zero g
  | x :: xs, h => by
    show g * (x / g * C 0 0 + view (fun c => C (c + 1)) (xs.map (· / g)) 0) = x * C 0 0 + view (fun c => C (c + 1)) xs 0
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_ediv_cancel' (h x (.head _)), view_div fun x hx => h x (.tail _ hx)]

/-- **The tightened row is at least as strong in fractions**, and stronger where its constant was rounded. -/
theorem side_tight {Y : Nat → Int} {h : Int} (hh : 0 < h) (c : Con) (s : side Y h ((tight c).cs, (tight c).k) ≤ 0) : side Y h (c.cs, c.k) ≤ 0 := by
  unfold tight at s
  split at s
  · exact s
  · next hg =>
    have pos : (0 : Int) < gcds c.cs := by omega
    have round : c.k ≤ gcds c.cs * ceil c.k (gcds c.cs) := by
      have := (div_iff (d := gcds c.cs) (by omega) (-ceil c.k (gcds c.cs)) c.k).mpr (by omega)
      rw [Int.mul_neg] at this; omega
    have s : ceil c.k (gcds c.cs) * h + view (fun j => place Y h (j + 1)) (c.cs.map (· / (gcds c.cs : Int))) 0 ≤ 0 := s
    show c.k * h + view (fun j => place Y h (j + 1)) c.cs 0 ≤ 0
    rw [← view_div (g := gcds c.cs) M174Divide.gcds_each]
    have s := Int.mul_le_mul_of_nonneg_left s (Int.le_of_lt pos)
    rw [Int.mul_add, Int.mul_zero, ← Int.mul_assoc] at s
    have := Int.mul_le_mul_of_nonneg_right round (Int.le_of_lt hh)
    omega

/-- **A contradiction in fractions stays one.** The other way round fails: `M196Tests.half`. -/
theorem against_tight (a : Against (rowsOf gs)) : Against (rowsOf (gs.map tight)) := fun Y h hh hY hold => a Y h hh hY fun r hr => by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  exact side_tight hh c (hold _ (List.mem_map_of_mem (List.mem_map_of_mem hc)))

theorem tight_length (c : Con) : (tight c).cs.length = c.cs.length := by
  unfold tight; split
  · rfl
  · exact List.length_map ..

/-- **And it is one in whole numbers of the rows as they were written.** -/
theorem against_none (hn : ∀ g ∈ gs, g.cs.length = n) (a : Against (rowsOf (gs.map tight))) (y : List Nat) (hy : y.length = n) : ¬ Sol gs y := fun hs => by
  have hs := M174Divide.sol_tight.mpr hs
  refine a (fun j => (y.getD j 0 : Nat)) 1 (by decide) (fun j => Int.natCast_nonneg _) fun r hr => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  have wide : (tight d).cs.length = y.length := (tight_length d).trans ((hn d hd).trans hy.symm)
  have e := side_dot 1 y (fun j => (y.getD j 0 : Nat)) (tight d).cs 0 wide fun j _ => Int.one_mul _
  have h := of_decide_eq_true (hs _ hc)
  show (tight d).k * 1 + view (fun c _ => ((y.getD (c + 0) 0 : Nat) : Int)) (tight d).cs 0 ≤ 0
  rw [e, List.drop_zero]; omega

/-- **No row gets larger numbers.** -/
theorem total_tight (c : Con) : M95Reach.total ((tight c).cs, (tight c).k) ≤ M95Reach.total (c.cs, c.k) := by
  unfold tight
  split
  · exact Nat.le_refl _
  · next hg =>
    refine Nat.add_le_add ?_ ?_
    · show (-(-c.k / (gcds c.cs : Int))).natAbs ≤ c.k.natAbs
      rw [Int.natAbs_neg]
      exact Nat.le_trans (Int.natAbs_ediv_le_natAbs ..) (Nat.le_of_eq (Int.natAbs_neg _))
    · show ((c.cs.map (· / (gcds c.cs : Int))).map Int.natAbs).sum ≤ (c.cs.map Int.natAbs).sum
      generalize (gcds c.cs : Int) = g
      induction c.cs with
      | nil => exact Nat.le_refl _
      | cons x xs ih => exact Nat.add_le_add (Int.natAbs_ediv_le_natAbs ..) ih

theorem small_rows : small b n (M46Allow.initial gs).facts = true ↔ 2 ≤ b ∧ ∀ g ∈ gs, g.cs.length = n ∧ M95Reach.total (g.cs, g.k) < 2 ^ b := by
  have mem : ∀ f, f ∈ (M46Allow.initial gs).facts → ∃ g ∈ gs, f.2 = (g.cs, g.k) ∧ ∃ i, f.1 = .row i := fun f hf => by
    obtain ⟨⟨c, i⟩, hc, rfl⟩ := List.mem_map.mp hf
    exact ⟨c, List.fst_mem_of_mem_zipIdx hc, rfl, i, rfl⟩
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := small_facts h
    refine ⟨h1, fun g hg => ?_⟩
    have : (g.cs, g.k) ∈ (M46Allow.initial gs).facts.map (·.2) := initial_rows gs ▸ List.mem_map_of_mem hg
    obtain ⟨f, hf, e⟩ := List.mem_map.mp this
    exact ⟨by have := (h2 f hf).1; rw [e] at this; exact this, e ▸ h3 f hf⟩
  · intro ⟨h1, h2⟩
    unfold small
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1, List.all_eq_true.mpr fun f hf => ?_⟩
    obtain ⟨g, hg, e, i, hi⟩ := mem f hf
    obtain ⟨h3, h4⟩ := h2 g hg
    refine Bool.and_eq_true_iff.mpr ⟨by unfold M113Look.honest; rw [hi], (M113Look.spend_ok ..).mpr ?_⟩
    rw [e]
    exact ⟨congrArg (· + 1) h3, Nat.le_sub_one_of_lt h4⟩

theorem Room.tight (R : Room n gs lim) : Room n (gs.map tight) lim where
  width g hg := by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg; exact (tight_length c).trans (R.width c hc)
  size := by
    obtain ⟨h1, h2⟩ := small_rows.mp R.size
    refine small_rows.mpr ⟨h1, fun g hg => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact ⟨(tight_length c).trans (h2 c hc).1, Nat.lt_of_le_of_lt (total_tight c) (h2 c hc).2⟩
  last := R.last
  steps := by rw [List.length_map]; exact R.steps
  rounds := R.rounds

/-! ## The command's search -/

/-- **`#logic_neg_find`'s search says no** wherever no fractions of 0 or more satisfy the tightened rows. Its first round does. -/
theorem Room.command (R : Room n gs lim) (a : Against (rowsOf (gs.map M174Divide.tight))) : ∃ D, (M182Retry.look n gs lim ()).1 = .no D := by
  obtain ⟨D, h⟩ := R.tight.run a
  have e : ∃ D, (M174Divide.look n gs lim ()).1 = .no D := by
    unfold M174Divide.look
    generalize M144Stops.look n (gs.map M174Divide.tight) lim () = r at h ⊢
    obtain ⟨f, bs⟩ := r
    cases (h : f = .no D)
    exact ⟨_, rfl⟩
  obtain ⟨D, e⟩ := e
  exact ⟨D, by rw [M182Retry.look_keeps (fun why h => by rw [e] at h; cases h)]; exact e⟩

/-- **The command's limits have room** for up to ten unknowns and guards together, whose numbers have a sum below `2 ^ 46` in each guard. -/
theorem command_room (h : n + gs.length ≤ 10) (hg : ∀ g ∈ gs, g.cs.length = n ∧ M95Reach.total (g.cs, g.k) < 2 ^ 46) : Room n gs NegFind.commandLimits where
  width g h := (hg g h).1
  size := by
    have hb : 46 ≤ room NegFind.commandLimits.caps.table n := by
      show 46 ≤ 1023 / (2 * (n + 1))
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    exact small_rows.mpr ⟨by omega, fun g h => ⟨(hg g h).1, Nat.lt_of_lt_of_le (hg g h).2 (Nat.pow_le_pow_right (by decide) hb)⟩⟩
  last := by decide
  steps := Nat.le_trans (Nat.pow_le_pow_right (by decide) h) (by decide)
  rounds := by decide

end Cleap.Bridge.M196Round
