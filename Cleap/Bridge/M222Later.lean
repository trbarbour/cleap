import Cleap.Bridge.M175Cut
import Cleap.Bridge.M222Sum

/-!
# Cleap.Bridge.M222Later: what the sums of unknowns guarantee in the second half of the command's search (step M222, an experiment)

doc/TASK-LEAN-AFTER-1635.md M222; doc/reports/REPORT-M222.md. The second half of `#logic_neg_find`'s search bounds each unknown and each sum or difference of two, and it drops facts that a new one implies. Here its first two rounds are followed.

* `Stage`: a state within the first round. A fact may be dropped, but one that implies it is there.
* `Stage.gain`: one bound. The new fact has every limit that holds for the sum, and a sum that is `Spared` takes no place.
* `bounds_go`, `sums_go`, `cuts_go`: the three parts of the round. `last_round`: the round after it.
* `Pairs`: what is asked of a request and the limits. `Limited`: a contradiction of the guards with the limits of some sums, rounded down.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M222Later

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Tab Eqn State Corner Best start push lowest implied tryPoint)
open Cleap.Bridge.M41Pair (Direction directions common objective)
open Cleap.Bridge.M57Bits (Gauge len len_le)
open Cleap.Bridge.M76Loop (Meter)
open Cleap.Bridge.M80Search (Over implied_self implied_trans)
open Cleap.Bridge.M83Sums (Engine secondHalf Place)
open Cleap.Bridge.M92Joint (Limits Caps Inner Notes Kept)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M97Rounds (size_iff)
open Cleap.Bridge.M113Look (small small_size small_facts InRound)
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M162Found (seen propose_told)
open Cleap.Bridge.M175Cut (later_cases later_admit cut_proposed propose_two left)
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M46Allow (largest)
open Cleap.Bridge.M204Bound
open Cleap.Bridge.M213Replay
open Cleap.Bridge.M213Second (bound_free need_names name_below need_le divisorsOf walk_count)
open Cleap.Bridge.M222Sum

variable {ν μ : Type} {n b c M : Nat} {gs : List Con} {st₀ : State} {st : M51Retire.State} {t u : Tab} {lim : M51Retire.Limits}

/-! ## The state within a round -/

/-- **The state after `k` new facts of a round**, which began with `st₀` and the counter `z`. The facts of the beginning are there, or others that imply them (`covers`). -/
structure Stage (n : Nat) (gs : List Con) (c M : Nat) (st₀ : State) (z k : Nat) (st : M51Retire.State) : Prop where
  start : Told n gs st₀
  told : Told n gs (seen st)
  longer : Longer st₀ (seen st)
  narrow : Narrow c n gs st.lines
  facts : ∀ f ∈ (seen st).facts, f ∈ st₀.facts ∨ Below M f.2
  covers : Over st₀.facts (seen st).facts
  count : st.facts.length ≤ st₀.facts.length + k
  lines : st.lines.length ≤ st₀.lines.length + 2 * k
  added : z ≤ st.added ∧ (st.added = z → (seen st).facts = st₀.facts)

theorem seen_touch (st : M51Retire.State) (ps : List (Int × Src)) : seen (st.touch ps) = seen st :=
  congrArg (State.mk st.lines · false) (M80Search.touch_names st ps)

theorem Stage.touch {z k : Nat} (S : Stage n gs c M st₀ z k st) (ps : List (Int × Src)) : Stage n gs c M st₀ z k (st.touch ps) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := S
  have e := seen_touch st ps
  exact ⟨h0, e ▸ h1, e ▸ h2, h3, e ▸ h4, e ▸ h5, by show (List.map _ _).length ≤ _; rw [List.length_map]; exact h6, h7, e ▸ h8⟩

/-- The lines of a new fact are narrow, if its first sum is. -/
theorem propose_narrow {ls ls' : List Line} (h : Narrow c n gs ls) {ps : List (Int × Src)} (hp : M66Find.need n gs ls ps ≤ c) {d : Row → Nat} {s : Src} {r : Row}
    (e : M51Retire.propose n gs ls ps d = some (ls', s, r)) : Narrow c n gs ls' := by
  have := Narrow.add (st := ⟨ls, [], false⟩) h 1 hp d
  rw [M213Replay.add_eq, show fact n gs ls ps d = some (ls', s, r) from e] at this
  exact this

/-- **One more fact.** -/
theorem Stage.add {z k : Nat} (S : Stage n gs c M st₀ z k st) (he : lim.evict = false) {ps : List (Int × Src)} {d : Row → Nat} {ls : List Line} {s : Src} {r : Row}
    (e : M51Retire.propose n gs st.lines ps d = some (ls, s, r)) (hp : M66Find.need n gs st.lines ps ≤ c) (hr : Below M r) : Stage n gs c M st₀ z (k + 1) (st.add lim n gs ps d) := by
  have over : Over (seen st).facts (seen (st.add lim n gs ps d)).facts := M80Search.add_over he st ps d
  rcases later_cases (n := n) (gs := gs) he st ps d with ⟨e1, e2, e3⟩ | ⟨ls', s', r', l, e', e1, hl, e2, e3⟩
  · have same : seen (st.add lim n gs ps d) = seen st := by unfold seen; rw [e1, e2]
    exact ⟨S.start, same ▸ S.told, same ▸ S.longer, e2 ▸ S.narrow, same ▸ S.facts, same ▸ S.covers, by rw [e1]; exact Nat.le_succ_of_le S.count, by rw [e2]; have := S.lines; omega,
      by rw [e3, same]; exact S.added⟩
  · rw [e] at e'; cases e'
    obtain ⟨t, xs, hx⟩ := propose_told S.told.even.lines e
    have here : ∀ f ∈ (seen (st.add lim n gs ps d)).facts, f ∈ (seen st).facts ∨ f = (s, r) := fun f hf => by
      rcases M80Search.add_one (lim := lim) (n := n) (gs := gs) st ps d with ⟨e4, _⟩ | ⟨a, left, _, h5, h6, h7⟩
      · rw [e3] at e4; exact absurd e4 (by omega)
      · rw [e1, List.getLast?_concat] at h5
        have ha : a = (s, r) := (Option.some.inj h5).symm
        have hf : f ∈ left ++ [a] := h6 ▸ hf
        rcases List.mem_append.mp hf with hf | hf
        · exact .inl (h7 f hf)
        · exact .inr ((List.mem_singleton.mp hf).trans ha)
    have old : ∀ f ∈ (seen st).facts, say n gs ls f.1 = .ok f.2 := fun f hf => by rw [hx]; exact say_more (S.told.facts f hf) xs
    have told : Told n gs (seen (st.add lim n gs ps d)) := by
      refine ⟨⟨by show ∀ l ∈ (st.add lim n gs ps d).lines, _; rw [e2]; exact t.even.lines, fun f hf => ?_⟩, fun f hf => ?_⟩
      · exact (here f hf).elim (S.told.even.facts f) fun e => e ▸ t.even.facts _ (.head _)
      · show say n gs (st.add lim n gs ps d).lines f.1 = _
        rw [e2]; exact (here f hf).elim (old f) fun e => e ▸ t.facts _ (.head _)
    refine ⟨S.start, told, S.longer.trans ⟨xs, e2.trans hx⟩, e2 ▸ propose_narrow S.narrow hp e, fun f hf => (here f hf).elim (S.facts f) fun e => .inr (e ▸ hr), ?_, ?_, ?_, ?_⟩
    · exact M80Search.over_trans (n := n) S.start.even.facts S.told.even.facts told.even.facts S.covers over
    · rw [e1, List.length_append]; have := S.count; show _ + 1 ≤ _; omega
    · rw [e2]; have := propose_two e; have := S.lines; omega
    · rw [e3]; have := S.added.1; exact ⟨by omega, fun h => absurd h (by omega)⟩

/-! ## One bound -/

/-- A fact of the state implies `sum ≤ B`. -/
def HasCap (n : Nat) (dir : Direction) (B : Int) (st : M51Retire.State) : Prop := ∃ f ∈ (seen st).facts, implied (capRow n dir B) f.2 = true

theorem HasCap.over {st' : M51Retire.State} {dir : Direction} {B : Int} (told : Told n gs (seen st)) (told' : Told n gs (seen st')) (o : Over (seen st).facts (seen st').facts)
    (h : HasCap n dir B st) : HasCap n dir B st' := by
  obtain ⟨f, hf, i⟩ := h
  obtain ⟨f', hf', i'⟩ := o f hf
  exact ⟨f', hf', implied_trans (n := n) (a := (.row 0, capRow n dir B)) (capRow_length ..) (told.even.facts f hf) (told'.even.facts f' hf') i i'⟩

/-- The sum for a bound needs no more bits than the table, as in step M213. -/
theorem need_aimed {dir : Direction} {s : Src} (A : Aimed n gs st₀ dir s u) (h : small b n st₀.facts = true) {st' : State} (long : Longer st₀ st') (r' : InRound n st₀.facts u) {r : Eqn}
    (hr : r ∈ u.eqns) : M66Find.needSum n gs st'.lines (lowest (u.parts r)) ≤ 2 * (b * (n + 1)) + 1 := by
  obtain ⟨ρ, real⟩ := A.real
  have size := small_size h r'
  have col : ∀ p ∈ u.parts r, p.2 ∈ M187Enough.all n st₀ := fun p hp => by
    have hm := (List.of_mem_zip (List.mem_filter.mp hp).1).2
    exact (List.mem_cons.mp (A.fine.columns _ hm)).resolve_left fun e => (e ▸ real.columns _ hm : Knows n gs st₀ ρ (.unknown n)).place
  refine need_names (fun p hp r e => ?_) (M196Round.lowest_le fun p hp => Nat.le_trans (M76Loop.parts_fits hr p hp) size) ?_ (by have := (small_facts h).1; omega)
  · obtain ⟨q, hq, e'⟩ := lowest_names _ p hp
    exact name_below A.told h long (e' ▸ col q hq) e
  · rw [M196Round.lowest_length]; have := M196Round.parts_length u r; have := A.width; omega

/-- No number of the new fact is larger than one of the table. -/
theorem exact_below {dir : Direction} (F : Fits n dir) (one : 1 ≤ M) {r : Eqn} {den : Int} {row : Row} (E : Aimed.Exact n dir (r.const / den) row) (hM : r.const.natAbs ≤ M) : Below M row := fun i => by
  cases i with
  | zero =>
    show row.2.natAbs ≤ M
    rw [E.const, Int.natAbs_neg]
    exact Nat.le_trans (Int.natAbs_ediv_le_natAbs ..) hM
  | succ i =>
    show (row.1.getD i 0).natAbs ≤ M
    by_cases hi : i < n
    · rw [E.coefs i hi]; exact Nat.le_trans (F.small i) one
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [E.wide]; omega)]; exact Nat.zero_le _

/-- **One bound**: it takes one place, and none if the sum is `Spared`. Then the state has every limit that holds for the sum in fractions, rounded down. -/
theorem Stage.gain {z k e : Nat} (S : Stage n gs c (2 ^ (b * (n + 1)) - 1) st₀ z k st) (he : lim.evict = false) (hs : small b n st₀.facts = true) (hR : 2 * (b * (n + 1)) + 1 ≤ c) {dir : Direction} {s : Src}
    (A : Aimed n gs st₀ dir s u) (r' : InRound n st₀.facts u) (F : Fits n dir) {D : Row → Nat} (hD : Aimed.Reduces n dir D) {r : Eqn} (hr : r ∈ u.eqns) (ho : r.owner = s) (up : ∀ x ∈ r.entries, 0 ≤ x)
    (claim : e = 1 ∨ (e = 0 ∧ Spared n (st₀.facts.map (·.2)) dir)) (room : st₀.facts.length + (k + e) ≤ lim.facts) (archive : st₀.lines.length + 2 * (k + e) ≤ lim.archive) :
    M66Find.need n gs st.lines (lowest (u.parts r)) ≤ c ∧ ∃ k', k' ≤ k + e ∧ Stage n gs c (2 ^ (b * (n + 1)) - 1) st₀ z k' (st.add lim n gs (lowest (u.parts r)) D) ∧
      Over (seen st).facts (seen (st.add lim n gs (lowest (u.parts r)) D)).facts ∧ ∀ B, UnderSum (st₀.facts.map (·.2)) dir B → HasCap n dir B (st.add lim n gs (lowest (u.parts r)) D) := by
  have need : M66Find.need n gs st.lines (lowest (u.parts r)) ≤ c := Nat.le_trans need_le (Nat.le_trans (need_aimed A hs (st' := seen st) S.longer r' hr) hR)
  refine ⟨need, ?_⟩
  obtain ⟨ls, x, row, prop, E⟩ := A.exact F S.told S.longer hD hr ho up
  have prop : M51Retire.propose n gs st.lines (lowest (u.parts r)) D = some (ls, x, row) := prop
  have cap : ∀ B, UnderSum (st₀.facts.map (·.2)) dir B → implied (capRow n dir B) row = true := fun B H =>
    Exact.capped E (by have := Int.ediv_lt_of_lt_mul A.fine.good.pos (A.bounded F.within H hr ho); omega)
  have wide := S.told.even.facts
  rcases claim with rfl | ⟨rfl, sp⟩
  · have one : 1 ≤ 2 ^ (b * (n + 1)) - 1 := by
      have := Nat.pow_le_pow_right Nat.two_pos (show 1 ≤ b * (n + 1) from Nat.mul_pos (by have := (small_facts hs).1; omega) (Nat.succ_pos n)); omega
    have large := size_iff.mp (small_size hs r') r.const (.tail _ (List.mem_flatMap.mpr ⟨r, hr, .head _⟩))
    have S' := S.add he prop need (exact_below F one E large)
    refine ⟨k + 1, Nat.le_refl _, S', M80Search.add_over he st _ _, fun B H => ?_⟩
    obtain ⟨f, hf, i⟩ := later_admit (lim := lim) prop (by
      unfold left
      have := S.count; have := S.lines
      exact Nat.lt_min.mpr ⟨by omega, (Nat.le_div_iff_mul_le Nat.two_pos).mpr (by omega)⟩)
    exact ⟨f, hf, implied_trans (n := n) (a := (.row 0, capRow n dir B)) (b := (.row 0, row)) (capRow_length ..) E.wide (S'.told.even.facts f hf) (cap B H) i⟩
  · -- A fact that is there implies the new row, so that the state stays as it is.
    obtain ⟨f, hf, i⟩ := A.spared F.within sp hr ho up
    obtain ⟨f', hf', i'⟩ := S.covers f hf
    have i := implied_trans (n := n) (a := (.row 0, row)) E.wide (S.start.even.facts f hf) (wide f' hf') (i row E) i'
    have same : st.add lim n gs (lowest (u.parts r)) D = st := by
      unfold M51Retire.State.add
      rw [prop]
      dsimp only
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
      exact ite_eq_left (List.any_eq_true.mpr ⟨g, hg, i⟩)
    rw [same]
    exact ⟨k, Nat.le_refl _, S, fun a ha => ⟨a, ha, implied_self _⟩, fun B H => ⟨f', hf', implied_trans (n := n) (a := (.row 0, capRow n dir B)) (b := (.row 0, row)) (capRow_length ..) E.wide (wide f' hf') (cap B H) i⟩⟩

/-! ## The bounds of the unknowns and of the sums -/

/-- The new facts that these sums can give, without those that are said to be spared. -/
def cost (spared dirs : List Direction) : Nat := (dirs.filter fun d => !spared.contains d).length

theorem cost_cons (spared : List Direction) (d : Direction) (ds : List Direction) : cost spared (d :: ds) = (if spared.contains d then 0 else 1) + cost spared ds := by
  unfold cost
  cases h : spared.contains d
  · rw [List.filter_cons_of_pos (by rw [h]; rfl), List.length_cons]; show _ = 1 + _; omega
  · rw [List.filter_cons_of_neg (by rw [h]; decide)]; show _ = 0 + _; omega

section Loop

variable {early : M63Joined.Early} {k₀ : Inner} {w : Notes ν μ}

/-- What the check before a sum makes of a state. The facts that it names are touched, but for a division. -/
theorem kept_add (a : Kept M51Retire.State ν μ) (p : Place) (ps : List (Int × Src)) (d : Row → Nat) : (a.add (secondHalf n gs lim early) n gs k₀ w p ps d).held.st =
    if M83Sums.estimate n gs a.held.st.lines p ps ≤ k₀.rounds then (secondHalf n gs lim early).add a.held.st p ps d else a.held.st := by
  rw [M92Joint.add_held]
  unfold M83Sums.gated
  dsimp only
  split
  · next h => exact (ite_eq_left h).symm
  · next h => exact (ite_eq_right h).symm

theorem visit_none {σ : Type} (no : ∀ y, tryPoint n gs y = none) (t : Tab) (a : Kept σ ν μ) : ∃ a', M92Joint.visit n gs w t a = (none, a') ∧ a'.held = a.held := by
  unfold M92Joint.visit
  cases t.corner n with
  | none => exact ⟨_, rfl, rfl⟩
  | some y => dsimp only; rw [no y]; exact ⟨_, rfl, rfl⟩

/-- No entry of the equation is below 0 where the search ends at a largest value. -/
theorem ends_up {j fuel k : Nat} {r : Eqn} (g : M87Exact.Good u) (hr : r ∈ u.eqns) (e : t.bound j fuel = (.bounded u r, k)) : ∀ x ∈ r.entries, 0 ≤ x := by
  obtain ⟨h1, h2⟩ := M213Fact.ends_shape j fuel e
  have none_ : u.enters r (· < 0) = none := by unfold grows at h1; rw [h2] at h1; exact h1
  exact M162Clash.enters_none (g.wide r hr) none_

theorem unit_fits {j : Nat} (hj : j < n) : Fits n [(1, j)] := by
  have e : ∀ i, coef [(1, j)] i = if j = i then 1 else 0 := fun i => by show 1 * (if j = i then (1 : Int) else 0) + 0 = _; omega
  exact ⟨fun i => by rw [e]; split <;> decide, ⟨j, hj, by rw [e, ite_eq_left rfl]; decide⟩, fun cj h => by rw [List.mem_singleton.mp h]; exact hj, Nat.le_succ 1⟩

theorem unit_reduces {j : Nat} (hj : j < n) : Aimed.Reduces n [(1, j)] fun row => (row.1.getD j 0).toNat := fun sum k _ _ h => by
  have e : coef [(1, j)] j = 1 := by show 1 * (if j = j then (1 : Int) else 0) + 0 = _; rw [ite_eq_left rfl]; rfl
  show (sum.1.getD j 0).toNat = k
  rw [h j hj, e, Int.mul_one]; rfl

/-- The common factor of a row whose coefficients are `k`, `-k` and 0. -/
theorem common_reduces {dir : Direction} (F : Fits n dir) : Aimed.Reduces n dir common := fun sum k hk wide h => by
  have divides : ∀ c ∈ sum.1, c = 0 ∨ c.natAbs = k := fun c hc => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
    have e : sum.1.getD i 0 = c := (List.getD_eq_getElem?_getD ..).trans (congrArg (Option.getD · 0) hi)
    have hi := wide ▸ (List.getElem?_eq_some_iff.mp hi).1
    rw [← e, h i hi]
    rcases (show coef dir i = 0 ∨ coef dir i = 1 ∨ coef dir i = -1 by have := F.small i; omega) with c | c | c
    · rw [c]; exact .inl (Int.mul_zero _)
    · rw [c]; exact .inr (by omega)
    · rw [c]; exact .inr (by omega)
  have go : ∀ (cs : List Int) (g : Nat), (∀ c ∈ cs, c = 0 ∨ c.natAbs = k) → (g = 0 ∨ g = k) →
      (cs.foldl (fun g c => g.gcd c.natAbs) g = 0 ∨ cs.foldl (fun g c => g.gcd c.natAbs) g = k) ∧ (g = k ∨ (∃ c ∈ cs, c ≠ 0) → cs.foldl (fun g c => g.gcd c.natAbs) g = k) := by
    intro cs
    induction cs with
    | nil => exact fun g _ h => ⟨h, fun h => h.resolve_right fun ⟨_, h, _⟩ => nomatch h⟩
    | cons c cs ih =>
      intro g hc hg
      rw [List.foldl_cons]
      have next : g.gcd c.natAbs = 0 ∨ g.gcd c.natAbs = k := by
        rcases hg with rfl | rfl <;> rcases hc c (.head _) with rfl | e
        · exact .inl rfl
        · rw [e, Nat.gcd_zero_left]; exact .inr rfl
        · exact .inr (Nat.gcd_zero_right _)
        · rw [e, Nat.gcd_self]; exact .inr rfl
      obtain ⟨h1, h2⟩ := ih (g.gcd c.natAbs) (fun c h => hc c (.tail _ h)) next
      refine ⟨h1, fun h => h2 ?_⟩
      by_cases z : c = 0
      · subst z
        rcases h with rfl | ⟨x, hx, ne⟩
        · exact .inl (Nat.gcd_zero_right _)
        · cases hx with
          | head => exact absurd rfl ne
          | tail _ hx => exact .inr ⟨x, hx, ne⟩
      · have e := (hc c (.head _)).resolve_left z
        rcases hg with rfl | rfl
        · rw [e, Nat.gcd_zero_left]; exact .inl rfl
        · rw [e, Nat.gcd_self]; exact .inl rfl
  obtain ⟨i, hi, ne⟩ := F.some_
  refine (go sum.1 0 divides (.inl rfl)).2 (.inr ⟨sum.1.getD i 0, ?_, ?_⟩)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (wide ▸ hi)]; exact List.getElem_mem _
  · rw [h i hi]; exact Int.mul_ne_zero (by omega) ne

/-- **What a round starts from**: small facts, tables and sums that have room, no whole point of the guards, and a reason for each sum that is said to be spared. -/
structure Ground (n b : Nat) (gs : List Con) (lim : M51Retire.Limits) (k₀ : Inner) (spared : List Direction) (st₀ : State) : Prop where
  told : Told n gs st₀
  small_ : small b n st₀.facts = true
  tables : 2 * (b * (n + 1)) + 1 ≤ k₀.table
  sums : 2 * (b * (n + 1)) + 1 ≤ k₀.rounds
  stays : lim.evict = false
  point : ∀ y, tryPoint n gs y = none
  spares : ∀ d ∈ spared, Spared n (st₀.facts.map (·.2)) d

/-- **How a part of the round ends**: no more new facts than the sums cost, and every limit that holds for one of them. -/
structure Passed (n b : Nat) (gs : List Con) (c : Nat) (st₀ : State) (z k : Nat) (spared dirs : List Direction) (st st' : M51Retire.State) : Prop where
  stage : ∃ k', k' ≤ k + cost spared dirs ∧ Stage n gs c (2 ^ (b * (n + 1)) - 1) st₀ z k' st'
  over : Over (seen st).facts (seen st').facts
  caps : ∀ d ∈ dirs, ∀ B, UnderSum (st₀.facts.map (·.2)) d B → HasCap n d B st'

theorem Ground.claim {spared : List Direction} (G : Ground n b gs lim k₀ spared st₀) (d : Direction) :
    (if spared.contains d then 0 else 1) = 1 ∨ ((if spared.contains d then 0 else 1) = 0 ∧ Spared n (st₀.facts.map (·.2)) d) := by
  by_cases h : spared.contains d = true
  · exact .inr ⟨ite_eq_left h, G.spares d (List.contains_iff_mem.mp h)⟩
  · exact .inl (ite_eq_right h)

/-- The first sum, and then the others. -/
theorem Passed.cons {z k : Nat} {spared dirs : List Direction} {d : Direction} {s₁ s₂ s₃ : M51Retire.State} (told : Told n gs (seen s₁))
    (h1 : ∃ k', k' ≤ k + (if spared.contains d then 0 else 1) ∧ Stage n gs c (2 ^ (b * (n + 1)) - 1) st₀ z k' s₂) (o : Over (seen s₁).facts (seen s₂).facts)
    (hc : ∀ B, UnderSum (st₀.facts.map (·.2)) d B → HasCap n d B s₂) (h2 : ∀ k', k' ≤ k + (if spared.contains d then 0 else 1) → Stage n gs c (2 ^ (b * (n + 1)) - 1) st₀ z k' s₂ →
      Passed n b gs c st₀ z k' spared dirs s₂ s₃) : Passed n b gs c st₀ z k spared (d :: dirs) s₁ s₃ := by
  obtain ⟨k₁, le₁, S₁⟩ := h1
  obtain ⟨⟨k₂, le₂, S₂⟩, o₂, c₂⟩ := h2 k₁ le₁ S₁
  refine ⟨⟨k₂, by rw [cost_cons]; omega, S₂⟩, M80Search.over_trans (n := n) told.even.facts S₁.told.even.facts S₂.told.even.facts o o₂, fun d' hd B H => ?_⟩
  cases hd with
  | head => exact (hc B H).over S₁.told S₂.told o₂
  | tail _ hd => exact c₂ d' hd B H

/-- **The bounds of the unknowns, one after another.** None is refused, and none runs out of steps. -/
theorem bounds_go {spared : List Direction} (G : Ground n b gs lim k₀ spared st₀) {z : Nat} : ∀ (js : List Nat) (fuel k : Nat) {t : Tab} (a : Kept M51Retire.State ν μ), (∀ j ∈ js, j < n) → Seat n gs st₀ t →
      Stage n gs k₀.rounds (2 ^ (b * (n + 1)) - 1) st₀ z k a.held.st → st₀.facts.length + (k + cost spared (js.map fun j => [(1, j)])) ≤ lim.facts →
      st₀.lines.length + 2 * (k + cost spared (js.map fun j => [(1, j)])) ≤ lim.archive → js.length * (choose (n + st₀.facts.length) n - 1) ≤ fuel →
      ∃ fuel' a', M92Joint.bounds (secondHalf n gs lim early) n gs k₀ w js fuel t a = (none, fuel', a') ∧ fuel ≤ fuel' + js.length * (choose (n + st₀.facts.length) n - 1) ∧
        Passed n b gs k₀.rounds st₀ z k spared (js.map fun j => [(1, j)]) a.held.st a'.held.st := by
  intro js
  induction js with
  | nil => intro fuel k t a _ _ S _ _ _; exact ⟨fuel, a, rfl, Nat.le_add_right .., ⟨k, Nat.le_add_right .., S⟩, fun a ha => ⟨a, ha, implied_self _⟩, nofun⟩
  | cons j js ih =>
    intro fuel k t a hj T S room archive steps
    rw [List.map_cons, cost_cons] at room archive
    rw [List.length_cons, Nat.succ_mul] at steps
    have jn := hj j (.head _)
    obtain ⟨s', e⟩ := bound_free (g := (w.meter k₀).toGauge) G.small_ G.tables j fuel a.tables T.round
    have uses := bound_uses (j := j) T.stand.fine (fun r hr _ => T.stand.low r hr) fuel
    rw [M187Enough.all_length, T.stand.width] at uses
    have T' := T.bound j fuel
    have ends := T.stand.bound_ends (j := j) (fuel := fuel) (by omega)
    have free := fun B (H : UnderSum (st₀.facts.map (·.2)) [(1, j)] B) => fun {u k} (h : t.bound j fuel = (.unbounded u, k)) (T : Seat n gs st₀ u) => (T.aimed G.told jn).unbounded (unit_fits jn).within H rfl h
    have up := fun {u r k} (g : M87Exact.Good u) (hr : r ∈ u.eqns) (h : t.bound j fuel = (.bounded u r, k)) => ends_up g hr h
    unfold M92Joint.bounds
    dsimp only
    rw [e]
    clear e
    revert uses T' ends free up
    generalize t.bound j fuel = best
    obtain ⟨best, left⟩ := best
    intro uses T' ends free up
    dsimp only at uses
    cases best with
    | spent => exact absurd rfl (ends left)
    | unbounded u =>
      dsimp only
      obtain ⟨a', e1, e2⟩ := visit_none (w := w) G.point u { a with tables := s' }
      rw [e1]
      dsimp only
      have e2 : a'.held = a.held := e2
      obtain ⟨fuel', a'', h1, h2, h3⟩ := ih left k a' (fun j h => hj j (.tail _ h)) T' (e2 ▸ S) (by omega) (by omega) (by omega)
      refine ⟨fuel', a'', h1, by rw [List.length_cons, Nat.succ_mul]; omega, ?_⟩
      rw [e2] at h3
      obtain ⟨⟨k', le, S'⟩, o, c⟩ := h3
      refine ⟨⟨k', by rw [List.map_cons, cost_cons]; omega, S'⟩, o, fun d hd B H => ?_⟩
      cases hd with
      | head => exact (free B H rfl T').elim
      | tail _ hd => exact c d hd B H
    | bounded u q =>
      obtain ⟨T', hq, ho⟩ := T'
      dsimp only
      generalize ea : Kept.add (secondHalf n gs lim early) n gs k₀ w _ (.bound j) (lowest (u.parts q)) _ = a₁
      obtain ⟨need, k', le, S', o, cap⟩ := (S.touch (lowest (u.parts q))).gain G.stays G.small_ G.sums (T'.aimed G.told jn) T'.round (unit_fits jn) (unit_reduces jn) hq ho (up T'.stand.fine.good hq rfl)
        (G.claim [(1, j)]) (by omega) (by omega)
      have st₁ : a₁.held.st = (a.held.st.touch (lowest (u.parts q))).add lim n gs (lowest (u.parts q)) fun row => (row.1.getD j 0).toNat := by
        rw [← ea, kept_add]; exact ite_eq_left need
      rw [← st₁] at S' o cap
      rw [seen_touch] at o
      obtain ⟨a', e1, e2⟩ := visit_none (w := w) G.point u a₁
      rw [e1]
      dsimp only
      obtain ⟨fuel', a'', h1, h2, -⟩ := ih left k' a' (fun j h => hj j (.tail _ h)) T' (e2 ▸ S') (by omega) (by omega) (by omega)
      refine ⟨fuel', a'', h1, by rw [List.length_cons, Nat.succ_mul]; omega, Passed.cons S.told ⟨k', le, S'⟩ o cap fun k'' le' S'' => ?_⟩
      have le' : k'' ≤ k + (if spared.contains [(1, j)] then 0 else 1) := le'
      obtain ⟨_, _, h1', -, h3⟩ := ih left k'' a' (fun j h => hj j (.tail _ h)) T' (e2 ▸ S'') (by omega) (by omega) (by omega)
      rw [h1] at h1'; cases h1'
      exact e2 ▸ h3

/-- **The bounds of the sums, one after another.** -/
theorem sums_go {spared : List Direction} (G : Ground n b gs lim k₀ spared st₀) {z : Nat} : ∀ (ds : List Direction) (fuel k : Nat) {t : Tab} (a : Kept M51Retire.State ν μ), (∀ d ∈ ds, Fits n d) → Seat n gs st₀ t →
      Stage n gs k₀.rounds (2 ^ (b * (n + 1)) - 1) st₀ z k a.held.st → st₀.facts.length + (k + cost spared ds) ≤ lim.facts →
      st₀.lines.length + 2 * (k + cost spared ds) ≤ lim.archive → ds.length * (choose (n + st₀.facts.length + 1) n - 1) ≤ fuel →
      ∃ fuel' a', M92Joint.sums (secondHalf n gs lim early) n gs k₀ w ds fuel t a = (none, fuel', a') ∧ fuel ≤ fuel' + ds.length * (choose (n + st₀.facts.length + 1) n - 1) ∧
        Passed n b gs k₀.rounds st₀ z k spared ds a.held.st a'.held.st := by
  intro ds
  induction ds with
  | nil => intro fuel k t a _ _ S _ _ _; exact ⟨fuel, a, rfl, Nat.le_add_right .., ⟨k, Nat.le_add_right .., S⟩, fun a ha => ⟨a, ha, implied_self _⟩, nofun⟩
  | cons d ds ih =>
    intro fuel k t a hf T S room archive steps
    rw [cost_cons] at room archive
    rw [List.length_cons, Nat.succ_mul] at steps
    have F := hf d (.head _)
    have A := Summed.start T F
    have bits : M57Bits.longest (M57Bits.numbers (objective n t d)) ≤ k₀.table :=
      Nat.le_trans (M113Look.row_size (small_size G.small_ A.round)) (by have := G.tables; omega)
    obtain ⟨s', e⟩ := bound_free (g := (w.meter k₀).toGauge) G.small_ G.tables n fuel a.tables A.round
    have uses := bound_uses (j := n) A.fine (fun r hr ne => A.low r (known_mem.mpr ⟨hr, ne⟩)) fuel
    rw [List.length_cons, M187Enough.all_length, A.width] at uses
    have A' := A.bound fuel
    have ends := T.stand.sum_ends d F.within (fuel := fuel) (by omega)
    have free := fun B (H : UnderSum (st₀.facts.map (·.2)) d B) => fun {u k} (h : (withSum n t d).bound n fuel = (.unbounded u, k)) (A : Summed n gs st₀ d u) => (A.aimed G.told).unbounded F.within H rfl h
    have up := fun {u r k} (g : M87Exact.Good u) (hr : r ∈ u.eqns) (h : (withSum n t d).bound n fuel = (.bounded u r, k)) => ends_up g hr h
    unfold M92Joint.sums
    dsimp only
    rw [ite_eq_left bits, show (w.meter k₀).bound n fuel { t with eqns := t.eqns ++ [objective n t d] } (M92Joint.note w (.objective t d) a).tables = _ from e]
    clear e
    revert uses A' ends free up
    generalize (withSum n t d).bound n fuel = best
    obtain ⟨best, left⟩ := best
    intro uses A' ends free up
    dsimp only at uses
    cases best with
    | spent => exact absurd rfl (ends left)
    | unbounded u =>
      dsimp only
      obtain ⟨a', e1, e2⟩ := visit_none (w := w) G.point (Tab.known n u) { M92Joint.note w (.objective t d) a with tables := s' }
      rw [show M92Joint.visit n gs w { u with eqns := u.eqns.filter (·.owner != .unknown n) } _ = _ from e1]
      dsimp only
      have e2 : a'.held = a.held := e2
      obtain ⟨fuel', a'', h1, h2, h3⟩ := ih left k a' (fun j h => hf j (.tail _ h)) A'.seat (e2 ▸ S) (by omega) (by omega) (by omega)
      refine ⟨fuel', a'', h1, by rw [List.length_cons, Nat.succ_mul]; omega, ?_⟩
      rw [e2] at h3
      obtain ⟨⟨k', le, S'⟩, o, c⟩ := h3
      refine ⟨⟨k', by rw [cost_cons]; omega, S'⟩, o, fun d hd B H => ?_⟩
      cases hd with
      | head => exact (free B H rfl A').elim
      | tail _ hd => exact c d hd B H
    | bounded u q =>
      obtain ⟨A', hq, ho⟩ := A'
      dsimp only
      generalize ea : Kept.add (secondHalf n gs lim early) n gs k₀ w _ (.sum d) (lowest (u.parts q)) _ = a₁
      obtain ⟨need, k', le, S', o, cap⟩ := (S.touch (lowest (u.parts q))).gain G.stays G.small_ G.sums (A'.aimed G.told) A'.round F (common_reduces F) hq ho (up A'.fine.good hq rfl)
        (G.claim d) (by omega) (by omega)
      have st₁ : a₁.held.st = (a.held.st.touch (lowest (u.parts q))).add lim n gs (lowest (u.parts q)) common := by
        rw [← ea, kept_add]; exact ite_eq_left need
      rw [← st₁] at S' o cap
      rw [seen_touch] at o
      obtain ⟨a', e1, e2⟩ := visit_none (w := w) G.point (Tab.known n u) a₁
      rw [show M92Joint.visit n gs w { u with eqns := u.eqns.filter (·.owner != .unknown n) } _ = _ from e1]
      dsimp only
      obtain ⟨fuel', a'', h1, h2, -⟩ := ih left k' a' (fun j h => hf j (.tail _ h)) A'.seat (e2 ▸ S') (by omega) (by omega) (by omega)
      refine ⟨fuel', a'', h1, by rw [List.length_cons, Nat.succ_mul]; omega, Passed.cons S.told ⟨k', le, S'⟩ o cap fun k'' le' S'' => ?_⟩
      obtain ⟨_, _, h1', -, h3⟩ := ih left k'' a' (fun j h => hf j (.tail _ h)) A'.seat (e2 ▸ S'') (by omega) (by omega) (by omega)
      rw [h1] at h1'; cases h1'
      exact e2 ▸ h3

/-! ## The divisions of the facts -/

/-- The facts that a round begins with have no number longer than its tables. -/
theorem Ground.below {spared : List Direction} (G : Ground n b gs lim k₀ spared st₀) : ∀ f ∈ st₀.facts, Below (2 ^ (b * (n + 1)) - 1) f.2 :=
  (M97Rounds.start_below (by
    have := Nat.pow_le_pow_right Nat.two_pos (show 1 ≤ b * (n + 1) from Nat.mul_pos (by have := (small_facts G.small_).1; omega) (Nat.succ_pos n)); omega)).mp
    (size_iff.mp (small_size G.small_ ⟨0, .refl⟩))

/-- **One division of a fact that the round began with**, also where that fact was dropped since. -/
theorem Stage.cut {z k : Nat} {a : Kept M51Retire.State ν μ} (S : Stage n gs k₀.rounds M st₀ z k a.held.st) (he : lim.evict = false) {f : Src × Row} (hf : f ∈ st₀.facts) (hM : Below M f.2) {d : Nat}
    (h1 : 1 < d) (h2 : d ≤ largest f.2) : Stage n gs k₀.rounds M st₀ z (k + 1) (Kept.cut (secondHalf n gs lim early) n gs k₀ w a (M46Allow.cut f.1 f.2 d)).held.st ∧
      Over (seen a.held.st).facts (seen (Kept.cut (secondHalf n gs lim early) n gs k₀ w a (M46Allow.cut f.1 f.2 d)).held.st).facts := by
  unfold Kept.cut
  rw [kept_add]
  split
  · next he' =>
    have say_ : say n gs a.held.st.lines f.1 = .ok f.2 := S.longer.say (S.start.facts f hf)
    have wide := S.start.even.facts f hf
    have need : M66Find.need n gs a.held.st.lines (M46Allow.cut f.1 f.2 d).1 ≤ k₀.rounds := by
      refine Nat.le_trans need_le ?_
      obtain ⟨l, h3, h4⟩ := M83Sums.cut_loads (gs := gs) (lines := a.held.st.lines) say_ wide (by omega) h2
      have e : M83Sums.estimate n gs a.held.st.lines (.cut d) (M46Allow.cut f.1 f.2 d).1 = M83Sums.cutBits f.2 := by
        show (match M23Round.find n gs a.held.st.lines a.held.st.lines.length f.1 with | .ok r => M83Sums.cutBits r | .error _ => 0) = _
        rw [show M23Round.find n gs a.held.st.lines a.held.st.lines.length f.1 = .ok f.2 from say_]
      unfold M66Find.needSum
      rw [h3]
      exact Nat.le_trans h4 (e ▸ he')
    obtain ⟨xs, s', prop, -⟩ := cut_proposed h1 say_ wide
    exact ⟨S.add he prop need fun i => Nat.le_trans (divide_le ..) (hM i), M80Search.add_over he a.held.st _ _⟩
  · exact ⟨⟨S.start, S.told, S.longer, S.narrow, S.facts, S.covers, Nat.le_succ_of_le S.count, by have := S.lines; omega, S.added⟩, fun a ha => ⟨a, ha, implied_self _⟩⟩

/-- **The divisions at the end of a round**: they add no more facts than there are divisors, and lose no limit. -/
theorem cuts_go {stop : Kept M51Retire.State ν μ → Bool} {z k : Nat} (a : Kept M51Retire.State ν μ) (allow : Nat) (S : Stage n gs k₀.rounds M st₀ z k a.held.st) (he : lim.evict = false)
    (hM : ∀ f ∈ st₀.facts, Below M f.2) : let x := M63Joined.walk stop (Kept.cut (secondHalf n gs lim early) n gs k₀ w) st₀.facts allow a
    (∃ k', k' ≤ k + divisorsOf (st₀.facts.map (·.2)) ∧ Stage n gs k₀.rounds M st₀ z k' x.1.held.st) ∧ Over (seen a.held.st).facts (seen x.1.held.st).facts := by
  obtain ⟨k', ⟨h1, h2⟩, -, h5⟩ := walk_count (stop := stop) (f := Kept.cut (secondHalf n gs lim early) n gs k₀ w)
    (R := fun i x => Stage n gs k₀.rounds M st₀ z (k + i) x.held.st ∧ Over (seen a.held.st).facts (seen x.held.st).facts) st₀.facts allow 0 a
    (fun f hf i d x h1 h2 ⟨a1, a2⟩ => by
      obtain ⟨b1, b2⟩ := a1.cut (early := early) (w := w) he hf (hM f hf) h1 h2
      exact ⟨b1, M80Search.over_trans (n := n) S.told.even.facts a1.told.even.facts b1.told.even.facts a2 b2⟩)
    ⟨S, fun a ha => ⟨a, ha, implied_self _⟩⟩
  exact ⟨⟨k + k', by omega, h1⟩, h2⟩

/-! ## A round that ends -/

/-- **A round whose facts no fractions satisfy ends with evidence.** `M213Second.last_round` for the second half, with step M222's number of steps. -/
theorem last_round {caps : Caps} {a : Kept M51Retire.State ν μ} (told : Told n gs (seen a.held.st)) (narrow : Narrow caps.rounds n gs a.held.st.lines)
    (hs : small b n (seen a.held.st).facts = true) (hT : 2 * (b * (n + 1)) + 1 ≤ caps.table) (hF : 2 * (b * (n + 1)) + 1 ≤ caps.final) {fuel : Nat}
    (steps : choose (n + a.held.st.facts.length) n ≤ fuel + 1) (against : Against ((seen a.held.st).facts.map (·.2))) (k allow : Nat) (left : Option M63Joined.Left) :
    ∃ D h, (M92Joint.rounds (secondHalf n gs lim early) n gs caps.inner w (k + 1) fuel allow left a).told (secondHalf n gs lim early) caps =
      .closed (.said (.replied (.excluded (n := n) (gs := gs) D h))) := by
  obtain ⟨s', e⟩ := M196Round.solve_free (g := w.meter caps.inner) hs hT fuel a.tables
  have len : (seen a.held.st).facts.length = a.held.st.facts.length := List.length_map _
  rcases M222Steps.settle_decides told (fuel := fuel) (by rw [len]; exact steps) with ⟨u, r, j, h, -⟩ | ⟨u, j, h, no⟩
  · obtain ⟨row, sum, never⟩ := M187Enough.clash_sum told h
    obtain ⟨⟨r', hr, wide⟩, f⟩ : (InRound n (seen a.held.st).facts u ∧ r ∈ u.eqns ∧ u.columns.length = n) ∧ M187Enough.Fine (M187Enough.all n (seen a.held.st)) u := by
      obtain ⟨⟨h1, h2, h3⟩, hr, -, -⟩ := M162Clash.settle_clash (P := fun t => InRound n (seen a.held.st).facts t ∧ M187Enough.Fine (M187Enough.all n (seen a.held.st)) t ∧ t.columns.length = n)
        (fun t p q ⟨⟨k, h1⟩, h2, h3⟩ hp nz => ⟨⟨k + 1, h1.pivot hp nz⟩, fine_pivot h2 hp nz, List.length_set.trans h3⟩) fuel
        ⟨⟨0, .refl⟩, M187Enough.start_fine told, by show ((List.range n).map Src.unknown).length = n; rw [List.length_map, List.length_range]⟩ h
      exact ⟨⟨h1, hr, h3⟩, h2⟩
    have need := (M213Second.need_parts told hs (.refl _) f wide r' hr).2
    obtain ⟨D, h', done⟩ := closes_lines (c := caps.rounds) (f := caps.final) narrow sum never (Nat.le_trans need hF)
    refine ⟨D, h', ?_⟩
    unfold M92Joint.rounds
    rw [show (w.meter caps.inner).solve fuel (start n ((secondHalf n gs lim early).facts a.held.st)) a.tables = _ from e, h]
    exact congrArg M92Joint.Told.closed done
  · exact absurd against no

end Loop

/-! ## The sums and what is asked of them -/

/-- The sums whose largest values the second half looks for in a round: the unknowns, and then the finder's sums. -/
def sumsOf (n : Nat) : List Direction := (List.range n).map (fun j => [(1, j)]) ++ directions {} n

theorem directions_fit : ∀ d ∈ directions {} n, Fits n d := fun d hd => by
  have thin := M97Rounds.directions_thin {} n d hd
  have weight : M95Reach.weight d ≤ 2 := (M113Look.direction_ok (.inr rfl) d hd).1
  have within : ∀ cj ∈ d, cj.2 < n := fun cj h => (thin.small cj h).1
  -- A sum of different unknowns has, at each of them, its own coefficient.
  have at_ : ∀ {ds : Direction}, (ds.map (·.2)).Nodup → (∀ c j, (c, j) ∈ ds → coef ds j = c) ∧ ∀ i, i ∉ ds.map (·.2) → coef ds i = 0 := by
    intro ds
    induction ds with
    | nil => exact fun _ => ⟨nofun, fun _ _ => rfl⟩
    | cons cj ds ih =>
      obtain ⟨c, j⟩ := cj
      intro hn
      obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
      obtain ⟨h1, h2⟩ := ih n2
      have step : ∀ i, coef ((c, j) :: ds) i = c * (if j = i then 1 else 0) + coef ds i := fun _ => rfl
      refine ⟨fun c' j' hm => ?_, fun i hi => ?_⟩
      · cases hm with
        | head => rw [step, ite_eq_left rfl, h2 j n1]; omega
        | tail _ hm => rw [step, ite_eq_right fun e => n1 (List.mem_map.mpr ⟨_, hm, e.symm⟩), h1 c' j' hm]; omega
      · rw [step, ite_eq_right fun e => hi (by rw [← show j = i from e]; exact .head _), h2 i fun h => hi (.tail _ h), Int.mul_zero]; rfl
  obtain ⟨own, off⟩ := at_ thin.apart
  refine ⟨fun i => ?_, ?_, within, weight⟩
  · by_cases h : i ∈ d.map (·.2)
    · obtain ⟨⟨c, j⟩, hm, rfl⟩ := List.mem_map.mp h
      rw [own c j hm]; exact (thin.small _ hm).2
    · rw [off i h]; exact Nat.zero_le _
  · have first : ∃ c j, (c, j) ∈ d ∧ c ≠ 0 := by
      unfold directions at hd
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hd
        exact ⟨-1, j, .head _, by decide⟩
      · obtain ⟨i, -, hd⟩ := List.mem_flatMap.mp hd
        obtain ⟨j, -, hd⟩ := List.mem_flatMap.mp hd
        unfold M41Pair.signs at hd
        cases hd with
        | head => exact ⟨1, j, .head _, by decide⟩
        | tail _ hd => cases hd with
          | head => exact ⟨1, j, .head _, by decide⟩
          | tail _ hd => cases hd with
            | head => exact ⟨-1, j, .head _, by decide⟩
            | tail _ hd => cases hd with
              | head => exact ⟨-1, j, .head _, by decide⟩
              | tail _ hd => cases hd
    obtain ⟨c, j, hm, ne⟩ := first
    exact ⟨j, within _ hm, by rw [own c j hm]; exact ne⟩

theorem sumsOf_fit : ∀ d ∈ sumsOf n, Fits n d := fun d hd => by
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd; exact unit_fits (List.mem_range.mp hj)
  · exact directions_fit d hd

theorem cost_append (spared xs ys : List Direction) : cost spared (xs ++ ys) = cost spared xs + cost spared ys := by
  unfold cost; rw [List.filter_append, List.length_append]

/-- **The left side of the row `sum ≤ B`.** -/
theorem side_capRow {Y : Nat → Int} {h : Int} (B : Int) : ∀ {d : Direction}, (∀ cj ∈ d, cj.2 < n) → side Y h (capRow n d B) = amount d Y - B * h := by
  have units : ∀ j, j < n → (List.range n).map (fun i => if j = i then (1 : Int) else 0) = AbsCases.unit n j 1 := fun j hj => by
    have len : (AbsCases.unit n j 1).length = n := M213Fact.cap_length n j 0
    refine List.ext_getElem ((List.length_map _).trans (List.length_range.trans len.symm)) fun i h1 h2 => ?_
    have e := M95Reach.unit_getD n j 1 i hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at e
    rw [List.getElem_map, List.getElem_range]
    have e : (AbsCases.unit n j 1)[i] = if i = j then 1 else 0 := e
    rw [e]
    by_cases c : j = i
    · rw [ite_eq_left c, ite_eq_left c.symm]
    · rw [ite_eq_right c, ite_eq_right fun h => c h.symm]
  have key : ∀ {d : Direction}, (∀ cj ∈ d, cj.2 < n) → M87Exact.view (fun i => place Y h (i + 1)) ((List.range n).map (coef d)) 0 = amount d Y := by
    intro d
    induction d with
    | nil => exact fun _ => M87Exact.view_zeros 0 _ _ fun x hx => by obtain ⟨_, _, e⟩ := List.mem_map.mp hx; exact e.symm
    | cons cj d ih =>
      obtain ⟨c, j⟩ := cj
      intro hd
      have hj : j < n := hd _ (.head _)
      have h8 := M87Exact.view_zip 1 c 1 (fun x y => c * x + y) 0 (fun i => place Y h (i + 1)) ((List.range n).map fun i => if j = i then (1 : Int) else 0) ((List.range n).map (coef d))
        (by rw [List.length_map, List.length_map]) fun xy _ => by rw [Int.one_mul, Int.one_mul]
      have e : ((List.range n).map fun i => if j = i then (1 : Int) else 0).zipWith (fun x y => c * x + y) ((List.range n).map (coef d)) = (List.range n).map (coef ((c, j) :: d)) := by
        rw [List.zipWith_map, List.zipWith_self]; rfl
      have one : M87Exact.view (fun i => place Y h (i + 1)) (AbsCases.unit n j 1) 0 = Y j := by
        have := M213Second.side_cap (Y := Y) (h := h) (B := 0) hj
        have this : -((0 : Nat) : Int) * h + M87Exact.view (fun i => place Y h (i + 1)) (AbsCases.unit n j 1) 0 = Y j - ((0 : Nat) : Int) * h := this
        rw [show ((0 : Nat) : Int) = 0 from rfl, Int.neg_zero, Int.zero_mul] at this; omega
      rw [e, units j hj, one, ih fun cj h => hd cj (.tail _ h)] at h8
      rw [amount_cons]; omega
  intro d hd
  show -B * h + M87Exact.view (fun i => place Y h (i + 1)) ((List.range n).map (coef d)) 0 = _
  rw [key hd, Int.neg_mul]; omega

/-- The sum with the other signs. -/
def opposite (d : Direction) : Direction := d.map fun cj => (-cj.1, cj.2)

theorem amount_opposite (Y : Nat → Int) : ∀ d : Direction, amount (opposite d) Y = -amount d Y
  | [] => rfl
  | (c, j) :: d => by
    show -c * Y j + amount (opposite d) Y = -(c * Y j + amount d Y)
    rw [amount_opposite Y d, Int.neg_mul]; omega

/-- **A limit of a sum is itself a contradiction in fractions**, that of the rows with `B + 1 ≤ sum`. So it can be decided before the search. -/
theorem underSum_iff {rows : List Row} {d : Direction} {B : Int} (hd : ∀ cj ∈ d, cj.2 < n) : UnderSum rows d B ↔ Against (rows ++ [capRow n (opposite d) (-(B + 1))]) := by
  have hd' : ∀ cj ∈ opposite d, cj.2 < n := fun cj h => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact hd x hx
  have e : ∀ (Y : Nat → Int) (h : Int), side Y h (capRow n (opposite d) (-(B + 1))) = (B + 1) * h - amount d Y := fun Y h => by
    rw [side_capRow _ hd', amount_opposite, Int.neg_mul]; omega
  constructor
  · intro H Y h hh hY hold
    have h1 := H Y h hh hY fun r hr => hold r (List.mem_append_left _ hr)
    have h2 := hold _ (List.mem_append_right _ (.head _))
    rw [e] at h2; omega
  · intro a Y h hh hY hold
    refine Int.not_le.mp fun c => a Y h hh hY fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · exact hold r hr
    · rw [List.mem_singleton.mp hr, e]; omega

/-- **A point that shows that a sum is spared**: the numbers of the unknowns, all with the denominator `h`, or a direction where that is 0. -/
def sparedBy (n : Nat) (rows : List Row) (d : Direction) (y : List Nat) (h : Nat) : Bool :=
  let Y : Nat → Int := fun j => (y.getD j 0 : Nat)
  rows.all (fun r => decide (side Y h r ≤ 0)) && (if h = 0 then decide (0 < amount d Y) else
    rows.any fun r => (List.range n).all (fun i => decide (coef d i ≤ r.1.getD i 0)) && decide (-r.2 * h ≤ amount d Y))

theorem sparedBy_ok {rows : List Row} {d : Direction} {y : List Nat} {h : Nat} (e : sparedBy n rows d y h = true) : Spared n rows d := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp e
  refine ⟨fun j => (y.getD j 0 : Nat), h, fun j => Int.natCast_nonneg _, fun r hr => of_decide_eq_true (List.all_eq_true.mp h1 r hr), ?_⟩
  split at h2
  · next z => exact .inl ⟨congrArg Int.ofNat z, of_decide_eq_true h2⟩
  · next z =>
    obtain ⟨r, hr, h3⟩ := List.any_eq_true.mp h2
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h3
    exact .inr ⟨Int.ofNat_lt.mpr (Nat.pos_of_ne_zero z), r, hr, fun i hi => of_decide_eq_true (List.all_eq_true.mp h3 i (List.mem_range.mpr hi)), of_decide_eq_true h4⟩

/-- **A contradiction of the guards with the limits of some sums, each rounded down.** `spared` are the sums that give nothing new. No part of it speaks of the search. -/
structure Limited (n : Nat) (rows : List Row) (caps : List (Direction × Int)) (spared : List Direction) : Prop where
  bound : ∀ p ∈ caps, p.1 ∈ sumsOf n ∧ UnderSum rows p.1 p.2
  spares : ∀ d ∈ spared, Spared n rows d
  against : Against (rows ++ caps.map fun p => capRow n p.1 p.2)

/-- **No whole numbers satisfy the rows**, so that no point is ever found. -/
theorem Limited.none {caps : List (Direction × Int)} {spared : List Direction} (L : Limited n (rowsOf gs) caps spared) (wide : ∀ g ∈ gs, g.cs.length = n) (y : List Nat) : tryPoint n gs y = none := by
  unfold tryPoint
  refine dite_eq_right fun ⟨hy, all⟩ => ?_
  let Y : Nat → Int := fun j => (y.getD j 0 : Nat)
  have rows : ∀ r ∈ rowsOf gs, side Y 1 r ≤ 0 := fun r hr => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    have e := side_dot 1 y Y c.cs 0 ((wide c hc).trans hy.symm) fun j _ => Int.one_mul _
    have h := of_decide_eq_true (List.all_eq_true.mp all c hc)
    show c.k * 1 + M87Exact.view (fun i _ => Y (i + 0)) c.cs 0 ≤ 0
    rw [e, List.drop_zero]; omega
  refine L.against Y 1 (by decide) (fun j => Int.natCast_nonneg _) fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact rows r hr
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := L.bound p hp
    have := h2 Y 1 (by decide) (fun j => Int.natCast_nonneg _) rows
    rw [side_capRow _ (sumsOf_fit p.1 h1).within]; omega

/-- What the search has of this round's facts after its divisions entails all of it. -/
theorem Limited.over {caps : List (Direction × Int)} {spared : List Direction} (L : Limited n (st₀.facts.map (·.2)) caps spared) (start : Told n gs st₀) (told : Told n gs (seen st)) (o : Over st₀.facts (seen st).facts)
    (capped : ∀ p ∈ caps, HasCap n p.1 p.2 st) : Against ((seen st).facts.map (·.2)) := fun Y h hh hY hold => by
  refine L.against Y h hh hY fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    obtain ⟨f', hf', i⟩ := o f hf
    exact Int.le_trans (M162Clash.side_mono hh hY ((start.even.facts f hf).trans (told.even.facts f' hf').symm) i) (hold _ (List.mem_map_of_mem hf'))
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨f, hf, i⟩ := capped p hp
    exact Int.le_trans (M162Clash.side_mono hh hY ((capRow_length ..).trans (told.even.facts f hf).symm) i) (hold _ (List.mem_map_of_mem hf))

/-! ## The second half -/

/-- **The steps that the second half needs** for `m` guards and `k` new facts: to the first corner, for the bound of each unknown and of each sum, and in the round after the facts and the divisions. -/
def stepsFor (n : Nat) (rows : List Row) (k : Nat) : Nat :=
  (choose (n + rows.length) n - 1) + n * (choose (n + rows.length) n - 1) + (directions {} n).length * (choose (n + rows.length + 1) n - 1) +
    (choose (n + (rows.length + k + divisorsOf rows)) n - 1)

/-- **What the second half asks of a request and the limits**, one field for each limit, all but the steps. `b` is chosen freely: the numbers of each guard have a sum below `2 ^ b`. -/
structure Pairs (n : Nat) (gs : List Con) (lim : Limits) (b : Nat) (spared : List Direction) : Prop where
  two : 2 ≤ b
  /-- Each row has a coefficient for each unknown, and small numbers. -/
  rows : ∀ g ∈ gs, g.cs.length = n ∧ M95Reach.total (g.cs, g.k) < 2 ^ b
  /-- **Size, the sums of the rounds.** -/
  sums : 2 * (b * (n + 1)) + 1 ≤ lim.caps.rounds
  /-- **Size, the tables** of the second round. -/
  tables : 2 * ((b * (n + 1) + n) * (n + 1)) + 1 ≤ lim.caps.table
  /-- **Size, the last sum.** -/
  last : 2 * ((b * (n + 1) + n) * (n + 1)) + 1 ≤ lim.caps.final
  /-- **Facts**: the guards, and one for each sum that isn't spared. -/
  facts : gs.length + cost spared (sumsOf n) ≤ lim.facts
  /-- **Lines**: two for each of these facts. -/
  archive : 2 * cost spared (sumsOf n) ≤ lim.archive
  /-- **No fact is pushed out** to make room. One that a new fact implies may go. -/
  stays : lim.evict = false
  rounds : 2 ≤ lim.rounds

def Pairs.check (n : Nat) (gs : List Con) (lim : Limits) (b : Nat) (spared : List Direction) : Bool :=
  decide (2 ≤ b) && gs.all (fun g => g.cs.length == n && decide (M95Reach.total (g.cs, g.k) < 2 ^ b)) && decide (2 * (b * (n + 1)) + 1 ≤ lim.caps.rounds) &&
    decide (2 * ((b * (n + 1) + n) * (n + 1)) + 1 ≤ lim.caps.table) && decide (2 * ((b * (n + 1) + n) * (n + 1)) + 1 ≤ lim.caps.final) && decide (gs.length + cost spared (sumsOf n) ≤ lim.facts) &&
    decide (2 * cost spared (sumsOf n) ≤ lim.archive) && !lim.evict && decide (2 ≤ lim.rounds)

theorem Pairs.check_iff {lim : Limits} {spared : List Direction} : Pairs.check n gs lim b spared = true ↔ Pairs n gs lim b spared := by
  unfold Pairs.check
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, List.all_eq_true]
  constructor
  · intro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    exact ⟨h1, fun g hg => let ⟨x, y⟩ := Bool.and_eq_true_iff.mp (h2 g hg); ⟨eq_of_beq x, of_decide_eq_true y⟩, h3, h4, h5, h6, h7, (by decide : ∀ x : Bool, (!x) = true → x = false) _ h8, h9⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, fun g hg => Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (h2 g hg).1, decide_eq_true (h2 g hg).2⟩⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, by rw [h8]; rfl⟩, h9⟩

instance {lim : Limits} {spared : List Direction} : Decidable (Pairs n gs lim b spared) := decidable_of_iff _ Pairs.check_iff

theorem seen_initial (gs : List Con) : seen (M51Retire.initial gs) = M46Allow.initial gs := by
  unfold seen M51Retire.initial M46Allow.initial; dsimp only; rw [List.map_map]; rfl

/-- **The second half says no**, if it gets the steps. This is for any start of its rounds: the steps are a number here, and nothing is said of the first half. -/
theorem Pairs.later {lim : Limits} {caps : List (Direction × Int)} {spared : List Direction} (P : Pairs n gs lim b spared) (L : Limited n (rowsOf gs) caps spared) {w : Notes ν μ}
    (fuel allow : Nat) (steps : stepsFor n (rowsOf gs) (cost spared (sumsOf n)) ≤ fuel) (s : ν) (e : μ) :
    ∃ D h, (M92Joint.rounds (secondHalf n gs lim.toLimits lim.early) n gs lim.caps.inner w lim.rounds fuel allow none ⟨{ st := M51Retire.initial gs }, s, e⟩).told
      (secondHalf n gs lim.toLimits lim.early) lim.caps = .closed (.said (.replied (.excluded (n := n) (gs := gs) D h))) := by
  let st₀ : State := M46Allow.initial gs
  let E := secondHalf n gs lim.toLimits lim.early
  let a : Kept M51Retire.State ν μ := ⟨{ st := M51Retire.initial gs }, s, e⟩
  have init : seen a.held.st = st₀ := seen_initial gs
  have wide : ∀ g ∈ gs, g.cs.length = n := fun g hg => (P.rows g hg).1
  have told : Told n gs st₀ := M97Rounds.initial_told wide
  have hs : small b n st₀.facts = true := M196Round.small_rows.mpr ⟨P.two, P.rows⟩
  have rows : st₀.facts.map (·.2) = rowsOf gs := M196Round.initial_rows gs
  have len₀ : st₀.facts.length = gs.length := M196Round.initial_length gs
  have lenR : (rowsOf gs).length = gs.length := by rw [← rows, List.length_map, len₀]
  have more : b * (n + 1) ≤ (b * (n + 1) + n) * (n + 1) := Nat.le_trans (Nat.le_add_right ..) (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
  have hT : 2 * (b * (n + 1)) + 1 ≤ lim.caps.table := by have := P.tables; omega
  have hF : 2 * (b * (n + 1)) + 1 ≤ lim.caps.final := by have := P.last; omega
  have G : Ground n b gs lim.toLimits lim.caps.inner spared st₀ := ⟨told, hs, hT, P.sums, P.stays, L.none wide, rows ▸ L.spares⟩
  unfold stepsFor at steps
  rw [lenR] at steps
  have S₀ : Stage n gs lim.caps.rounds (2 ^ (b * (n + 1)) - 1) st₀ 0 0 a.held.st := by
    refine ⟨told, init ▸ told, init ▸ .refl _, Narrow.nil, fun f hf => .inl (init ▸ hf), fun f hf => ⟨f, init ▸ hf, implied_self _⟩, ?_, Nat.zero_le _, Nat.le_refl _, fun _ => by rw [init]⟩
    rw [← init]; exact Nat.le_of_eq (List.length_map _).symm
  obtain ⟨k, hk⟩ : ∃ k, lim.rounds = k + 1 + 1 := ⟨lim.rounds - 2, by have := P.rounds; omega⟩
  rw [hk]
  have len : a.held.st.facts.length = gs.length := by rw [← len₀, ← init]; exact (List.length_map _).symm
  -- How the first round ends, with the steps that it needs and with those that it has.
  rcases M222Steps.settle_decides told (fuel := choose (n + gs.length) n - 1) (by rw [len₀]; omega) with ⟨_, _, _, -, against⟩ | ⟨u, j₀, h₀, free⟩
  · exact last_round (a := a) (init ▸ told) Narrow.nil (init ▸ hs) hT hF (by rw [len]; omega) (init ▸ against) _ _ _
  obtain ⟨extra, hx⟩ : ∃ extra, fuel = (choose (n + gs.length) n - 1) + extra := ⟨fuel - (choose (n + gs.length) n - 1), by omega⟩
  have h₁ := M70Probe.settle_more extra h₀ nofun
  rw [← hx] at h₁
  have T : Seat n gs st₀ u := .settle told h₁
  obtain ⟨s', e₁⟩ := M196Round.solve_free (g := w.meter lim.caps.inner) hs hT fuel s
  obtain ⟨a₁, e₂, e₂'⟩ := visit_none (w := w) G.point u { a with tables := s' }
  have e₂' : a₁.held = a.held := e₂'
  have costs : cost spared (sumsOf n) = cost spared ((List.range n).map fun j => [(1, j)]) + cost spared (directions {} n) := cost_append ..
  have hfacts := P.facts
  have harch := P.archive
  have lines₀ : st₀.lines.length = 0 := rfl
  obtain ⟨fuel₂, a₂, e₃, f₃, ⟨k₂, le₂, S₂⟩, o₂, c₂⟩ := bounds_go (early := lim.early) (w := w) G (List.range n) (j₀ + extra) 0 a₁ (fun _ h => List.mem_range.mp h) T (e₂' ▸ S₀)
    (by rw [len₀]; show _ ≤ lim.toLimits.facts; omega) (by rw [lines₀]; omega) (by rw [List.length_range, len₀]; omega)
  rw [List.length_range, len₀] at f₃
  obtain ⟨fuel₃, a₃, e₄, f₄, ⟨k₃, le₃, S₃⟩, o₃, c₃⟩ := sums_go (early := lim.early) (w := w) G (directions {} n) fuel₂ k₂ a₂ directions_fit T S₂
    (by rw [len₀]; show _ ≤ lim.toLimits.facts; omega) (by rw [lines₀]; omega) (by rw [len₀]; omega)
  rw [len₀] at f₄
  obtain ⟨⟨k₄, le₄, S₄⟩, o₄⟩ := cuts_go (early := lim.early) (w := w) (stop := fun a => E.idle a.held.st) a₃ allow S₃ P.stays G.below
  unfold M92Joint.rounds
  have facts₀ : E.facts a.held.st = st₀.facts := congrArg State.facts init
  rw [h₁, ← facts₀] at e₁
  rw [show (w.meter lim.caps.inner).solve fuel (start n ((secondHalf n gs lim.toLimits lim.early).facts a.held.st)) a.tables = _ from e₁]
  dsimp only
  rw [show M92Joint.visit n gs w u { held := a.held, tables := s', events := a.events } = _ from e₂]
  dsimp only
  rw [e₃]
  dsimp only
  rw [show M92Joint.sums (secondHalf n gs lim.toLimits lim.early) n gs lim.caps.inner w (secondHalf n gs lim.toLimits lim.early).dirs fuel₂ u a₂ = _ from e₄]
  dsimp only
  rw [show (secondHalf n gs lim.toLimits lim.early).facts a.held.st = st₀.facts from facts₀]
  generalize M63Joined.walk _ (Kept.cut (secondHalf n gs lim.toLimits lim.early) n gs lim.caps.inner w) st₀.facts allow a₃ = x at S₄ o₄ ⊢
  rw [rows] at le₄
  have against : Against ((seen x.1.held.st).facts.map (·.2)) := by
    refine Limited.over (rows.symm ▸ L) told S₄.told S₄.covers fun p hp => ?_
    obtain ⟨h1, h2⟩ := L.bound p hp
    have h2 := rows.symm ▸ h2
    rcases List.mem_append.mp h1 with h1 | h1
    · exact ((c₂ p.1 h1 p.2 h2).over S₂.told S₃.told o₃).over S₃.told S₄.told o₄
    · exact (c₃ p.1 h1 p.2 h2).over S₃.told S₄.told o₄
  -- Something is new, or the first round would have ended.
  have new : ¬ (secondHalf n gs lim.toLimits lim.early).same x.1.held.st a.held.st = true := fun same => by
    have same : x.1.held.st.added = 0 := of_decide_eq_true same
    rw [S₄.added.2 same] at against
    exact free against
  rw [ite_eq_right new]
  have count := S₄.count
  rw [len₀] at count
  refine last_round (b := b * (n + 1) + n) S₄.told S₄.narrow (M213Second.next_small P.two S₄.told fun f hf => (S₄.facts f hf).elim (G.below f) id) P.tables P.last ?_ against _ _ _
  have := choose_mono n (show n + x.1.held.st.facts.length ≤ n + (gs.length + cost spared (sumsOf n) + divisorsOf (rowsOf gs)) by omega)
  omega

/-! ## The command -/

/-- **The steps that the first half leaves to the second one.** This is a run of the first half alone. -/
def handed (n : Nat) (gs : List Con) (lim : Limits) : Nat := lim.pivots - (lim.pivots - (M92Joint.firstPart n gs lim Notes.none () ()).ending.pivots)

/-- **The finder says no**, if the first half leaves the steps. That one may have an answer itself, and then it is the same one. -/
theorem Pairs.run {lim : Limits} {caps : List (Direction × Int)} {spared : List Direction} (P : Pairs n gs lim b spared) (L : Limited n (rowsOf gs) caps spared)
    (steps : stepsFor n (rowsOf gs) (cost spared (sumsOf n)) ≤ handed n gs lim) : ∃ D, (M144Stops.look n gs lim ()).1 = .no D := by
  have point := L.none fun g hg => (P.rows g hg).1
  show ∃ D, M144Stops.foundOf (M113Look.run n gs lim) = _
  rw [M113Look.run_same]
  unfold M92Joint.run M92Joint.find handed at *
  dsimp only
  generalize M92Joint.firstPart n gs lim Notes.none () () = a at steps
  by_cases h : a.told.answers = true
  · rw [ite_eq_left h]
    unfold M144Stops.foundOf M92Joint.one
    obtain ⟨t, x⟩ := a
    dsimp only at h ⊢
    cases t with
    | table => cases h
    | closed c => cases c with
      | wide => cases h
      | said f => cases f with
        | archive => cases h
        | replied r => cases r with
          | stopped => cases h
          | excluded D => exact ⟨M108Support.trim D, rfl⟩
          | point y l s =>
            have := point y
            unfold tryPoint at this
            split at this
            · cases this
            · next no => exact absurd ⟨l, List.all_eq_true.mpr s⟩ no
  · rw [ite_eq_right h]
    obtain ⟨D, h', e⟩ := P.later (w := Notes.none) L _ (lim.second.getD a.ending.divisors) steps a.ending.last.tables a.ending.last.events
    refine ⟨M108Support.trim D, ?_⟩
    unfold M144Stops.foundOf M92Joint.two M92Joint.laterPart
    dsimp only
    rw [e]
    cases a.told.halt <;> rfl

/-- **`#logic_neg_find`'s search says no** wherever the divided guards and the limits that they give to the sums, rounded down, have no solution in fractions. The room is asked of the divided guards. -/
theorem Pairs.command {lim : Limits} {caps : List (Direction × Int)} {spared : List Direction} (P : Pairs n (gs.map M174Divide.tight) lim b spared) (L : Limited n (rowsOf (gs.map M174Divide.tight)) caps spared)
    (steps : stepsFor n (rowsOf (gs.map M174Divide.tight)) (cost spared (sumsOf n)) ≤ handed n (gs.map M174Divide.tight) lim) : ∃ D, (M182Retry.look n gs lim ()).1 = .no D := by
  obtain ⟨D, h⟩ := P.run L steps
  have e : ∃ D, (M174Divide.look n gs lim ()).1 = .no D := by
    unfold M174Divide.look
    generalize M144Stops.look n (gs.map M174Divide.tight) lim () = r at h ⊢
    obtain ⟨f, bs⟩ := r
    cases (h : f = .no D)
    exact ⟨_, rfl⟩
  obtain ⟨D, e⟩ := e
  exact ⟨D, by rw [M182Retry.look_keeps (fun why h => by rw [e] at h; cases h)]; exact e⟩

/-- **And its evidence is accepted for the guards as they were written** (step M205). -/
theorem Pairs.accepted {lim : Limits} {caps : List (Direction × Int)} {spared : List Direction} (P : Pairs n (gs.map M174Divide.tight) lim b spared) (L : Limited n (rowsOf (gs.map M174Divide.tight)) caps spared)
    (steps : stepsFor n (rowsOf (gs.map M174Divide.tight)) (cost spared (sumsOf n)) ≤ handed n (gs.map M174Divide.tight) lim) :
    ∃ D, (M182Retry.look n gs lim ()).1 = .no D ∧ M23Round.check n gs D = none := by
  obtain ⟨D, h⟩ := P.command L steps
  have := M205Lift.command_accepted n gs lim
  rw [h] at this
  exact ⟨D, h, this⟩

end Cleap.Bridge.M222Later
