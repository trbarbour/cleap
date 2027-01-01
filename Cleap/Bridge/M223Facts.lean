import Cleap.Bridge.M106Order
import Cleap.Bridge.M175Cut
import Cleap.Bridge.M213Second

/-!
# Cleap.Bridge.M223Facts: how many divisors the facts of the next round have (step M223, an experiment)

doc/TASK-LEAN-AFTER-1635.md M223; doc/reports/REPORT-M223.md. Each round tries every divisor of every fact, so the facts of a later round depend on the coefficients of those that came before. Step M213 needed the number of cuts for one round only. For any number of rounds these two facts are enough:

* `bound_light`, `bounds_light`: **the fact of a bound has the coefficient 1 and no other**, so that it has no divisor to try.
* `cut_light`: **a cut halves the coefficients**, rounded up. `cuts_go`: so the cuts of a round add at most `half H` divisors each, for facts whose coefficients are at most `H`.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M223Facts

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Tab Eqn State push lowest tryPoint)
open Cleap.Bridge.M46Allow (largest)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M204Bound
open Cleap.Bridge.AbsCases (unit)
open Cleap.Bridge.M213Replay (fact summed add_eq)
open Cleap.Bridge.M213Fact
open Cleap.Bridge.M213Second
open Cleap.Bridge.M83Sums (firstHalf)
open Cleap.Bridge.M92Joint (Inner Notes Kept)

variable {ν μ : Type} {n j : Nat} {gs : List Con} {st st₀ : State} {t u : Tab}

/-! ## The largest coefficient -/

theorem largest_le {r : Row} {m : Nat} (h : ∀ c ∈ r.1, c.natAbs ≤ m) : largest r ≤ m := by
  have : ∀ (cs : List Int) (k : Nat), k ≤ m → (∀ c ∈ cs, c.natAbs ≤ m) → cs.foldl (fun m c => max m c.natAbs) k ≤ m := by
    intro cs
    induction cs with
    | nil => exact fun _ h _ => h
    | cons c cs ih => exact fun k hk h => ih _ (Nat.max_le.mpr ⟨hk, h c (.head _)⟩) fun c hc => h c (.tail _ hc)
  exact this r.1 0 (Nat.zero_le _) h

/-- What is added to the divisors by one cut of a fact with coefficients up to `H`: the divisors of `H / 2`, rounded up. -/
def half (H : Nat) : Nat := (H + 1) / 2 - 1

/-- **A division halves the coefficients**, rounded up. -/
theorem cut_light {H d : Nat} (hd : 1 < d) {r : Row} (h : largest r ≤ H) : largest (divide d r) ≤ (H + 1) / 2 := by
  refine largest_le fun c hc => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  have ha := Nat.le_trans (M106Order.le_largest ha) h
  have hd : (2 : Int) ≤ d := by omega
  have pos : (0 : Int) < d := by omega
  have e := Int.mul_ediv_add_emod a d
  have l := Int.emod_lt_of_pos a pos
  have g := Int.emod_nonneg a (Int.ne_of_gt pos)
  generalize a / (d : Int) = q at e ⊢
  rcases Int.lt_or_le q 0 with c | c
  · -- `d · (-q - 1) < -a`
    have := Int.mul_le_mul_of_nonneg_right hd (show 0 ≤ -q - 1 by omega)
    rw [show (d : Int) * (-q - 1) = -(d * q) - d by rw [Int.mul_sub, Int.mul_neg, Int.mul_one]] at this
    omega
  · have := Int.mul_le_mul_of_nonneg_right hd c
    omega

/-- The divisors of the facts of a state. -/
def weight (st : State) : Nat := divisorsOf (st.facts.map (·.2))

theorem weight_add {st' : State} {xs : List (Src × Row)} {g : Nat} (e : st'.facts = st.facts ++ xs) (h : ∀ x ∈ xs, largest x.2 - 1 ≤ g) : weight st' ≤ weight st + xs.length * g := by
  unfold weight divisorsOf
  rw [e, List.map_append, List.map_append, List.sum_append]
  refine Nat.add_le_add_left ?_ _
  clear e
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h x (.head _); have := ih fun x hx => h x (.tail _ hx)
    omega

/-- **What `State.add` adds** is the fact of its parts, or nothing. -/
theorem add_new (limit : Nat) (st : State) (parts : List (Int × Src)) (d : Row → Nat) :
    ∃ xs, (st.add n gs limit parts d).facts = st.facts ++ xs ∧ xs.length ≤ 1 ∧ ∀ x ∈ xs, ∃ ls, fact n gs st.lines parts d = some (ls, x) := by
  rw [add_eq]
  split
  · exact ⟨[], (List.append_nil _).symm, Nat.zero_le _, nofun⟩
  · next ls s r e =>
    split
    · exact ⟨[], (List.append_nil _).symm, Nat.zero_le _, nofun⟩
    · split
      · exact ⟨[], (List.append_nil _).symm, Nat.zero_le _, nofun⟩
      · exact ⟨_, rfl, Nat.le_refl _, fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨ls, e⟩⟩

/-! ## A bound -/

/-- A row that says `den · j ≤ const`, divided by its own coefficient, has the coefficient 1. -/
theorem raw_light {den const : Int} {r : Row} (h : Raw n j den const r) (pos : 0 < den) : largest (if (r.1.getD j 0).toNat ≤ 1 then r else divide (r.1.getD j 0).toNat r) ≤ 1 := by
  have hd : 0 < r.1.getD j 0 := by
    obtain ⟨g, hg, hs⟩ := h.scale
    have h1 : (g : Int) * r.1.getD j 0 = den := by
      have := hs (j + 1)
      rwa [ite_eq_left rfl, show e0 (j + 1) = 0 from rfl, Int.mul_zero, Int.sub_zero] at this
    exact Int.not_le.mp fun c => by have := Int.mul_nonneg (Int.le_of_lt (Int.ofNat_lt.mpr hg)) (Int.neg_nonneg_of_nonpos c); rw [Int.mul_neg] at this; omega
  have entry : ∀ c ∈ r.1, c = 0 ∨ c = r.1.getD j 0 := fun c hc => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
    have e : r.1.getD i 0 = c := (List.getD_eq_getElem?_getD ..).trans (congrArg (Option.getD · 0) hi)
    by_cases hij : i = j
    · subst hij; exact .inr e.symm
    · exact .inl (e.symm.trans (h.zero hij))
  refine largest_le fun c hc => ?_
  split at hc
  · rcases entry c hc with rfl | rfl
    · exact Nat.zero_le _
    · omega
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    rcases entry a ha with rfl | rfl
    · rw [Int.zero_ediv]; exact Nat.zero_le _
    · rw [Int.toNat_of_nonneg (Int.le_of_lt hd), Int.ediv_self (Int.ne_of_gt hd)]; exact Nat.le_refl 1

/-- **The fact of a bound has no divisor to try.** `M213Fact.new_fact` says that it is strong enough, this that it is short. -/
theorem bound_light (told : Told n gs st) (long : Longer st₀ st) (S : Stand n gs st₀ u) (hj : j < n) {r : Eqn} (hr : r ∈ u.eqns) (ho : r.owner = .unknown j) (none_ : u.enters r (· < 0) = none)
    {ls : List Line} {x : Src × Row} (e : fact n gs st.lines (lowest (u.parts r)) (fun row => (row.1.getD j 0).toNat) = some (ls, x)) : largest x.2 ≤ 1 := by
  let ρ := meaning n gs st₀
  have real : Real n gs st ρ u := S.fit.real.longer long
  have low : ∀ p ∈ lowest (u.parts r), 0 ≤ p.1 ∧ Knows n gs st ρ p.2 := fun p hp => by
    have known : ∀ p ∈ u.parts r, 0 ≤ p.1 ∧ Knows n gs st ρ p.2 := fun p hp => by
      have hz := List.of_mem_zip (List.mem_filter.mp hp).1
      exact ⟨M162Clash.enters_none (real.good.wide r hr) none_ _ hz.1, real.columns _ hz.2⟩
    obtain ⟨q, hq, e⟩ := lowest_names _ p hp
    exact ⟨M187Enough.lowest_nonneg (fun p hp => (known p hp).1) p hp, e ▸ (known q hq).2⟩
  obtain ⟨row, h⟩ := M187Enough.total_ok (n := n) fun p hp => (⟨(low p hp).1, (low p hp).2.imp fun _ h => h.1⟩ : 0 ≤ p.1 ∧ ∃ r, say n gs st.lines p.2 = .ok r)
  obtain ⟨ls', s, sum, h1, -, h3⟩ := summed_some h fun p hp => (low p hp).2.imp fun _ h => h.1
  obtain ⟨g, hg, h4⟩ := lowest_combine (u.parts r)
  have raw : Raw n j u.den r.const sum := ⟨h3.elim (fun h => M80Support.total_wide (fun _ _ => say_even told.even) h) (fun ⟨s, _, h⟩ => say_even told.even h), g, hg, fun i => by
    rw [sum_vec told (ρ := ρ) (fun p hp r' e' => by obtain ⟨_, a, b⟩ := (low p hp).2; rw [a] at e'; cases e'; exact b) h3 i, h4, real.says.parts real.good.wide hr i, ho]
    have : ρ (.unknown j) = vec (unit n j (-1), 0) := by show meaning n gs st₀ _ = _; unfold meaning; rw [say_unknown hj]
    rw [this, unit_vec]
    by_cases e : i = j + 1
    · rw [ite_eq_left ⟨e, hj⟩, ite_eq_left e, Int.mul_neg, Int.mul_one, Int.neg_neg]
    · rw [ite_eq_right fun h => e h.1, ite_eq_right e, Int.mul_zero]; rfl⟩
  have light := raw_light raw real.good.pos
  unfold fact at e
  rw [h1] at e
  have e : (if (sum.1.getD j 0).toNat ≤ 1 then some (ls', s, sum) else push n gs ls' (.div (sum.1.getD j 0).toNat s)) = some (ls, x) := e
  split at e
  · next c => rw [ite_eq_left c] at light; cases e; exact light
  · next c =>
    rw [ite_eq_right c] at light
    -- The line of a division has the divided row.
    have := (push_say (s := x.1) (r := x.2) e).1
    have : x.2 = divide (sum.1.getD j 0).toNat sum := by
      unfold derive at this
      dsimp only at this
      rw [ite_eq_right (by omega)] at this
      have hs : say n gs ls' s = .ok sum := by
        obtain ⟨a, b, c, d1, d2, -⟩ := summed_some h fun p hp => (low p hp).2.imp fun _ h => h.1
        rw [h1] at d1; cases d1; exact d2
      rw [hs] at this
      dsimp only at this
      split at this
      · cases this
      · exact (Except.ok.inj this).symm
    rw [this]; exact light

section Loop

variable {limit : Nat} {early : M63Joined.Early} {c : Inner} {w : Notes ν μ} {M : Nat}

/-- **All bounds of a round**: what they add has no divisor to try. -/
theorem bounds_light (no : ∀ y, tryPoint n gs y = none) : ∀ (js : List Nat) {fuel fuel' : Nat} {t : Tab} {a a' : Kept State ν μ}, (∀ j ∈ js, j < n) → Stand n gs st₀ t → Told n gs a.held.st →
    Longer st₀ a.held.st → M92Joint.bounds (firstHalf n gs limit early) n gs c w js fuel t a = (none, fuel', a') → ∃ xs, a'.held.st.facts = a.held.st.facts ++ xs ∧ ∀ x ∈ xs, largest x.2 ≤ 1
  | [], _, _, _, a, a', _, _, _, _, e => by cases e; exact ⟨[], (List.append_nil _).symm, nofun⟩
  | j :: js, fuel, fuel', t, a, a', hj, S, told, long, e => by
    have jn := hj j (.head _)
    have S' := S.bound j fuel
    have shape := ends_shape j fuel (Prod.eta (t.bound j fuel)).symm
    unfold M92Joint.bounds at e
    dsimp only at e
    split at e
    · cases e
    · cases e
    · next u left s' h =>
      rw [M92Joint.bound_ok (g := (w.meter c).toGauge) h] at S'
      obtain ⟨b, e1, e2⟩ := visit_none (w := w) no u { a with tables := s' }
      rw [e1] at e
      have := bounds_light no js (fun j h => hj j (.tail _ h)) S' (e2 ▸ told) (e2 ▸ long) e
      rwa [e2] at this
    · next u q left s' h =>
      rw [M92Joint.bound_ok (g := (w.meter c).toGauge) h] at S' shape
      obtain ⟨S', hq, ho⟩ := S'
      have none_ : u.enters q (· < 0) = none := by
        have h := shape.1; unfold grows at h; rw [shape.2] at h; exact h
      generalize ea : Kept.add (firstHalf n gs limit early) n gs c w _ (.bound j) (lowest (u.parts q)) _ = a₁ at e
      have one : Told n gs a₁.held.st ∧ Longer st₀ a₁.held.st ∧ ∃ xs, a₁.held.st.facts = a.held.st.facts ++ xs ∧ ∀ x ∈ xs, largest x.2 ≤ 1 := by
        rw [← ea, kept_add]
        split
        · obtain ⟨t1, t2, -⟩ := add_facts told limit (lowest (u.parts q)) fun row => (row.1.getD j 0).toNat
          obtain ⟨xs, h1, -, h3⟩ := add_new (n := n) (gs := gs) limit a.held.st (lowest (u.parts q)) fun row => (row.1.getD j 0).toNat
          exact ⟨t1, long.trans t2, xs, h1, fun x hx => let ⟨_, h⟩ := h3 x hx; bound_light told long S' jn hq ho none_ h⟩
        · exact ⟨told, long, [], (List.append_nil _).symm, nofun⟩
      obtain ⟨told₁, long₁, xs, h1, h2⟩ := one
      obtain ⟨b, e1, e2⟩ := visit_none (w := w) no u a₁
      rw [e1] at e
      obtain ⟨ys, h3, h4⟩ := bounds_light no js (fun j h => hj j (.tail _ h)) S' (e2 ▸ told₁) (e2 ▸ long₁) e
      rw [e2, h1, List.append_assoc] at h3
      exact ⟨xs ++ ys, h3, fun x hx => (List.mem_append.mp hx).elim (h2 x) (h4 x)⟩

/-! ## The cuts -/

theorem fact_propose (n : Nat) (gs : List Con) (ls : List Line) (parts : List (Int × Src)) (d : Row → Nat) : fact n gs ls parts d = M51Retire.propose n gs ls parts d := rfl

/-- **The cuts of a round**, with their number `k`. `M213Second.cuts_go` with the allowance that is left and the divisors of the new facts. -/
theorem cuts_go {stop : Kept State ν μ → Bool} {H : Nat} (hH : 1 ≤ H) (a : Kept State ν μ) (allow : Nat) (g : Grew n gs c.rounds M st₀ a.held.st) (hM : ∀ f ∈ st₀.facts, M97Facts.Below M f.2)
    (high : ∀ f ∈ a.held.st.facts, largest f.2 ≤ H) :
    let x := M63Joined.walk stop (Kept.cut (firstHalf n gs limit early) n gs c w) st₀.facts allow a
    ∃ k, k + x.2.1 ≤ allow ∧ k ≤ weight st₀ ∧ Grew n gs c.rounds M st₀ x.1.held.st ∧ x.1.held.st.facts.length ≤ a.held.st.facts.length + k ∧ (∀ f ∈ a.held.st.facts, f ∈ x.1.held.st.facts) ∧
      weight x.1.held.st ≤ weight a.held.st + k * half H ∧ ∀ f ∈ x.1.held.st.facts, largest f.2 ≤ H := by
  obtain ⟨k, h, h4, h5⟩ := walk_count (stop := stop) (f := Kept.cut (firstHalf n gs limit early) n gs c w)
    (R := fun k x => Grew n gs c.rounds M st₀ x.held.st ∧ x.held.st.facts.length ≤ a.held.st.facts.length + k ∧ (∀ f ∈ a.held.st.facts, f ∈ x.held.st.facts) ∧
      weight x.held.st ≤ weight a.held.st + k * half H ∧ ∀ f ∈ x.held.st.facts, largest f.2 ≤ H) st₀.facts allow 0 a
    (fun f hf k d x h1 h2 ⟨a1, a2, a3, a4, a5⟩ => by
      refine ⟨(a1.cut (limit := limit) (early := early) (w := w) hM hf h1 h2).1, ?_⟩
      unfold Kept.cut
      rw [kept_add]
      split
      · have old := a1.grown.keeps f hf
        obtain ⟨xs, b1, b2, b3⟩ := add_new (n := n) (gs := gs) limit x.held.st (M46Allow.cut f.1 f.2 d).1 fun _ => (M46Allow.cut f.1 f.2 d).2
        have new : ∀ y ∈ xs, largest y.2 ≤ (H + 1) / 2 := fun y hy => by
          obtain ⟨ls, e⟩ := b3 y hy
          obtain ⟨_, _, e', -⟩ := M175Cut.cut_proposed (gs := gs) h1 (a1.grown.told.facts f old) (a1.grown.told.even.facts f old)
          rw [fact_propose] at e
          cases e.symm.trans e'
          exact cut_light h1 (a5 f old)
        have w := weight_add (g := half H) b1 fun y hy => Nat.sub_le_sub_right (new y hy) 1
        refine ⟨by rw [b1, List.length_append]; omega, fun f hf => by rw [b1]; exact List.mem_append_left _ (a3 f hf), ?_, fun f hf => ?_⟩
        · rw [Nat.succ_mul]; have := Nat.mul_le_mul_right (half H) b2; omega
        · rw [b1] at hf
          rcases List.mem_append.mp hf with hf | hf
          · exact a5 f hf
          · have := new f hf; omega
      · exact ⟨Nat.le_succ_of_le a2, a3, by rw [Nat.succ_mul]; omega, a5⟩)
    ⟨g, Nat.le_refl _, fun _ h => h, by rw [Nat.zero_mul]; exact Nat.le_refl _, high⟩
  exact ⟨k, by omega, by unfold weight; omega, h⟩

end Loop

end Cleap.Bridge.M223Facts
