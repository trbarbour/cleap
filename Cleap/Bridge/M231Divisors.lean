import Cleap.Bridge.M222Later
import Cleap.Bridge.M223Rounds

/-!
# Cleap.Bridge.M231Divisors: how many facts the divisions of a round add in the second half (step M231, an experiment)

doc/TASK-LEAN-AFTER-1702.md M231; doc/reports/REPORT-M231.md. Each round tries every divisor of every fact, so the steps of a later round depend on what the divisions of this one add. Step M222 counted one new fact for each divisor, and looked at no round after that.

* `news`: a sum over the divisors of some rows, without those whose division gives nothing new (`idle`).
* `walk_news`: the walk over the divisors adds no more than that, for two numbers at once: the new facts, and the divisors that these facts have themselves.
* `Light`: the divisors of a state's facts, and their largest coefficient. The fact of a sum has none to try (`exact_light`).
* `bounds_keep`, `sums_keep`: what each single bound keeps, all bounds of a round keep.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M231Divisors

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Tab Eqn State lowest implied tryPoint)
open Cleap.Bridge.M41Pair (Direction directions common objective)
open Cleap.Bridge.M46Allow (largest Cut)
open Cleap.Bridge.M63Joined (Left)
open Cleap.Bridge.M83Sums (secondHalf)
open Cleap.Bridge.M92Joint (Inner Notes Kept)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M162Found (seen)
open Cleap.Bridge.M222Later (kept_add visit_none ends_up)
open Cleap.Bridge.M222Sum
open Cleap.Bridge.M223Facts (weight largest_le)

variable {ν μ : Type} {n : Nat} {gs : List Con} {st₀ : State} {st : M51Retire.State} {t u : Tab} {lim : M51Retire.Limits}

/-! ## The walk over the divisors -/

/-- The value `v` of a row and a divisor, for `todo` divisors from `d` on, and 0 for the idle ones. -/
def news₁ (idle : Row → Nat → Bool) (v : Row → Nat → Nat) (r : Row) : (todo d : Nat) → Nat
  | 0, _ => 0
  | todo + 1, d => (if idle r d then 0 else v r d) + news₁ idle v r todo (d + 1)

/-- **The same for all divisors of all rows.** -/
def news (idle : Row → Nat → Bool) (v : Row → Nat → Nat) (rows : List Row) : Nat := (rows.map fun r => news₁ idle v r (largest r - 1) 2).sum

section Walk

variable {σ : Type} {stop : σ → Bool} {f : σ → Cut → σ} {R : Nat → Nat → σ → Prop} {idle : Row → Nat → Bool} {v w : Row → Nat → Nat}

theorem divisors_news {s : Src} {r : Row}
    (step : ∀ k g d x, 1 < d → d ≤ largest r → R k g x → R (k + if idle r d then 0 else v r d) (g + if idle r d then 0 else w r d) (f x (M46Allow.cut s r d))) :
    ∀ (allow todo d k g : Nat) (x : σ), 1 < d → (0 < todo → d + todo ≤ largest r + 1) → R k g x →
      ∃ k' g', R k' g' (M63Joined.divisors stop f s r allow todo d x).1 ∧ k' ≤ k + news₁ idle v r todo d ∧ g' ≤ g + news₁ idle w r todo d
  | allow, 0, _, k, g, x, _, _, h => by unfold M63Joined.divisors; exact ⟨k, g, h, Nat.le_refl _, Nat.le_refl _⟩
  | 0, todo + 1, _, k, g, x, _, _, h => by unfold M63Joined.divisors; exact ⟨k, g, h, Nat.le_add_right .., Nat.le_add_right ..⟩
  | allow + 1, todo + 1, d, k, g, x, h1, h2, h => by
    unfold M63Joined.divisors
    have h2 := h2 (Nat.succ_pos _)
    split
    · exact ⟨k, g, h, Nat.le_add_right .., Nat.le_add_right ..⟩
    · obtain ⟨k', g', a, b, c⟩ := divisors_news step allow todo (d + 1) _ _ _ (by omega) (by omega) (step k g d x h1 (by omega) h)
      exact ⟨k', g', a, by unfold news₁; rw [← Nat.add_assoc]; exact b, by unfold news₁; rw [← Nat.add_assoc]; exact c⟩

/-- **The walk adds no more than `news`**, for two numbers at once. It may stop early. -/
theorem walk_news : ∀ (facts : List (Src × Row)) (allow k g : Nat) (x : σ),
    (∀ a ∈ facts, ∀ k g d x, 1 < d → d ≤ largest a.2 → R k g x → R (k + if idle a.2 d then 0 else v a.2 d) (g + if idle a.2 d then 0 else w a.2 d) (f x (M46Allow.cut a.1 a.2 d))) → R k g x →
    ∃ k' g', R k' g' (M63Joined.walk stop f facts allow x).1 ∧ k' ≤ k + news idle v (facts.map (·.2)) ∧ g' ≤ g + news idle w (facts.map (·.2))
  | [], allow, k, g, x, _, h => ⟨k, g, h, Nat.le_refl _, Nat.le_refl _⟩
  | (s, r) :: facts, allow, k, g, x, step, h => by
    have sum : ∀ v, news idle v (((s, r) :: facts).map (·.2)) = news₁ idle v r (largest r - 1) 2 + news idle v (facts.map (·.2)) := fun v => by
      unfold news; rw [List.map_cons, List.map_cons, List.sum_cons]
    rw [sum, sum]
    unfold M63Joined.walk
    obtain ⟨k₁, g₁, a, b, c⟩ := divisors_news (stop := stop) (step _ (.head _)) allow (largest r - 1) 2 k g x (by decide) (by dsimp only; omega) h
    dsimp only at a b c ⊢
    generalize M63Joined.divisors stop f s r allow (largest r - 1) 2 x = y at a ⊢
    obtain ⟨x', left, m⟩ := y
    cases m with
    | some m => exact ⟨k₁, g₁, a, by omega, by omega⟩
    | none =>
      obtain ⟨k', g', a', b', c'⟩ := walk_news facts left k₁ g₁ x' (fun a ha => step a (.tail _ ha)) a
      exact ⟨k', g', a', by omega, by omega⟩

end Walk

/-- Where each divisor gives at most `c`, they all give at most `c` times their number. -/
theorem news_le {idle : Row → Nat → Bool} {v : Row → Nat → Nat} {c : Nat} {rows : List Row} (h : ∀ r ∈ rows, ∀ d, 1 < d → v r d ≤ c) : news idle v rows ≤ M213Second.divisorsOf rows * c := by
  have one : ∀ r ∈ rows, ∀ todo d, 1 < d → news₁ idle v r todo d ≤ todo * c := fun r hr todo => by
    induction todo with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ todo ih =>
      intro d hd
      have h1 := ih (d + 1) (Nat.lt_succ_of_lt hd)
      have h2 := h r hr d hd
      unfold news₁
      rw [Nat.succ_mul]
      split
      · exact Nat.le_trans (by omega) (Nat.le_add_right ..)
      · omega
  unfold news M213Second.divisorsOf
  clear h
  induction rows with
  | nil => exact Nat.zero_le _
  | cons r rows ih =>
    have h1 := one r (.head _) (largest r - 1) 2 (by decide)
    have h2 := ih fun r hr => one r (.tail _ hr)
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mul]; omega

/-! ## The divisors of a state -/

/-- **The facts have `g` divisors at most**, and no coefficient above `H`. -/
structure Light (H g : Nat) (st : M51Retire.State) : Prop where
  few : weight (seen st) ≤ g
  high : ∀ f ∈ (seen st).facts, largest f.2 ≤ H

theorem Light.touch {H g : Nat} (L : Light H g st) (ps : List (Int × Src)) : Light H g (st.touch ps) := by
  have e := M222Later.seen_touch st ps
  exact ⟨by rw [e]; exact L.few, by rw [e]; exact L.high⟩

/-- Fewer facts have no more divisors. -/
theorem sum_filter (p : M51Retire.Fact → Bool) (v : M51Retire.Fact → Nat) : ∀ l : List M51Retire.Fact, ((l.filter p).map v).sum ≤ (l.map v).sum
  | [] => Nat.le_refl _
  | x :: l => by
    have := sum_filter p v l
    rw [List.filter_cons]
    split
    · rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; exact Nat.add_le_add_left this _
    · rw [List.map_cons, List.sum_cons]; exact Nat.le_trans this (Nat.le_add_left ..)

/-- **One more fact adds its own divisors**, and facts that are dropped for it only take some away. -/
theorem Light.add {H g : Nat} (L : Light H g st) (he : lim.evict = false) {ps : List (Int × Src)} {d : Row → Nat} {ls : List Line} {s : Src} {r : Row}
    (e : M51Retire.propose n gs st.lines ps d = some (ls, s, r)) (hr : largest r ≤ H) : Light H (g + (largest r - 1)) (st.add lim n gs ps d) := by
  have same : Light H (g + (largest r - 1)) st := ⟨Nat.le_trans L.few (Nat.le_add_right ..), L.high⟩
  have w : ∀ st : M51Retire.State, weight (seen st) = (st.facts.map fun f => largest f.row - 1).sum := fun st => by
    unfold weight M213Second.divisorsOf seen; dsimp only; rw [List.map_map, List.map_map]; rfl
  unfold M51Retire.State.add
  rw [e]
  dsimp only
  split
  · exact same
  · split
    · exact ⟨same.few, same.high⟩
    · next left out hl =>
      split
      · exact ⟨same.few, same.high⟩
      · have hl := M80Search.room_off he hl
        obtain ⟨p, hp⟩ : ∃ p : M51Retire.Fact → Bool, left = st.facts.filter p := by
          rw [hl]; split
          · exact ⟨_, rfl⟩
          · exact ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm⟩
        refine ⟨?_, fun f hf => ?_⟩
        · rw [w]
          dsimp only
          rw [List.map_append, List.sum_append, hp]
          have h1 := sum_filter p (fun f => largest f.row - 1) st.facts
          have h2 := L.few
          rw [w] at h2
          show _ + (largest r - 1 + 0) ≤ _
          omega
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
          rcases List.mem_append.mp hx with hx | hx
          · exact L.high _ (List.mem_map_of_mem (List.mem_filter.mp (hp ▸ hx)).1)
          · rw [List.mem_singleton.mp hx]; exact hr

/-- **The fact of a sum has no divisor to try.** -/
theorem exact_light {dir : Direction} (F : Fits n dir) {top : Int} {row : Row} (E : Aimed.Exact n dir top row) : largest row ≤ 1 := largest_le fun c hc => by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
  have e : row.1.getD i 0 = c := (List.getD_eq_getElem?_getD ..).trans (congrArg (Option.getD · 0) hi)
  rw [← e, E.coefs i (E.wide ▸ (List.getElem?_eq_some_iff.mp hi).1)]; exact F.small i

/-! ## All bounds of a round -/

section Loop

variable {early : M63Joined.Early} {k₀ : Inner} {w : Notes ν μ} {P : M51Retire.State → Prop}

/-- **What a bound keeps, all bounds of the unknowns keep.** -/
theorem bounds_keep (no : ∀ y, tryPoint n gs y = none)
    (keep : ∀ j, j < n → ∀ (st : M51Retire.State) (u : Tab) (r : Eqn), Seat n gs st₀ u → r ∈ u.eqns → r.owner = .unknown j → (∀ x ∈ r.entries, 0 ≤ x) → M66Find.need n gs st.lines (lowest (u.parts r)) ≤ k₀.rounds →
      P st → P ((st.touch (lowest (u.parts r))).add lim n gs (lowest (u.parts r)) fun row => (row.1.getD j 0).toNat)) :
    ∀ (js : List Nat) {fuel fuel' : Nat} {t : Tab} {a a' : Kept M51Retire.State ν μ}, (∀ j ∈ js, j < n) → Seat n gs st₀ t → P a.held.st →
      M92Joint.bounds (secondHalf n gs lim early) n gs k₀ w js fuel t a = (none, fuel', a') → P a'.held.st
  | [], _, _, _, _, _, _, _, p, e => by cases e; exact p
  | j :: js, fuel, fuel', t, a, a', hj, S, p, e => by
    have S' := S.bound j fuel
    unfold M92Joint.bounds at e
    dsimp only at e
    split at e
    · cases e
    · cases e
    · next u left s h =>
      rw [M92Joint.bound_ok (g := (w.meter k₀).toGauge) h] at S'
      obtain ⟨b, e1, e2⟩ := visit_none (w := w) no u { a with tables := s }
      rw [e1] at e
      exact bounds_keep no keep js (fun j h => hj j (.tail _ h)) S' (e2 ▸ p) e
    · next u r left s h =>
      have h := M92Joint.bound_ok (g := (w.meter k₀).toGauge) h
      rw [h] at S'
      obtain ⟨S', hr, ho⟩ := S'
      generalize ea : Kept.add (secondHalf n gs lim early) n gs k₀ w _ (.bound j) (lowest (u.parts r)) _ = a₁ at e
      have p₁ : P a₁.held.st := by
        rw [← ea, kept_add]
        split
        · next need => exact keep j (hj j (.head _)) _ u r S' hr ho (ends_up S'.stand.fine.good hr h) need p
        · exact p
      obtain ⟨b, e1, e2⟩ := visit_none (w := w) no u a₁
      rw [e1] at e
      exact bounds_keep no keep js (fun j h => hj j (.tail _ h)) S' (e2 ▸ p₁) e

/-- **The same for the sums.** -/
theorem sums_keep (no : ∀ y, tryPoint n gs y = none)
    (keep : ∀ d, Fits n d → ∀ (st : M51Retire.State) (u : Tab) (r : Eqn), Summed n gs st₀ d u → r ∈ u.eqns → r.owner = .unknown n → (∀ x ∈ r.entries, 0 ≤ x) → M66Find.need n gs st.lines (lowest (u.parts r)) ≤ k₀.rounds →
      P st → P ((st.touch (lowest (u.parts r))).add lim n gs (lowest (u.parts r)) common)) :
    ∀ (ds : List Direction) {fuel fuel' : Nat} {t : Tab} {a a' : Kept M51Retire.State ν μ}, (∀ d ∈ ds, Fits n d) → Seat n gs st₀ t → P a.held.st →
      M92Joint.sums (secondHalf n gs lim early) n gs k₀ w ds fuel t a = (none, fuel', a') → P a'.held.st
  | [], _, _, _, _, _, _, _, p, e => by cases e; exact p
  | d :: ds, fuel, fuel', t, a, a', hd, S, p, e => by
    have F := hd d (.head _)
    have S' := (Summed.start S F).bound fuel
    unfold M92Joint.sums at e
    dsimp only at e
    split at e
    · split at e
      · cases e
      · cases e
      · next u left s h =>
        rw [show (M204Bound.withSum n t d).bound n fuel = _ from M92Joint.bound_ok (g := (w.meter k₀).toGauge) h] at S'
        obtain ⟨b, e1, e2⟩ := visit_none (w := w) no (M162Corner.Tab.known n u) { M92Joint.note w (.objective t d) a with tables := s }
        rw [show M92Joint.visit n gs w { u with eqns := u.eqns.filter (·.owner != .unknown n) } _ = _ from e1] at e
        exact sums_keep no keep ds (fun d h => hd d (.tail _ h)) S'.seat (e2 ▸ p) e
      · next u r left s h =>
        have h : (M204Bound.withSum n t d).bound n fuel = _ := M92Joint.bound_ok (g := (w.meter k₀).toGauge) h
        rw [h] at S'
        obtain ⟨S', hr, ho⟩ := S'
        generalize ea : Kept.add (secondHalf n gs lim early) n gs k₀ w _ (.sum d) (lowest (u.parts r)) _ = a₁ at e
        have p₁ : P a₁.held.st := by
          rw [← ea, kept_add]
          split
          · next need => exact keep d F _ u r S' hr ho (ends_up S'.fine.good hr h) need p
          · exact p
        obtain ⟨b, e1, e2⟩ := visit_none (w := w) no (M162Corner.Tab.known n u) a₁
        rw [show M92Joint.visit n gs w { u with eqns := u.eqns.filter (·.owner != .unknown n) } _ = _ from e1] at e
        exact sums_keep no keep ds (fun d h => hd d (.tail _ h)) S'.seat (e2 ▸ p₁) e
    · cases e

end Loop

end Cleap.Bridge.M231Divisors
