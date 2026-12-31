import Cleap.Bridge.M70Probe
import Cleap.Bridge.M213Fact

/-!
# Cleap.Bridge.M213Second: what the second round of the command's finder guarantees (step M213, an experiment)

doc/TASK-LEAN-AFTER-1570.md M213; doc/reports/REPORT-M213.md. Step M196 shows what the first round of `#logic_neg_find`'s search finds: every contradiction in fractions. Here the same is done for the second round, which has the bound of each unknown, rounded down.

* `Two`: what is asked of a request and the limits, one field for each. It can be checked before the search.
* `bounds_go`: the first round gives a fact for each unknown that has a bound, and none of its steps or sums is refused. `cuts_go`: the cuts after it do no harm.
* `last_round`: a round whose facts no fractions satisfy ends with evidence, whatever was derived before.
* `Rounded`: a contradiction of the second round. `under_iff`: its premises can be decided before the search as well.
* `Two.run`, `Two.command`: **if the guards and the bounds of the unknowns, rounded down, have no solution in fractions, then the command's search says no.** `Two.accepted`: and the check of step M205 on the guards as written accepts the evidence.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M213Second

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Tab Eqn State Corner Best start push lowest implied tryPoint)
open Cleap.Bridge.M57Bits (Gauge len len_le)
open Cleap.Bridge.M76Loop (Meter)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M97Rounds (Grown size_iff)
open Cleap.Bridge.M113Look (small small_size small_facts InRound)
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M204Bound
open Cleap.Bridge.M213Replay
open Cleap.Bridge.M213Fact
open Cleap.Bridge.M83Sums (firstHalf Place)
open Cleap.Bridge.M92Joint (Limits Caps Inner Notes Kept)
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M46Allow (largest)

variable {ν μ : Type} {n b : Nat} {gs : List Con} {st st₀ : State} {t u : Tab}

/-! ## No step is refused -/

/-- **After the look no step towards a bound is refused.** `M196Round.settle_free` for the other half of a round. -/
theorem bound_free {g : Gauge ν} {facts : List (Src × Row)} (h : small b n facts = true) (hd : 2 * (b * (n + 1)) + 1 ≤ g.digits) (j : Nat) :
    ∀ (fuel : Nat) {t : Tab} (s : ν), InRound n facts t → ∃ s', g.bound j fuel t s = .ok (t.bound j fuel, s') := by
  have allow : ∀ {t : Tab} {q : Nat} (s : ν), InRound n facts t → g.allow (.ratio t q) s = .ok (g.note (.ratio t q) s) := fun s r =>
    ite_eq_left (Nat.le_trans (M113Look.ratio_size ..) (by have := small_size h r; omega))
  intro fuel
  induction fuel with
  | zero =>
    intro t s r
    unfold Gauge.bound Tab.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨_, rfl⟩
      | some q =>
        dsimp only
        rw [allow s r]
        dsimp only
        generalize t.eqns.foldl _ _ = leaves
        cases leaves <;> exact ⟨_, rfl⟩
  | succ fuel ih =>
    intro t s r
    unfold Gauge.bound Tab.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨_, rfl⟩
      | some q =>
        dsimp only
        rw [allow s r]
        dsimp only
        generalize e1 : t.eqns.foldl _ _ = leaves
        cases leaves with
        | none => exact ⟨_, rfl⟩
        | some p =>
          obtain ⟨hp, pos, -⟩ := stops_first (t := t) (q := q) (p := p) e1
          have nz : p.entries.getD q 0 ≠ 0 := Int.ne_of_gt pos
          have need : (M57Bits.Op.pivot t p q).need ≤ g.digits := Nat.le_trans (M57Bits.need_size hp) (by have := small_size h r; omega)
          have e : g.pivot t p q (g.note (.ratio t q) s) = .ok (t.pivot p q, g.note (.pivot t p q) (g.note (.ratio t q) s)) := by
            unfold M57Bits.Gauge.pivot M57Bits.Gauge.allow
            rw [ite_eq_right nz, ite_eq_left need]
          dsimp only
          rw [e]
          exact ih _ (let ⟨k, r⟩ := r; ⟨k + 1, r.pivot hp nz⟩)

theorem inRound_bound {facts : List (Src × Row)} (r : InRound n facts t) (j fuel : Nat) : M97Rounds.Ends j (InRound n facts) (t.bound j fuel).1 :=
  bound_keeps (fun _ _ _ ⟨k, r⟩ hp pos _ _ => ⟨k + 1, r.pivot hp (Int.ne_of_gt pos)⟩) fuel r

theorem inRound_settle {facts : List (Src × Row)} {fuel k : Nat} (e : (start n facts).settle fuel = (.reached u, k)) : InRound n facts u :=
  M97Rounds.settle_keeps (P := InRound n facts) (fun _ _ _ ⟨k, r⟩ hp nz => ⟨k + 1, r.pivot hp nz⟩) fuel ⟨0, .refl⟩ e

/-! ## The width of the sums -/

/-- **A sum of a round needs no more bits than its tables**, for names of the facts that the round began with. `M196Round.need_last` beside lines. -/
theorem need_names {ls : List Line} {parts : List (Int × Src)} (hs : ∀ p ∈ parts, ∀ r, say n gs ls p.2 = .ok r → M196Round.Below b r) (hm : ∀ p ∈ parts, len p.1 ≤ b * (n + 1))
    (hl : parts.length ≤ n + 1) (hb : 1 ≤ b) : M66Find.needSum n gs ls parts ≤ 2 * (b * (n + 1)) + 1 := by
  unfold M66Find.needSum
  split
  · next l e =>
    have h1 := M66Width.width_le (w := b * (n + 1) + b) e fun m s r hp hr => by
      have h2 := hs _ hp r hr
      exact ⟨fun c hc => M196Round.lens_mul (hm _ hp) (h2.1 c hc), M196Round.lens_mul (hm _ hp) h2.2⟩
    have h2 := Nat.le_trans (M66Width.exponent_mono hl) (M196Round.exponent_le n)
    have h3 : n * 1 ≤ n * b := Nat.mul_le_mul_left n hb
    have h4 : b * (n + 1) = n * b + b := by rw [Nat.mul_succ, Nat.mul_comm]
    omega
  · exact Nat.zero_le _

/-- What a name of the round stands for has small numbers, also when lines have been added. -/
theorem name_below (told : Told n gs st₀) (h : small b n st₀.facts = true) (long : Longer st₀ st) {s : Src} (hs : s ∈ M187Enough.all n st₀) {r : Row} (e : say n gs st.lines s = .ok r) :
    M196Round.Below b r := by
  obtain ⟨h1, -, h3⟩ := small_facts h
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    rw [say_unknown (List.mem_range.mp hj)] at e; cases e
    exact M196Round.below_unit (by omega) n j
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    rw [long.say (told.facts f hf)] at e; cases e
    exact M196Round.below_total (h3 f hf)

/-- The parts of an equation, with its owner or without it. -/
theorem need_parts (told : Told n gs st₀) (h : small b n st₀.facts = true) (long : Longer st₀ st) (f : M187Enough.Fine (M187Enough.all n st₀) u) (wide : u.columns.length = n)
    (r' : InRound n st₀.facts u) {r : Eqn} (hr : r ∈ u.eqns) :
    M66Find.needSum n gs st.lines (lowest (u.parts r)) ≤ 2 * (b * (n + 1)) + 1 ∧ M66Find.needSum n gs st.lines (lowest ((u.den, r.owner) :: u.parts r)) ≤ 2 * (b * (n + 1)) + 1 := by
  have hb := (small_facts h).1
  have size := small_size h r'
  have hl := M196Round.parts_length u r
  have lens : ∀ p ∈ (u.den, r.owner) :: u.parts r, len p.1 ≤ b * (n + 1) ∧ p.2 ∈ M187Enough.all n st₀ := fun p hp => by
    cases hp with
    | head => exact ⟨Nat.le_trans (M57Bits.le_longest (.head _)) size, f.owners r hr⟩
    | tail _ hp => exact ⟨Nat.le_trans (M76Loop.parts_fits hr p hp) size, f.columns _ (List.of_mem_zip (List.mem_filter.mp hp).1).2⟩
  have go : ∀ ps : List (Int × Src), (∀ p ∈ ps, p ∈ (u.den, r.owner) :: u.parts r) → ps.length ≤ n + 1 → M66Find.needSum n gs st.lines (lowest ps) ≤ 2 * (b * (n + 1)) + 1 := fun ps hp hl =>
    need_names (fun p hp' r e => by
        obtain ⟨q, hq, e'⟩ := lowest_names _ p hp'
        exact name_below told h long (e' ▸ (lens q (hp q hq)).2) e)
      (M196Round.lowest_le fun p hp' => (lens p (hp p hp')).1) (by rw [M196Round.lowest_length]; exact hl) (by omega)
  exact ⟨go _ (fun _ h => .tail _ h) (by omega), go _ (fun _ h => h) (by rw [List.length_cons]; omega)⟩

theorem need_le {ls : List Line} {parts : List (Int × Src)} : M66Find.need n gs ls parts ≤ M66Find.needSum n gs ls parts := by
  unfold M66Find.need; split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

/-! ## What a round keeps -/

/-- **The state in a round**, which began with `st₀`: its names keep their rows, new facts have no number above `M`, each line is right and its sum is within `c` bits, and facts are only added. -/
structure Grew (n : Nat) (gs : List Con) (c M : Nat) (st₀ st : State) : Prop where
  grown : Grown n gs M st₀ st
  narrow : Narrow c n gs st.lines
  more : ∃ xs, st.facts = st₀.facts ++ xs

theorem add_more (limit : Nat) (st : State) (parts : List (Int × Src)) (d : Row → Nat) :
    ∃ xs, (st.add n gs limit parts d).facts = st.facts ++ xs ∧ xs.length ≤ 1 := by
  rw [add_eq]
  split
  · exact ⟨[], (List.append_nil _).symm, Nat.zero_le _⟩
  · split
    · exact ⟨[], (List.append_nil _).symm, Nat.zero_le _⟩
    · split
      · exact ⟨[], (List.append_nil _).symm, Nat.zero_le _⟩
      · exact ⟨_, rfl, Nat.le_refl _⟩

section Loop

variable {limit : Nat} {early : M63Joined.Early} {c : Inner} {w : Notes ν μ} {M : Nat}

/-- What the check before a sum makes of a state. -/
theorem kept_add (a : Kept State ν μ) (p : Place) (ps : List (Int × Src)) (d : Row → Nat) : (a.add (firstHalf n gs limit early) n gs c w p ps d).held.st =
    if M83Sums.estimate n gs a.held.st.lines p ps ≤ c.rounds then a.held.st.add n gs limit ps d else a.held.st := by
  rw [M92Joint.add_held]
  unfold M83Sums.gated
  dsimp only
  split
  · next h => exact (ite_eq_left h).symm
  · next h => exact (ite_eq_right h).symm

theorem visit_none (no : ∀ y, tryPoint n gs y = none) (t : Tab) (a : Kept State ν μ) : ∃ a', M92Joint.visit n gs w t a = (none, a') ∧ a'.held = a.held := by
  unfold M92Joint.visit
  cases t.corner n with
  | none => exact ⟨_, rfl, rfl⟩
  | some y => dsimp only; rw [no y]; exact ⟨_, rfl, rfl⟩

/-- **The bounds of the unknowns, one after another.** None is refused, none runs out of steps, and each unknown with a bound gets its fact. -/
theorem bounds_go (told : Told n gs st₀) (hs : small b n st₀.facts = true) (hT : 2 * (b * (n + 1)) + 1 ≤ c.table) (hR : 2 * (b * (n + 1)) + 1 ≤ c.rounds)
    (no : ∀ y, tryPoint n gs y = none) : ∀ (js : List Nat) (fuel : Nat) {t : Tab} (a : Kept State ν μ), (∀ j ∈ js, j < n) → Stand n gs st₀ t → InRound n st₀.facts t →
      Grew n gs c.rounds (2 ^ (b * (n + 1)) - 1) st₀ a.held.st → a.held.st.facts.length + js.length ≤ limit → js.length * (choose (n + st₀.facts.length) n - 1) ≤ fuel →
      ∃ fuel' a', M92Joint.bounds (firstHalf n gs limit early) n gs c w js fuel t a = (none, fuel', a') ∧ fuel ≤ fuel' + js.length * (choose (n + st₀.facts.length) n - 1) ∧
        Grew n gs c.rounds (2 ^ (b * (n + 1)) - 1) st₀ a'.held.st ∧ a'.held.st.facts.length ≤ a.held.st.facts.length + js.length ∧ (∀ f ∈ a.held.st.facts, f ∈ a'.held.st.facts) ∧
        ∀ j ∈ js, ∀ B, Under (st₀.facts.map (·.2)) j B → Capped n j B a'.held.st := by
  intro js
  induction js with
  | nil => intro fuel t a _ _ _ g _ _; exact ⟨fuel, a, rfl, Nat.le_add_right .., g, Nat.le_refl _, fun _ h => h, nofun⟩
  | cons j js ih =>
    intro fuel t a hj S r g room steps
    rw [List.length_cons] at room
    rw [List.length_cons, Nat.succ_mul] at steps
    have jn := hj j (.head _)
    obtain ⟨s', e⟩ := bound_free (g := (w.meter c).toGauge) hs hT j fuel a.tables r
    have uses := bound_uses (j := j) S.fine (fun r hr _ => S.low r hr) fuel
    rw [M187Enough.all_length, S.width] at uses
    have S' := S.bound j fuel
    have r' := inRound_bound r j fuel
    have ends := S.bound_ends (j := j) (fuel := fuel) (by omega)
    have shape := ends_shape j fuel (Prod.eta (t.bound j fuel)).symm
    have free := fun B (H : Under (st₀.facts.map (·.2)) j B) => fun {u k} (h : t.bound j fuel = (.unbounded u, k)) (S : Stand n gs st₀ u) => S.unbounded H h
    unfold M92Joint.bounds
    dsimp only
    rw [e]
    clear e
    revert uses S' r' ends shape free
    generalize t.bound j fuel = best
    obtain ⟨best, left⟩ := best
    intro uses S' r' ends shape free
    dsimp only at uses
    cases best with
    | spent => exact absurd rfl (ends left)
    | unbounded u =>
      dsimp only
      obtain ⟨a', e1, e2⟩ := visit_none (w := w) no u { a with tables := s' }
      rw [e1]
      dsimp only
      obtain ⟨fuel', a'', h1, h2, h3, h4, h5, h6⟩ := ih left a' (fun j h => hj j (.tail _ h)) S' r' (e2 ▸ g) (by rw [e2]; show a.held.st.facts.length + _ ≤ _; omega) (by omega)
      rw [e2] at h4 h5
      refine ⟨fuel', a'', h1, by rw [List.length_cons, Nat.succ_mul]; omega, h3, by rw [List.length_cons]; have h4 : a''.held.st.facts.length ≤ a.held.st.facts.length + js.length := h4; omega, h5, fun i hi B H => ?_⟩
      cases hi with
      | head => exact (free B H rfl S').elim
      | tail _ hi => exact h6 i hi B H
    | bounded u q =>
      obtain ⟨S', hq, ho⟩ := S'
      have r' := r'.1
      have need : M83Sums.estimate n gs a.held.st.lines (.bound j) (lowest (u.parts q)) ≤ c.rounds :=
        Nat.le_trans need_le (Nat.le_trans (need_parts told hs g.grown.longer S'.fine S'.width r' hq).1 hR)
      dsimp only
      generalize ea : Kept.add (firstHalf n gs limit early) n gs c w _ (.bound j) (lowest (u.parts q)) _ = a₁
      have st₁ : a₁.held.st = a.held.st.add n gs limit (lowest (u.parts q)) fun row => (row.1.getD j 0).toNat := by
        rw [← ea, kept_add]; exact ite_eq_left need
      obtain ⟨a', e1, e2⟩ := visit_none (w := w) no u a₁
      rw [e1]
      dsimp only
      have none_ : u.enters q (· < 0) = none := by
        have h := shape.1; unfold grows at h; rw [shape.2] at h; exact h
      have capped : ∀ B, Under (st₀.facts.map (·.2)) j B → Capped n j B a₁.held.st := fun B H => by
        rw [st₁]
        exact capped_add g.grown.told.even.facts (by omega) (new_fact g.grown.told g.grown.longer S' H jn hq ho none_)
      obtain ⟨xs, more, one⟩ := add_more (n := n) (gs := gs) limit a.held.st (lowest (u.parts q)) fun row => (row.1.getD j 0).toNat
      have g₁ : Grew n gs c.rounds (2 ^ (b * (n + 1)) - 1) st₀ a₁.held.st := by
        rw [st₁]
        refine ⟨g.grown.table S'.fit.real hq ?_ (size_iff.mp (small_size hs r')) limit _, g.narrow.add limit need _, ?_⟩
        · rw [ho]; unfold meaning; rw [say_unknown jn]; exact unit_light n j
        · obtain ⟨ys, h⟩ := g.more; exact ⟨ys ++ xs, by rw [more, h, List.append_assoc]⟩
      have len₁ : a₁.held.st.facts.length ≤ a.held.st.facts.length + 1 := by rw [st₁, more, List.length_append]; omega
      obtain ⟨fuel', a'', h1, h2, h3, h4, h5, h6⟩ := ih left a' (fun j h => hj j (.tail _ h)) S' r' (e2 ▸ g₁) (by rw [e2]; omega) (by omega)
      rw [e2] at h4 h5
      refine ⟨fuel', a'', h1, by rw [List.length_cons, Nat.succ_mul]; omega, h3, by rw [List.length_cons]; omega, fun f hf => h5 f (by rw [st₁]; exact add_keeps limit _ _ f hf), fun i hi B H => ?_⟩
      cases hi with
      | head => obtain ⟨f, hf, i⟩ := capped B H; exact ⟨f, h5 f hf, i⟩
      | tail _ hi => exact h6 i hi B H

/-! ## The cuts -/

section Count

variable {σ : Type} {stop : σ → Bool} {f : σ → M46Allow.Cut → σ} {R : Nat → σ → Prop}

/-- **How many cuts there are**: no more than the allowance and no more than there are divisors. -/
theorem divisors_count {s : Src} {r : Row} (step : ∀ k d x, 1 < d → d ≤ largest r → R k x → R (k + 1) (f x (M46Allow.cut s r d))) :
    ∀ (allow todo d k : Nat) (x : σ), 1 < d → (0 < todo → d + todo ≤ largest r + 1) → R k x →
      ∃ k', R k' (M63Joined.divisors stop f s r allow todo d x).1 ∧ k' + (M63Joined.divisors stop f s r allow todo d x).2.1 ≤ k + allow ∧ k' ≤ k + todo
  | allow, 0, _, k, x, _, _, h => by unfold M63Joined.divisors; exact ⟨k, h, Nat.le_refl _, Nat.le_refl _⟩
  | 0, todo + 1, _, k, x, _, _, h => by unfold M63Joined.divisors; exact ⟨k, h, Nat.le_refl _, Nat.le_add_right ..⟩
  | allow + 1, todo + 1, d, k, x, h1, h2, h => by
    unfold M63Joined.divisors
    have h2 := h2 (Nat.succ_pos _)
    split
    · exact ⟨k, h, Nat.le_refl _, Nat.le_add_right ..⟩
    · obtain ⟨k', a, b, c⟩ := divisors_count step allow todo (d + 1) (k + 1) _ (by omega) (by omega) (step k d x h1 (by omega) h)
      exact ⟨k', a, by omega, by omega⟩

/-- The divisors of these facts, all together. -/
def divisorsOf (rows : List Row) : Nat := (rows.map fun r => largest r - 1).sum

theorem walk_count : ∀ (facts : List (Src × Row)) (allow k : Nat) (x : σ), (∀ g ∈ facts, ∀ k d x, 1 < d → d ≤ largest g.2 → R k x → R (k + 1) (f x (M46Allow.cut g.1 g.2 d))) → R k x →
    ∃ k', R k' (M63Joined.walk stop f facts allow x).1 ∧ k' + (M63Joined.walk stop f facts allow x).2.1 ≤ k + allow ∧ k' ≤ k + divisorsOf (facts.map (·.2))
  | [], allow, k, x, _, h => ⟨k, h, Nat.le_refl _, Nat.le_refl _⟩
  | (s, r) :: facts, allow, k, x, step, h => by
    unfold M63Joined.walk
    have sum : divisorsOf (((s, r) :: facts).map (·.2)) = (largest r - 1) + divisorsOf (facts.map (·.2)) := by unfold divisorsOf; rw [List.map_cons, List.map_cons, List.sum_cons]
    rw [sum]
    obtain ⟨k₁, a, b, c⟩ := divisors_count (stop := stop) (step _ (.head _)) allow (largest r - 1) 2 k x (by decide) (by dsimp only; omega) h
    dsimp only at a b c ⊢
    generalize M63Joined.divisors stop f s r allow (largest r - 1) 2 x = y at a b ⊢
    obtain ⟨x', left, m⟩ := y
    cases m with
    | some m => exact ⟨k₁, a, b, by omega⟩
    | none =>
      obtain ⟨k', a', b', c'⟩ := walk_count facts left k₁ x' (fun g hg => step g (.tail _ hg)) a
      dsimp only at b ⊢
      exact ⟨k', a', by omega, by omega⟩

end Count

/-- **A cut keeps all of it.** The fact that is cut is one that the round began with. -/
theorem Grew.cut {a : Kept State ν μ} (g : Grew n gs c.rounds M st₀ a.held.st) (hM : ∀ f ∈ st₀.facts, M97Facts.Below M f.2) {f : Src × Row} (hf : f ∈ st₀.facts) {d : Nat} (h1 : 1 < d)
    (h2 : d ≤ largest f.2) : Grew n gs c.rounds M st₀ (Kept.cut (firstHalf n gs limit early) n gs c w a (M46Allow.cut f.1 f.2 d)).held.st ∧
      ∃ xs, (Kept.cut (firstHalf n gs limit early) n gs c w a (M46Allow.cut f.1 f.2 d)).held.st.facts = a.held.st.facts ++ xs ∧ xs.length ≤ 1 := by
  unfold Kept.cut
  rw [kept_add]
  split
  · next he =>
    have old := g.grown.keeps f hf
    have say_ := g.grown.told.facts f old
    have need : M66Find.need n gs a.held.st.lines (M46Allow.cut f.1 f.2 d).1 ≤ c.rounds := by
      refine Nat.le_trans need_le ?_
      obtain ⟨l, h3, h4⟩ := M83Sums.cut_loads (gs := gs) (lines := a.held.st.lines) say_ (g.grown.told.even.facts f old) (by omega) h2
      have e : M83Sums.estimate n gs a.held.st.lines (.cut d) (M46Allow.cut f.1 f.2 d).1 = M83Sums.cutBits f.2 := by
        show (match M23Round.find n gs a.held.st.lines a.held.st.lines.length f.1 with | .ok r => M83Sums.cutBits r | .error _ => 0) = _
        rw [show M23Round.find n gs a.held.st.lines a.held.st.lines.length f.1 = .ok f.2 from say_]
      unfold M66Find.needSum
      rw [h3]
      exact Nat.le_trans h4 (e ▸ he)
    obtain ⟨t1, t2, t3⟩ := add_facts g.grown.told limit (M46Allow.cut f.1 f.2 d).1 fun _ => (M46Allow.cut f.1 f.2 d).2
    obtain ⟨xs, more, one⟩ := add_more (n := n) (gs := gs) limit a.held.st (M46Allow.cut f.1 f.2 d).1 fun _ => (M46Allow.cut f.1 f.2 d).2
    refine ⟨⟨⟨t1, g.grown.longer.trans t2, fun x hx => add_keeps limit _ _ x (g.grown.keeps x hx), fun x hx => ?_⟩, g.narrow.add limit need _, ?_⟩, xs, more, one⟩
    · rcases t3 x hx with hx | hx
      · exact g.grown.facts x hx
      · exact .inr fun i => Nat.le_trans (cut_below g.grown.told old h1 hx i) (hM f hf i)
    · obtain ⟨ys, h⟩ := g.more; exact ⟨ys ++ xs, by rw [more, h, List.append_assoc]⟩
  · exact ⟨g, [], (List.append_nil _).symm, Nat.zero_le _⟩

/-- **The cuts of a round**: they add no more facts than there are cuts, and lose none. -/
theorem cuts_go {stop : Kept State ν μ → Bool} (a : Kept State ν μ) (allow : Nat) (g : Grew n gs c.rounds M st₀ a.held.st) (hM : ∀ f ∈ st₀.facts, M97Facts.Below M f.2) :
    let x := M63Joined.walk stop (Kept.cut (firstHalf n gs limit early) n gs c w) st₀.facts allow a
    Grew n gs c.rounds M st₀ x.1.held.st ∧ x.1.held.st.facts.length ≤ a.held.st.facts.length + min allow (divisorsOf (st₀.facts.map (·.2))) ∧ ∀ f ∈ a.held.st.facts, f ∈ x.1.held.st.facts := by
  obtain ⟨k, ⟨h1, h2, h3⟩, h4, h5⟩ := walk_count (stop := stop) (f := Kept.cut (firstHalf n gs limit early) n gs c w)
    (R := fun k x => Grew n gs c.rounds M st₀ x.held.st ∧ x.held.st.facts.length ≤ a.held.st.facts.length + k ∧ ∀ f ∈ a.held.st.facts, f ∈ x.held.st.facts) st₀.facts allow 0 a
    (fun f hf k d x h1 h2 ⟨a1, a2, a3⟩ => by
      obtain ⟨b1, xs, b2, b3⟩ := a1.cut (limit := limit) (early := early) (w := w) hM hf h1 h2
      exact ⟨b1, by rw [b2, List.length_append]; omega, fun f hf => by rw [b2]; exact List.mem_append_left _ (a3 f hf)⟩)
    ⟨g, Nat.le_refl _, fun _ h => h⟩
  exact ⟨h1, by omega, h3⟩

end Loop

/-! ## The numbers of the next round -/

/-- **The facts of the next round are small as well**, with room for `n` more doublings. -/
theorem next_small (hb : 2 ≤ b) (told : Told n gs st) (h : ∀ f ∈ st.facts, M97Facts.Below (2 ^ (b * (n + 1)) - 1) f.2) : small (b * (n + 1) + n) n st.facts = true := by
  unfold small
  have h2 : 2 ≤ b * (n + 1) + n := by have := Nat.le_trans hb (show b ≤ b * (n + 1) from Nat.le_mul_of_pos_right b (Nat.succ_pos n)); omega
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true h2, List.all_eq_true.mpr fun f hf => ?_⟩
  have wide := told.even.facts f hf
  refine Bool.and_eq_true_iff.mpr ⟨?_, (M113Look.spend_ok ..).mpr ⟨congrArg (· + 1) wide, ?_⟩⟩
  · unfold M113Look.honest
    split
    · next j e =>
      by_cases hj : n ≤ j
      · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true hj))
      · have := told.facts f hf
        rw [e, say_unknown (Nat.not_le.mp hj)] at this
        exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (Except.ok.inj this).symm))
    · rfl
  · have b0 := h f hf 0
    have sum : ∀ (cs : List Int) (m : Nat), (∀ c ∈ cs, c.natAbs ≤ m) → (cs.map Int.natAbs).sum ≤ cs.length * m := by
      intro cs m
      induction cs with
      | nil => exact fun _ => Nat.zero_le _
      | cons c cs ih =>
        intro h
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := h c (.head _); have := ih fun c hc => h c (.tail _ hc)
        omega
    have b1 := sum f.2.1 (2 ^ (b * (n + 1)) - 1) fun c hc => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
      have := h f hf (i + 1)
      rwa [show vec f.2 (i + 1) = c from (List.getD_eq_getElem?_getD ..).trans (congrArg (Option.getD · 0) hi)] at this
    rw [wide] at b1
    have b0 : f.2.2.natAbs ≤ 2 ^ (b * (n + 1)) - 1 := b0
    have h3 : (n + 1) * 2 ^ (b * (n + 1)) ≤ 2 ^ n * 2 ^ (b * (n + 1)) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    rw [← Nat.pow_add, Nat.add_comm n (b * (n + 1))] at h3
    have pos := Nat.two_pow_pos (b * (n + 1))
    have h4 : (n + 1) * (2 ^ (b * (n + 1)) - 1) + (n + 1) = (n + 1) * 2 ^ (b * (n + 1)) := by rw [← Nat.mul_succ]; congr 1; omega
    rw [Nat.succ_mul n (2 ^ (b * (n + 1)) - 1)] at h4
    show M95Reach.total f.2 ≤ _
    unfold M95Reach.total
    omega

/-! ## A round that ends -/

/-- **A round whose facts no fractions satisfy ends with evidence**, whatever lines there are already. For the first round this is step M196's `Room.first`. -/
theorem last_round {limit : Nat} {early : M63Joined.Early} {caps : Caps} {w : Notes ν μ} {a : Kept State ν μ} (told : Told n gs a.held.st) (narrow : Narrow caps.rounds n gs a.held.st.lines)
    (hs : small b n a.held.st.facts = true) (hT : 2 * (b * (n + 1)) + 1 ≤ caps.table) (hF : 2 * (b * (n + 1)) + 1 ≤ caps.final) {fuel : Nat} (steps : 2 ^ (n + a.held.st.facts.length) ≤ fuel + 1)
    (against : Against (a.held.st.facts.map (·.2))) (k allow : Nat) (left : Option M63Joined.Left) :
    ∃ D h, (M92Joint.rounds (firstHalf n gs limit early) n gs caps.inner w (k + 1) fuel allow left a).told (firstHalf n gs limit early) caps = .closed (.said (.replied (.excluded (n := n) (gs := gs) D h))) := by
  obtain ⟨s', e⟩ := M196Round.solve_free (g := w.meter caps.inner) hs hT fuel a.tables
  rcases M187Enough.settle_decides told steps with ⟨u, r, j, h, -⟩ | ⟨u, j, h, no⟩
  · obtain ⟨row, sum, never⟩ := M187Enough.clash_sum told h
    obtain ⟨⟨r', hr, wide⟩, f⟩ : (InRound n a.held.st.facts u ∧ r ∈ u.eqns ∧ u.columns.length = n) ∧ M187Enough.Fine (M187Enough.all n a.held.st) u := by
      obtain ⟨⟨h1, h2, h3⟩, hr, -, -⟩ := M162Clash.settle_clash (P := fun t => InRound n a.held.st.facts t ∧ M187Enough.Fine (M187Enough.all n a.held.st) t ∧ t.columns.length = n)
        (fun t p q ⟨⟨k, h1⟩, h2, h3⟩ hp nz => ⟨⟨k + 1, h1.pivot hp nz⟩, fine_pivot h2 hp nz, List.length_set.trans h3⟩) fuel
        ⟨⟨0, .refl⟩, M187Enough.start_fine told, by show ((List.range n).map Src.unknown).length = n; rw [List.length_map, List.length_range]⟩ h
      exact ⟨⟨h1, hr, h3⟩, h2⟩
    have need := (need_parts told hs (.refl _) f wide r' hr).2
    obtain ⟨D, h', done⟩ := closes_lines (c := caps.rounds) (f := caps.final) narrow sum never (Nat.le_trans need hF)
    refine ⟨D, h', ?_⟩
    unfold M92Joint.rounds
    rw [show (w.meter caps.inner).solve fuel (start n ((firstHalf n gs limit early).facts a.held.st)) a.tables = _ from e, h]
    exact congrArg M92Joint.Told.closed done
  · exact absurd against no

/-! ## Two rounds -/

/-- The cuts of the first round. -/
def cutsOf (gs : List Con) (lim : Limits) : Nat := min lim.divisors (divisorsOf (rowsOf gs))

/-- **What the second round asks of a request and the limits**, one field for each limit. `b` is chosen freely: the numbers of each guard have a sum below `2 ^ b`. -/
structure Two (n : Nat) (gs : List Con) (lim : Limits) (b : Nat) : Prop where
  two : 2 ≤ b
  /-- Each row has a coefficient for each unknown, and small numbers. -/
  rows : ∀ g ∈ gs, g.cs.length = n ∧ M95Reach.total (g.cs, g.k) < 2 ^ b
  /-- **Size, the sums of the rounds**: the sum for a bound may be as long as a table of the first round. -/
  sums : 2 * (b * (n + 1)) + 1 ≤ lim.caps.rounds
  /-- **Size, the tables** of the second round. -/
  tables : 2 * ((b * (n + 1) + n) * (n + 1)) + 1 ≤ lim.caps.table
  /-- **Size, the last sum.** -/
  last : 2 * ((b * (n + 1) + n) * (n + 1)) + 1 ≤ lim.caps.final
  /-- **Facts**: the guards, and one bound for each unknown. -/
  facts : gs.length + n ≤ lim.facts
  /-- **Steps**: to the first corner, for each bound, and in the second round. -/
  steps : (2 ^ (n + gs.length) - 1) + n * (choose (n + gs.length) n - 1) + (2 ^ (n + (gs.length + n + cutsOf gs lim)) - 1) ≤ lim.pivots
  rounds : 2 ≤ lim.rounds

def Two.check (n : Nat) (gs : List Con) (lim : Limits) (b : Nat) : Bool :=
  decide (2 ≤ b) && gs.all (fun g => g.cs.length == n && decide (M95Reach.total (g.cs, g.k) < 2 ^ b)) && decide (2 * (b * (n + 1)) + 1 ≤ lim.caps.rounds) &&
    decide (2 * ((b * (n + 1) + n) * (n + 1)) + 1 ≤ lim.caps.table) && decide (2 * ((b * (n + 1) + n) * (n + 1)) + 1 ≤ lim.caps.final) && decide (gs.length + n ≤ lim.facts) &&
    decide ((2 ^ (n + gs.length) - 1) + n * (choose (n + gs.length) n - 1) + (2 ^ (n + (gs.length + n + cutsOf gs lim)) - 1) ≤ lim.pivots) && decide (2 ≤ lim.rounds)

theorem Two.check_iff {lim : Limits} : Two.check n gs lim b = true ↔ Two n gs lim b := by
  unfold Two.check
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, List.all_eq_true]
  constructor
  · intro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    exact ⟨h1, fun g hg => let ⟨x, y⟩ := Bool.and_eq_true_iff.mp (h2 g hg); ⟨eq_of_beq x, of_decide_eq_true y⟩, h3, h4, h5, h6, h7, h8⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h1, fun g hg => Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (h2 g hg).1, decide_eq_true (h2 g hg).2⟩⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩

instance {lim : Limits} : Decidable (Two n gs lim b) := decidable_of_iff _ Two.check_iff

/-- The rows of these bounds. -/
def capRows (n : Nat) (caps : List (Nat × Nat)) : List Row := caps.map fun p => cap n p.1 p.2

/-- **A contradiction of the second round**: each of `caps` is a bound of an unknown, rounded down, and no fractions satisfy the rows with these bounds. -/
structure Rounded (n : Nat) (rows : List Row) (caps : List (Nat × Nat)) : Prop where
  bound : ∀ p ∈ caps, p.1 < n ∧ Under rows p.1 p.2
  against : Against (rows ++ capRows n caps)

theorem side_cap {Y : Nat → Int} {h : Int} {j B : Nat} (hj : j < n) : side Y h (cap n j B) = Y j - B * h := by
  have key : ∀ (n j : Nat) (C : Nat → M87Exact.Vec), j < n → M87Exact.view C (AbsCases.unit n j 1) 0 = C j 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro j C h
      cases j with
      | zero => show 1 * C 0 0 + M87Exact.view _ (List.replicate n 0) 0 = _; rw [view_none, Int.one_mul, Int.add_zero]
      | succ j => show 0 * C 0 0 + M87Exact.view _ (AbsCases.unit n j 1) 0 = _; rw [ih j _ (Nat.lt_of_succ_lt_succ h), Int.zero_mul, Int.zero_add]
  show -(B : Int) * h + M87Exact.view (fun i => place Y h (i + 1)) (AbsCases.unit n j 1) 0 = _
  rw [key n j _ hj, Int.neg_mul]
  show -(B * h) + Y j = _
  omega

/-- **A bound is itself a contradiction in fractions**: that of the rows with `B + 1 ≤ j`. So step M187's search decides it, before any search of the command. -/
theorem under_iff {rows : List Row} {j B : Nat} (hj : j < n) : Under rows j B ↔ Against (rows ++ [(AbsCases.unit n j (-1), (B : Int) + 1)]) := by
  have e : ∀ (Y : Nat → Int) (h : Int), side Y h (AbsCases.unit n j (-1), (B : Int) + 1) = (B + 1 : Int) * h - Y j := fun Y h => by
    have := M162Clash.side_unit Y h hj
    show (B + 1 : Int) * h + M87Exact.view (fun i => place Y h (i + 1)) (AbsCases.unit n j (-1)) 0 = _
    have this : (0 : Int) * h + M87Exact.view (fun i => place Y h (i + 1)) (AbsCases.unit n j (-1)) 0 = -Y j := this
    omega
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

/-- **No whole numbers satisfy the rows**, so that no point is ever found. -/
theorem Rounded.none {caps : List (Nat × Nat)} (R : Rounded n (rowsOf gs) caps) (wide : ∀ g ∈ gs, g.cs.length = n) (y : List Nat) : tryPoint n gs y = none := by
  unfold tryPoint
  refine dite_eq_right fun ⟨hy, all⟩ => ?_
  let Y : Nat → Int := fun j => (y.getD j 0 : Nat)
  have rows : ∀ r ∈ rowsOf gs, side Y 1 r ≤ 0 := fun r hr => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    have e := side_dot 1 y Y c.cs 0 ((wide c hc).trans hy.symm) fun j _ => Int.one_mul _
    have h := of_decide_eq_true (List.all_eq_true.mp all c hc)
    show c.k * 1 + M87Exact.view (fun i _ => Y (i + 0)) c.cs 0 ≤ 0
    rw [e, List.drop_zero]; omega
  refine R.against Y 1 (by decide) (fun j => Int.natCast_nonneg _) fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact rows r hr
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := R.bound p hp
    have := h2 Y 1 (by decide) (fun j => Int.natCast_nonneg _) rows
    rw [side_cap h1]; omega

/-- **What entails the rows and the bounds has no solution in fractions.** -/
theorem Rounded.over {caps : List (Nat × Nat)} (R : Rounded n (rowsOf gs) caps) {facts : List (Src × Row)} (wide : ∀ f ∈ facts, f.2.1.length = n) (old : ∀ r ∈ rowsOf gs, r ∈ facts.map (·.2))
    (capped : ∀ p ∈ caps, ∃ f ∈ facts, implied (cap n p.1 p.2) f.2 = true) : Against (facts.map (·.2)) := fun Y h hh hY hold => by
  refine R.against Y h hh hY fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact hold r (old r hr)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨f, hf, i⟩ := capped p hp
    exact Int.le_trans (M162Clash.side_mono hh hY ((cap_length ..).trans (wide f hf).symm) i) (hold _ (List.mem_map_of_mem hf))

/-- **The second round finds it, if the first one doesn't.** -/
theorem Two.first {lim : Limits} {caps : List (Nat × Nat)} (T : Two n gs lim b) (R : Rounded n (rowsOf gs) caps) (w : Notes ν μ) (s : ν) (e : μ) :
    ∃ D h, (M92Joint.firstPart n gs lim w s e).told = .closed (.said (.replied (.excluded D h))) := by
  let st₀ : State := M46Allow.initial gs
  let a : Kept State ν μ := ⟨{ st := st₀ }, s, e⟩
  have wide : ∀ g ∈ gs, g.cs.length = n := fun g hg => (T.rows g hg).1
  have told : Told n gs st₀ := M97Rounds.initial_told wide
  have hs : small b n st₀.facts = true := M196Round.small_rows.mpr ⟨T.two, T.rows⟩
  have rows : st₀.facts.map (·.2) = rowsOf gs := M196Round.initial_rows gs
  have len₀ : st₀.facts.length = gs.length := M196Round.initial_length gs
  have more : b * (n + 1) ≤ (b * (n + 1) + n) * (n + 1) := Nat.le_trans (Nat.le_add_right ..) (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
  have hT : 2 * (b * (n + 1)) + 1 ≤ lim.caps.table := by have := T.tables; omega
  have hF : 2 * (b * (n + 1)) + 1 ≤ lim.caps.final := by have := T.last; omega
  have steps := T.steps
  have p₁ := Nat.two_pow_pos (n + gs.length)
  obtain ⟨k, hk⟩ : ∃ k, lim.rounds = k + 1 + 1 := ⟨lim.rounds - 2, by have := T.rounds; omega⟩
  show ∃ D h, (M92Joint.rounds (firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w lim.rounds lim.pivots lim.divisors none a).told (firstHalf n gs lim.facts lim.early) lim.caps = _
  rw [hk]
  -- How the first round ends, with the steps that it needs and with those that it has.
  rcases M187Enough.settle_decides told (fuel := 2 ^ (n + gs.length) - 1) (by rw [len₀]; omega) with ⟨_, _, _, -, against⟩ | ⟨u, j₀, h₀, free⟩
  · exact last_round (a := a) told Narrow.nil hs hT hF (by show 2 ^ (n + st₀.facts.length) ≤ _; rw [len₀]; omega) against _ _ _
  obtain ⟨extra, hx⟩ : ∃ extra, lim.pivots = (2 ^ (n + gs.length) - 1) + extra := ⟨lim.pivots - (2 ^ (n + gs.length) - 1), by omega⟩
  have h₁ := M70Probe.settle_more extra h₀ nofun
  rw [← hx] at h₁
  have S : Stand n gs st₀ u := .settle told h₁
  obtain ⟨s', e₁⟩ := M196Round.solve_free (g := w.meter lim.caps.inner) hs hT lim.pivots s
  obtain ⟨a₁, e₂, e₂'⟩ := visit_none (w := w) (R.none wide) u { a with tables := s' }
  have start_ : Grew n gs lim.caps.rounds (2 ^ (b * (n + 1)) - 1) st₀ a₁.held.st := by rw [e₂']; exact ⟨.refl told, Narrow.nil, [], (List.append_nil _).symm⟩
  have len₁ : a₁.held.st.facts.length = gs.length := by rw [e₂']; exact len₀
  obtain ⟨fuel₂, a₂, e₃, f₃, g₂, len₂, -, capped⟩ := bounds_go (limit := lim.facts) (early := lim.early) (c := lim.caps.inner) (w := w) told hs hT T.sums (R.none wide) (List.range n) (j₀ + extra) a₁
    (fun _ h => List.mem_range.mp h) S (inRound_settle h₁) start_ (by rw [len₁, List.length_range]; exact T.facts) (by rw [List.length_range, len₀]; omega)
  rw [List.length_range, len₀] at f₃
  rw [List.length_range, len₁] at len₂
  have below : ∀ f ∈ st₀.facts, M97Facts.Below (2 ^ (b * (n + 1)) - 1) f.2 :=
    (M97Rounds.start_below (by have := Nat.pow_le_pow_right Nat.two_pos (show 1 ≤ b * (n + 1) from Nat.mul_pos (by have := T.two; omega) (Nat.succ_pos n)); omega)).mp
      (size_iff.mp (small_size hs ⟨0, .refl⟩))
  obtain ⟨g₃, len₃, keep₃⟩ := cuts_go (limit := lim.facts) (early := lim.early) (c := lim.caps.inner) (w := w)
    (stop := fun a => (firstHalf n gs lim.facts lim.early).idle a.held.st) a₂ lim.divisors g₂ below
  unfold M92Joint.rounds
  rw [show (w.meter lim.caps.inner).solve lim.pivots (start n ((firstHalf n gs lim.facts lim.early).facts a.held.st)) a.tables = _ from e₁, h₁]
  dsimp only
  rw [e₂]
  dsimp only
  rw [e₃]
  dsimp only
  rw [show (firstHalf n gs lim.facts lim.early).dirs = [] from rfl]
  unfold M92Joint.sums
  dsimp only
  rw [show (firstHalf n gs lim.facts lim.early).facts a.held.st = st₀.facts from rfl]
  generalize M63Joined.walk _ (Kept.cut (firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w) st₀.facts lim.divisors a₂ = x at g₃ len₃ keep₃ ⊢
  have against : Against (x.1.held.st.facts.map (·.2)) := R.over g₃.grown.told.even.facts
    (fun r hr => by rw [← rows] at hr; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr; exact List.mem_map_of_mem (g₃.grown.keeps f hf))
    (fun p hp => by
      obtain ⟨h1, h2⟩ := R.bound p hp
      obtain ⟨f, hf, i⟩ := capped p.1 (List.mem_range.mpr h1) p.2 (rows ▸ h2)
      exact ⟨f, keep₃ f hf, i⟩)
  -- Something is new, or the first round would have ended.
  have new : ¬ (firstHalf n gs lim.facts lim.early).same x.1.held.st a.held.st = true := fun same => by
    obtain ⟨xs, hxs⟩ := g₃.more
    have same : x.1.held.st.facts.length = st₀.facts.length := of_decide_eq_true same
    rw [hxs, List.length_append] at same
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hxs, this, List.append_nil] at against
    exact free against
  rw [ite_eq_right new]
  rw [rows] at len₃
  have len₃ : x.1.held.st.facts.length ≤ gs.length + n + cutsOf gs lim := by unfold cutsOf; omega
  refine last_round (b := b * (n + 1) + n) g₃.grown.told g₃.narrow (next_small T.two g₃.grown.told fun f hf => (g₃.grown.facts f hf).elim (below f) id) T.tables T.last ?_ against _ _ _
  have := Nat.pow_le_pow_right Nat.two_pos (Nat.add_le_add_left len₃ n)
  omega

/-- **So the finder says no**, whatever its other limits are. -/
theorem Two.run {lim : Limits} {caps : List (Nat × Nat)} (T : Two n gs lim b) (R : Rounded n (rowsOf gs) caps) : ∃ D, (M144Stops.look n gs lim ()).1 = .no D := by
  obtain ⟨D, h, e⟩ := T.first R Notes.none () ()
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

/-! ## The command -/

/-- **`#logic_neg_find`'s search says no** wherever the divided guards and the bounds that they give, rounded down, have no solution in fractions. The room is asked of the divided guards. -/
theorem Two.command {lim : Limits} {caps : List (Nat × Nat)} (T : Two n (gs.map M174Divide.tight) lim b) (R : Rounded n (rowsOf (gs.map M174Divide.tight)) caps) :
    ∃ D, (M182Retry.look n gs lim ()).1 = .no D := by
  obtain ⟨D, h⟩ := T.run R
  have e : ∃ D, (M174Divide.look n gs lim ()).1 = .no D := by
    unfold M174Divide.look
    generalize M144Stops.look n (gs.map M174Divide.tight) lim () = r at h ⊢
    obtain ⟨f, bs⟩ := r
    cases (h : f = .no D)
    exact ⟨_, rfl⟩
  obtain ⟨D, e⟩ := e
  exact ⟨D, by rw [M182Retry.look_keeps (fun why h => by rw [e] at h; cases h)]; exact e⟩

/-- **And its evidence is accepted for the guards as they were written** (step M205). -/
theorem Two.accepted {lim : Limits} {caps : List (Nat × Nat)} (T : Two n (gs.map M174Divide.tight) lim b) (R : Rounded n (rowsOf (gs.map M174Divide.tight)) caps) :
    ∃ D, (M182Retry.look n gs lim ()).1 = .no D ∧ M23Round.check n gs D = none := by
  obtain ⟨D, h⟩ := T.command R
  have := M205Lift.command_accepted n gs lim
  rw [h] at this
  exact ⟨D, h, this⟩

end Cleap.Bridge.M213Second
