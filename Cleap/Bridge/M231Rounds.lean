import Cleap.Bridge.M231Divisors

/-!
# Cleap.Bridge.M231Rounds: further rounds with the bounds of pairs in the second half of the command's search (step M231, an experiment)

doc/TASK-LEAN-AFTER-1702.md M231; doc/reports/REPORT-M231.md. Step M222 follows the second half of `#logic_neg_find`'s search for one round with the limits of the unknowns and of the sums and differences of two, and then to the contradiction. Here another such round may come between.

* `Levels`: **a contradiction after some levels of limits.** Each level has limits of some sums, rounded down, read from the rows and the levels before it. A limit may be below 0.
* `Begun`: what holds where a round begins. A fact that was dropped is implied by one that is there, so that no level is lost (`M223Rounds.Covers`). `round_go`: **one round keeps it.**
* `Rest`, `restSteps`: what the later rounds ask of the limits and the steps, from numbers alone.
* `Twice`: what is asked of a request. `Twice.accepted`: **then the command's search says no, and the check on the guards as written accepts its evidence**, if the first half leaves the steps.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M231Rounds

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M30Bound (Tab Eqn State start lowest implied tryPoint)
open Cleap.Bridge.M41Pair (Direction directions common)
open Cleap.Bridge.M46Allow (largest)
open Cleap.Bridge.M76Loop (Meter)
open Cleap.Bridge.M80Search (Over implied_self implied_trans)
open Cleap.Bridge.M83Sums (secondHalf)
open Cleap.Bridge.M92Joint (Limits Notes Kept)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Rounds (size_iff)
open Cleap.Bridge.M113Look (small small_size small_facts InRound)
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M162Found (seen)
open Cleap.Bridge.M204Bound
open Cleap.Bridge.M213Replay (Narrow)
open Cleap.Bridge.M213Second (divisorsOf)
open Cleap.Bridge.M222Later
open Cleap.Bridge.M222Sum
open Cleap.Bridge.M223Facts (weight half cut_light)
open Cleap.Bridge.M223Rounds (Covers top top_pos le_top)
open Cleap.Bridge.M231Divisors

variable {ν μ : Type} {n b : Nat} {gs : List Con} {rows : List Row}

/-! ## Levels of limits -/

/-- The rows of some limits. -/
def capRows (n : Nat) (caps : List (Direction × Int)) : List Row := caps.map fun p => capRow n p.1 p.2

/-- **A contradiction after levels of limits** for the finder's sums. One level is step M222's `Limited`, two are step M231's question. -/
def Levels (n : Nat) : List Row → List (List (Direction × Int)) → Prop
  | rows, [] => Against rows
  | rows, caps :: levels => (∀ p ∈ caps, p.1 ∈ sumsOf n ∧ UnderSum rows p.1 p.2) ∧ Levels n (rows ++ capRows n caps) levels

/-- A limit of the rows is one of the facts. -/
theorem under {facts : List (Src × Row)} (C : Covers facts rows) {d : Direction} {B : Int} (H : UnderSum rows d B) : UnderSum (facts.map (·.2)) d B := fun Y h hh hY hold => H Y h hh hY (C.holds hh hY hold)

theorem level {facts : List (Src × Row)} (C : Covers facts rows) (wide : ∀ f ∈ facts, f.2.1.length = n) {caps : List (Direction × Int)} (h : ∀ p ∈ caps, ∃ f ∈ facts, implied (capRow n p.1 p.2) f.2 = true) :
    Covers facts (rows ++ capRows n caps) := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · exact C r hr
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨f, hf, i⟩ := h p hp
    exact ⟨f, hf, (capRow_length ..).trans (wide f hf).symm, i⟩

/-- **Facts that have all their own limits have every level**, so that no round is needed any more. -/
theorem Levels.closed {facts : List (Src × Row)} (wide : ∀ f ∈ facts, f.2.1.length = n) (own : ∀ d ∈ sumsOf n, ∀ B, UnderSum (facts.map (·.2)) d B → ∃ f ∈ facts, implied (capRow n d B) f.2 = true) :
    ∀ (levels : List (List (Direction × Int))) {rows : List Row}, Levels n rows levels → Covers facts rows → Against (facts.map (·.2))
  | [], _, c, C => C.against c
  | _ :: levels, _, ⟨h, c⟩, C => Levels.closed wide own levels c (level C wide fun p hp => own p.1 (h p hp).1 p.2 (under C (h p hp).2))

/-- **No whole numbers satisfy the rows.** -/
theorem Levels.whole : ∀ (levels : List (List (Direction × Int))) {rows : List Row}, Levels n rows levels → ∀ Y : Nat → Int, (∀ j, 0 ≤ Y j) → ¬ ∀ r ∈ rows, side Y 1 r ≤ 0
  | [], _, c, Y, hY => c Y 1 (by decide) hY
  | _ :: levels, _, ⟨h, c⟩, Y, hY => fun hold => Levels.whole levels c Y hY fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact hold r hr
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have := (h p hp).2 Y 1 (by decide) hY hold
      rw [side_capRow _ (sumsOf_fit p.1 (h p hp).1).within]; omega

/-- So no point is ever found. -/
theorem Levels.none {levels : List (List (Direction × Int))} (c : Levels n (rowsOf gs) levels) (wide : ∀ g ∈ gs, g.cs.length = n) (y : List Nat) : tryPoint n gs y = none := by
  unfold tryPoint
  refine dite_eq_right fun ⟨hy, all⟩ => ?_
  let Y : Nat → Int := fun j => (y.getD j 0 : Nat)
  refine Levels.whole levels c Y (fun j => Int.natCast_nonneg _) fun r hr => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  have e := side_dot 1 y Y c.cs 0 ((wide c hc).trans hy.symm) fun j _ => Int.one_mul _
  have h := of_decide_eq_true (List.all_eq_true.mp all c hc)
  show c.k * 1 + M87Exact.view (fun i _ => Y (i + 0)) c.cs 0 ≤ 0
  rw [e, List.drop_zero]; omega

/-- Whether step M187's search shows each limit and the contradiction at the end. It needs no run of the command. -/
def Levels.check (n pivots : Nat) : List Row → List (List (Direction × Int)) → Bool
  | rows, [] => (M173Refute.oneSum pivots n rows).isSome
  | rows, caps :: levels => caps.all (fun p => decide (p.1 ∈ sumsOf n) && (M173Refute.oneSum pivots n (rows ++ [capRow n (opposite p.1) (-(p.2 + 1))])).isSome) &&
      Levels.check n pivots (rows ++ capRows n caps) levels

/-- **The check is sound**, whatever its limit is. -/
theorem Levels.of_check {pivots : Nat} : ∀ (levels : List (List (Direction × Int))) {rows : List Row}, (∀ r ∈ rows, r.1.length = n) → Levels.check n pivots rows levels = true → Levels n rows levels
  | [], _, wide, h => M187Enough.oneSum_against wide h
  | caps :: levels, rows, wide, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨fun p hp => ?_, Levels.of_check levels (fun r hr => ?_) h2⟩
    · obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 p hp)
      have h3 := of_decide_eq_true h3
      refine ⟨h3, (underSum_iff (sumsOf_fit p.1 h3).within).mpr (M187Enough.oneSum_against (fun r hr => ?_) h4)⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact wide r hr
      · rw [List.mem_singleton.mp hr]; exact capRow_length ..
    · rcases List.mem_append.mp hr with hr | hr
      · exact wide r hr
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr; exact capRow_length ..

/-! ## Where a round begins -/

/-- **What holds where a round begins**, with at most `m` facts, `l` lines and `g` divisors. -/
structure Begun (n b m l g H c : Nat) (gs : List Con) (st : M51Retire.State) : Prop where
  told : Told n gs (seen st)
  narrow : Narrow c n gs st.lines
  small_ : small b n (seen st).facts = true
  count : st.facts.length ≤ m
  lines : st.lines.length ≤ l
  light : Light H g st

/-- The steps of a round with `m` facts: to the first corner, and for the bound of each unknown and of each sum. -/
def one (n m : Nat) : Nat := (choose (n + m) n - 1) + n * (choose (n + m) n - 1) + (directions {} n).length * (choose (n + m + 1) n - 1)

/-- **A division that gives nothing new**: a row has it already, or a limit that the round finds. -/
def Idle (n : Nat) (rows : List Row) (idle : Row → Nat → Bool) : Prop := ∀ r ∈ rows, ∀ d, idle r d = true →
  ∃ q : Row, q.1.length = n ∧ implied (divide d r) q = true ∧ (q ∈ rows ∨ ∃ dir ∈ sumsOf n, ∃ B, UnderSum rows dir B ∧ q = capRow n dir B)

section Round

variable {H c₀ g₀ : Nat} {lim : Limits} {w : Notes ν μ} {spared : List Direction} {idle : Row → Nat → Bool}

/-- **One round.** Its new state has a fact for each limit, and at most `cost + c₀` more facts than before. It is the last one only if nothing is new. -/
theorem round_go {m l g : Nat} {a : Kept M51Retire.State ν μ} (R : Begun n b m l g H lim.caps.rounds gs a.held.st) (G : Ground n b gs lim.toLimits lim.caps.inner spared (seen a.held.st)) (hH : 1 ≤ H)
    (I : Idle n ((seen a.held.st).facts.map (·.2)) idle) (hc : news idle (fun _ _ => 1) ((seen a.held.st).facts.map (·.2)) ≤ c₀) (hg : news idle (fun r d => largest (divide d r) - 1) ((seen a.held.st).facts.map (·.2)) ≤ g₀)
    (free : ¬ Against ((seen a.held.st).facts.map (·.2))) (hF : m + cost spared (sumsOf n) ≤ lim.facts) (hL : l + 2 * cost spared (sumsOf n) ≤ lim.archive) {fuel : Nat} (steps : one n m ≤ fuel)
    (k allow : Nat) (left : Option M63Joined.Left) :
    ∃ (x : Kept M51Retire.State ν μ) (fuel' allow' : Nat) (left' : Option M63Joined.Left) (fin : M92Joint.End n gs M51Retire.State ν μ),
      Begun n (b * (n + 1) + n) (m + (cost spared (sumsOf n) + c₀)) (l + 2 * (cost spared (sumsOf n) + c₀)) (g + g₀) H lim.caps.rounds gs x.held.st ∧ fuel ≤ fuel' + one n m ∧
      Over (seen a.held.st).facts (seen x.held.st).facts ∧ (∀ d ∈ sumsOf n, ∀ B, UnderSum ((seen a.held.st).facts.map (·.2)) d B → HasCap n d B x.held.st) ∧
      (x.held.st.added = a.held.st.added → (seen x.held.st).facts = (seen a.held.st).facts) ∧
      M92Joint.rounds (secondHalf n gs lim.toLimits lim.early) n gs lim.caps.inner w (k + 1) fuel allow left a =
        if x.held.st.added = a.held.st.added then fin else M92Joint.rounds (secondHalf n gs lim.toLimits lim.early) n gs lim.caps.inner w k fuel' allow' left' x := by
  let E := secondHalf n gs lim.toLimits lim.early
  have told := R.told
  have len : (seen a.held.st).facts.length = a.held.st.facts.length := List.length_map _
  have lines₀ : (seen a.held.st).lines.length ≤ l := R.lines
  have len₀ : (seen a.held.st).facts.length ≤ m := len ▸ R.count
  have less := Nat.sub_le_sub_right (choose_mono n (Nat.add_le_add_left len₀ n)) 1
  have less' := Nat.sub_le_sub_right (choose_mono n (Nat.succ_le_succ (Nat.add_le_add_left len₀ n))) 1
  have all := Nat.mul_le_mul_left n less
  have all' := Nat.mul_le_mul_left (directions {} n).length less'
  have all' : (directions {} n).length * (choose (n + (seen a.held.st).facts.length + 1) n - 1) ≤ (directions {} n).length * (choose (n + m + 1) n - 1) := all'
  unfold one at steps ⊢
  have S₀ : Stage n gs lim.caps.rounds (2 ^ (b * (n + 1)) - 1) (seen a.held.st) a.held.st.added 0 a.held.st :=
    ⟨told, told, .refl _, R.narrow, fun f hf => .inl hf, fun f hf => ⟨f, hf, implied_self _⟩, by rw [len]; exact Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ => rfl⟩
  -- To the corner.
  rcases M222Steps.settle_decides told (fuel := choose (n + (seen a.held.st).facts.length) n - 1) (by omega) with ⟨_, _, _, -, against⟩ | ⟨u, j₀, h₀, -⟩
  · exact absurd against free
  obtain ⟨extra, hx⟩ : ∃ extra, fuel = (choose (n + (seen a.held.st).facts.length) n - 1) + extra := ⟨fuel - (choose (n + (seen a.held.st).facts.length) n - 1), by omega⟩
  have h₁ := M70Probe.settle_more extra h₀ nofun
  rw [← hx] at h₁
  have T : Seat n gs (seen a.held.st) u := .settle told h₁
  obtain ⟨s', e₁⟩ := M196Round.solve_free (g := w.meter lim.caps.inner) R.small_ G.tables fuel a.tables
  obtain ⟨a₁, e₂, e₂'⟩ := visit_none (w := w) G.point u { a with tables := s' }
  have e₂' : a₁.held = a.held := e₂'
  have costs : cost spared (sumsOf n) = cost spared ((List.range n).map fun j => [(1, j)]) + cost spared (directions {} n) := cost_append ..
  -- The bounds.
  obtain ⟨fuel₂, a₂, e₃, f₃, ⟨k₂, le₂, S₂⟩, o₂, caps₂⟩ := bounds_go (early := lim.early) (w := w) G (z := a.held.st.added) (List.range n) (j₀ + extra) 0 a₁ (fun _ h => List.mem_range.mp h) T (by rw [e₂']; exact S₀)
    (by show _ ≤ lim.toLimits.facts; omega) (by omega) (by rw [List.length_range]; omega)
  rw [List.length_range] at f₃
  obtain ⟨fuel₃, a₃, e₄, f₄, ⟨k₃, le₃, S₃⟩, o₃, caps₃⟩ := sums_go (early := lim.early) (w := w) G (directions {} n) fuel₂ k₂ a₂ directions_fit T S₂
    (by show _ ≤ lim.toLimits.facts; omega) (by omega) (by omega)
  have caps : ∀ d ∈ sumsOf n, ∀ B, UnderSum ((seen a.held.st).facts.map (·.2)) d B → HasCap n d B a₃.held.st := fun d hd B h => by
    rcases List.mem_append.mp hd with hd | hd
    · exact (caps₂ d hd B h).over S₂.told S₃.told o₃
    · exact caps₃ d hd B h
  -- None of them has a divisor to try.
  let P : M51Retire.State → Prop := fun st => (∃ k, Stage n gs lim.caps.rounds (2 ^ (b * (n + 1)) - 1) (seen a.held.st) a.held.st.added k st) ∧ Light H g st
  have pos : 1 ≤ 2 ^ (b * (n + 1)) - 1 := by
    have := Nat.pow_le_pow_right Nat.two_pos (show 1 ≤ b * (n + 1) from Nat.mul_pos (by have := (small_facts R.small_).1; omega) (Nat.succ_pos n)); omega
  have gain : ∀ {d : Direction} {s : Src} {D : Row → Nat} {st : M51Retire.State} {v : Tab} {r : Eqn}, Fits n d → Aimed n gs (seen a.held.st) d s v → InRound n (seen a.held.st).facts v → Aimed.Reduces n d D →
      r ∈ v.eqns → r.owner = s → (∀ x ∈ r.entries, 0 ≤ x) → M66Find.need n gs st.lines (lowest (v.parts r)) ≤ lim.caps.rounds → P st → P ((st.touch (lowest (v.parts r))).add lim.toLimits n gs (lowest (v.parts r)) D) := by
    intro d s D st v r F A r' hD hr ho up need ⟨⟨k, S⟩, L⟩
    have S := S.touch (lowest (v.parts r))
    obtain ⟨ls, x, row, prop, X⟩ := A.exact F S.told S.longer hD hr ho up
    have large := size_iff.mp (small_size R.small_ r') r.const (.tail _ (List.mem_flatMap.mpr ⟨r, hr, .head _⟩))
    have one := exact_light F X
    have L := (L.touch (lowest (v.parts r))).add (n := n) (gs := gs) (lim := lim.toLimits) G.stays prop (Nat.le_trans one hH)
    rw [show largest row - 1 = 0 by omega] at L
    exact ⟨⟨k + 1, S.add G.stays prop need (exact_below F pos X large)⟩, L⟩
  have P₂ : P a₂.held.st := bounds_keep (st₀ := seen a.held.st) G.point
    (fun j hj st v r T' hr ho up need p => gain (unit_fits hj) (T'.aimed told hj) T'.round (unit_reduces hj) hr ho up need p) (List.range n) (fun _ h => List.mem_range.mp h) T (by rw [e₂']; exact ⟨⟨0, S₀⟩, R.light⟩) e₃
  have P₃ : P a₃.held.st := sums_keep (st₀ := seen a.held.st) G.point
    (fun d F st v r S' hr ho up need p => gain F (S'.aimed told) S'.round (common_reduces F) hr ho up need p) (directions {} n) directions_fit T P₂ e₄
  -- The divisions.
  obtain ⟨k₄, g₄, ⟨S₄, o₄, L₄⟩, le₄, le₄'⟩ := walk_news (stop := fun a => E.idle a.held.st) (f := Kept.cut E n gs lim.caps.inner w) (idle := idle) (v := fun _ _ => 1) (w := fun r d => largest (divide d r) - 1)
    (R := fun i j x => Stage n gs lim.caps.rounds (2 ^ (b * (n + 1)) - 1) (seen a.held.st) a.held.st.added (k₃ + i) x.held.st ∧ Over (seen a₃.held.st).facts (seen x.held.st).facts ∧ Light H (g + j) x.held.st)
    (seen a.held.st).facts allow 0 0 a₃ (fun f hf i j d x h1 h2 ⟨X, o, L⟩ => by
      obtain ⟨X', o'⟩ := X.cut (early := lim.early) (w := w) G.stays hf (G.below f hf) h1 h2
      have say_ : say n gs x.held.st.lines f.1 = .ok f.2 := X.longer.say (told.facts f hf)
      have wide := told.even.facts f hf
      obtain ⟨xs, s'', prop, -⟩ := M175Cut.cut_proposed h1 say_ wide
      by_cases c : idle f.2 d = true
      · -- The state has it already.
        rw [ite_eq_left c, ite_eq_left c]
        obtain ⟨q, hq, i₁, i₂⟩ := I f.2 (List.mem_map_of_mem hf) d c
        obtain ⟨y, hy, i₂⟩ : ∃ y ∈ (seen x.held.st).facts, implied q y.2 = true := by
          rcases i₂ with h | ⟨dir, hd, B, hB, rfl⟩
          · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h; exact X.covers z hz
          · exact (caps dir hd B hB).over S₃.told X.told o
        have i := implied_trans (n := n) (a := (.row 0, divide d f.2)) (b := (.row 0, q)) ((List.length_map _).trans wide) hq (X.told.even.facts y hy) i₁ i₂
        have same : (Kept.cut E n gs lim.caps.inner w x (M46Allow.cut f.1 f.2 d)).held.st = x.held.st := by
          unfold Kept.cut
          rw [kept_add]
          split
          · show x.held.st.add lim.toLimits n gs (M46Allow.cut f.1 f.2 d).1 (fun _ => d) = _
            unfold M51Retire.State.add
            rw [prop]
            dsimp only
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
            exact ite_eq_left (List.any_eq_true.mpr ⟨z, hz, i⟩)
          · rfl
        rw [same]; exact ⟨X, o, L⟩
      · rw [ite_eq_right c, ite_eq_right c]
        refine ⟨X', M80Search.over_trans (n := n) S₃.told.even.facts X.told.even.facts X'.told.even.facts o o', ?_⟩
        unfold Kept.cut
        rw [kept_add]
        split
        · have high : largest (divide d f.2) ≤ H := Nat.le_trans (cut_light h1 (R.light.high f hf)) (by omega)
          rw [← Nat.add_assoc]; exact L.add G.stays prop high
        · exact ⟨Nat.le_trans L.few (by omega), L.high⟩)
    ⟨S₃, fun a ha => ⟨a, ha, implied_self _⟩, P₃.2⟩
  generalize hr : M92Joint.rounds (secondHalf n gs lim.toLimits lim.early) n gs lim.caps.inner w k = rest
  unfold M92Joint.rounds
  rw [hr, show (w.meter lim.caps.inner).solve fuel (start n ((secondHalf n gs lim.toLimits lim.early).facts a.held.st)) a.tables = _ from e₁, h₁]
  dsimp only
  rw [show M92Joint.visit n gs w u { held := a.held, tables := s', events := a.events } = _ from e₂]
  dsimp only
  rw [e₃]
  dsimp only
  rw [show M92Joint.sums (secondHalf n gs lim.toLimits lim.early) n gs lim.caps.inner w (secondHalf n gs lim.toLimits lim.early).dirs fuel₂ u a₂ = _ from e₄]
  dsimp only
  rw [show (secondHalf n gs lim.toLimits lim.early).facts a.held.st = (seen a.held.st).facts from rfl]
  generalize M63Joined.walk _ (Kept.cut (secondHalf n gs lim.toLimits lim.early) n gs lim.caps.inner w) (seen a.held.st).facts allow a₃ = x at S₄ o₄ L₄ ⊢
  refine ⟨x.1, fuel₃, x.2.1, left <|> x.2.2,
    ⟨.met ((E.quiet x.1.held.st).elim .archive fun s => .reply (.stopped s)), k + 1, fuel₃, x.2.1, left <|> x.2.2, a, x.1⟩, ⟨S₄.told, S₄.narrow, ?_, ?_, ?_, ?_⟩, by omega, S₄.covers,
    fun d hd B h => (caps d hd B h).over S₃.told S₄.told o₄, S₄.added.2, ?_⟩
  · exact M213Second.next_small (small_facts R.small_).1 S₄.told fun f hf => (S₄.facts f hf).elim (G.below f) id
  · have := S₄.count; omega
  · have := S₄.lines; omega
  · exact ⟨Nat.le_trans L₄.few (by omega), L₄.high⟩
  · by_cases same : x.1.held.st.added = a.held.st.added
    · rw [ite_eq_left same]; exact ite_eq_left (c := E.same x.1.held.st a.held.st = true) (decide_eq_true same)
    · rw [ite_eq_right same]; exact ite_eq_right (c := E.same x.1.held.st a.held.st = true) fun h => same (of_decide_eq_true h)

/-! ## The rounds after it -/

/-- The longest number of a table where the facts have sums below `2 ^ b`, in bits. -/
def long (n b : Nat) : Nat := 2 * (b * (n + 1)) + 1

/-- **The steps** of `k` more rounds with bounds, and to the contradiction. Each round adds a fact for each sum, and for each divisor. -/
def restSteps (n H : Nat) : (m g k : Nat) → Nat
  | m, _, 0 => choose (n + m) n - 1
  | m, g, k + 1 => one n m + restSteps n H (m + ((sumsOf n).length + g)) (g + g * half H) k

/-- **The room** for them, apart from the steps. -/
def Rest (n H : Nat) (lim : Limits) : (b m l g k : Nat) → Prop
  | b, _, _, _, 0 => long n b ≤ lim.caps.table ∧ long n b ≤ lim.caps.final
  | b, m, l, g, k + 1 => (long n b ≤ lim.caps.table ∧ long n b ≤ lim.caps.final) ∧ long n b ≤ lim.caps.rounds ∧ m + (sumsOf n).length ≤ lim.facts ∧ l + 2 * (sumsOf n).length ≤ lim.archive ∧
      Rest n H lim (b * (n + 1) + n) (m + ((sumsOf n).length + g)) (l + 2 * ((sumsOf n).length + g)) (g + g * half H) k

instance decideRest : ∀ k b m l g, Decidable (Rest n H lim b m l g k)
  | 0, _, _, _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | k + 1, b, m, l, g => have := decideRest k (b * (n + 1) + n) (m + ((sumsOf n).length + g)) (l + 2 * ((sumsOf n).length + g)) (g + g * half H); inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ Rest ..))

theorem Rest.ends : ∀ {k b m l g : Nat}, Rest n H lim b m l g k → long n b ≤ lim.caps.table ∧ long n b ≤ lim.caps.final
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, _, h => h.1

theorem rest_last (n H m g : Nat) : ∀ k, choose (n + m) n - 1 ≤ restSteps n H m g k
  | 0 => Nat.le_refl _
  | k + 1 => by unfold restSteps one; omega

theorem cost_none (ds : List Direction) : cost [] ds = ds.length :=
  congrArg List.length (List.filter_eq_self.mpr fun _ _ => rfl)

/-- **From where a round begins the search finds what the levels have**, by induction on them. -/
theorem levels_go (stays : lim.evict = false) (hH : 1 ≤ H) : ∀ (levels : List (List (Direction × Int))) {b m l g fuel k : Nat} {rows : List Row} {a : Kept M51Retire.State ν μ} (allow : Nat) (left : Option M63Joined.Left),
    Begun n b m l g H lim.caps.rounds gs a.held.st → (∀ y, tryPoint n gs y = none) → Levels n rows levels → Covers (seen a.held.st).facts rows → Rest n H lim b m l g levels.length →
    restSteps n H m g levels.length ≤ fuel → levels.length + 1 ≤ k →
    ∃ D h, (M92Joint.rounds (secondHalf n gs lim.toLimits lim.early) n gs lim.caps.inner w k fuel allow left a).told (secondHalf n gs lim.toLimits lim.early) lim.caps =
      .closed (.said (.replied (.excluded (n := n) (gs := gs) D h)))
  | [], b, m, l, g, fuel, k, rows, a, allow, left, R, no, c, C, room, steps, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have least : choose (n + m) n - 1 ≤ fuel := steps
    have fits := choose_mono n (Nat.add_le_add_left R.count n)
    have len : (seen a.held.st).facts.length = a.held.st.facts.length := List.length_map _
    rcases M222Steps.settle_decides R.told (Nat.le_succ_of_pred_le (Nat.le_refl (choose (n + (seen a.held.st).facts.length) n - 1))) with ⟨_, _, _, -, against⟩ | ⟨_, _, -, free⟩
    · exact last_round R.told R.narrow R.small_ room.ends.1 room.ends.2 (by omega) against k allow left
    · exact absurd (C.against c) free
  | caps :: levels, b, m, l, g, fuel, k, rows, a, allow, left, R, no, c, C, room, steps, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have least := rest_last n H m g (levels.length + 1)
    have steps : restSteps n H m g (levels.length + 1) ≤ fuel := steps
    have fits := choose_mono n (Nat.add_le_add_left R.count n)
    have len : (seen a.held.st).facts.length = a.held.st.facts.length := List.length_map _
    -- It may end at once, whatever the levels say.
    rcases M222Steps.settle_decides R.told (Nat.le_succ_of_pred_le (Nat.le_refl (choose (n + (seen a.held.st).facts.length) n - 1))) with ⟨_, _, _, -, against⟩ | ⟨_, _, -, free⟩
    · exact last_round R.told R.narrow R.small_ room.ends.1 room.ends.2 (by omega) against k allow left
    obtain ⟨⟨hT, -⟩, hR, hF, hA, room⟩ := room
    have steps : one n m + restSteps n H (m + ((sumsOf n).length + g)) (g + g * half H) levels.length ≤ fuel := steps
    rw [List.length_cons] at hk
    have G : Ground n b gs lim.toLimits lim.caps.inner [] (seen a.held.st) := ⟨R.told, R.small_, hT, hR, stays, no, nofun⟩
    have few : divisorsOf ((seen a.held.st).facts.map (·.2)) ≤ g := R.light.few
    obtain ⟨x, fuel', allow', left', fin, R', f', o, capped, same, e⟩ := round_go (w := w) (idle := fun _ _ => false) (c₀ := g) (g₀ := g * half H) R G hH (fun _ _ _ h => nomatch h)
      (Nat.le_trans (news_le (c := 1) fun _ _ _ _ => Nat.le_refl 1) (by omega))
      (Nat.le_trans (news_le (c := half H) fun r hr d hd => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
        exact Nat.sub_le_sub_right (cut_light hd (R.light.high f hf)) 1) (Nat.mul_le_mul_right _ few))
      free (by rw [cost_none]; exact hF) (by rw [cost_none]; exact hA) (fuel := fuel) (by omega) k allow left
    rw [cost_none] at R'
    have wide := R'.told.even.facts
    have C' : Covers (seen x.held.st).facts rows := fun r hr => by
      obtain ⟨f, hf, h1, h2⟩ := C r hr
      obtain ⟨f', hf', i⟩ := o f hf
      have w₁ := R.told.even.facts f hf
      have w₂ := wide f' hf'
      exact ⟨f', hf', (h1.trans w₁).trans w₂.symm, implied_trans (n := n) (a := (.row 0, r)) (h1.trans w₁) w₁ w₂ h2 i⟩
    have C' := level C' wide fun p hp => capped p.1 (c.1 p hp).1 p.2 (under C (c.1 p hp).2)
    rw [e]
    by_cases s : x.held.st.added = a.held.st.added
    · -- Nothing is new: then these facts have all levels, and the round would have ended at its start.
      refine absurd (Levels.closed R.told.even.facts (fun d hd B h => ?_) (caps :: levels) c C) free
      obtain ⟨f, hf, i⟩ := capped d hd B h
      exact ⟨f, same s ▸ hf, i⟩
    · rw [ite_eq_right s]
      exact levels_go stays hH levels allow' left' R' no c.2 C' room (by omega) (by omega)

end Round

/-! ## The request -/

/-- The divisions that a guard or a limit of the first level has already. -/
def idleBy (n : Nat) (rows : List Row) (caps : List (Direction × Int)) (r : Row) (d : Nat) : Bool := (rows ++ capRows n caps).any (implied (divide d r) ·)

/-- The facts and the divisors that the divisions of the guards add. -/
def cutsOf (n : Nat) (rows : List Row) (caps : List (Direction × Int)) : Nat := news (idleBy n rows caps) (fun _ _ => 1) rows

def moreOf (n : Nat) (rows : List Row) (caps : List (Direction × Int)) : Nat := news (idleBy n rows caps) (fun r d => largest (divide d r) - 1) rows

/-- The facts that the first round adds at most. -/
def firstOf (n : Nat) (rows : List Row) (caps : List (Direction × Int)) (spared : List Direction) : Nat := cost spared (sumsOf n) + cutsOf n rows caps

/-- **The steps of the second half**, for the first level and `k` further ones. -/
def stepsOf (n H : Nat) (rows : List Row) (caps : List (Direction × Int)) (spared : List Direction) (k : Nat) : Nat :=
  one n rows.length + restSteps n H (rows.length + firstOf n rows caps spared) (divisorsOf rows + moreOf n rows caps) k

/-- **What is asked of a request and the limits**, all but the steps, for the first level with the limits `caps` and `k` further ones. `k = 1` is one round more than step M222 has. -/
structure Twice (n : Nat) (gs : List Con) (lim : Limits) (b : Nat) (caps : List (Direction × Int)) (spared : List Direction) (k : Nat) : Prop where
  two : 2 ≤ b
  /-- Each row has a coefficient for each unknown, and small numbers. -/
  rows : ∀ g ∈ gs, g.cs.length = n ∧ M95Reach.total (g.cs, g.k) < 2 ^ b
  /-- **Size**, in the first round. -/
  size : long n b ≤ lim.caps.table ∧ long n b ≤ lim.caps.final ∧ long n b ≤ lim.caps.rounds
  /-- **Facts and lines**, in the first round. -/
  facts : gs.length + cost spared (sumsOf n) ≤ lim.facts
  archive : 2 * cost spared (sumsOf n) ≤ lim.archive
  /-- **The later rounds.** -/
  rest : Rest n (top gs) lim (b * (n + 1) + n) (gs.length + firstOf n (rowsOf gs) caps spared) (2 * firstOf n (rowsOf gs) caps spared) (divisorsOf (rowsOf gs) + moreOf n (rowsOf gs) caps) k
  /-- **No fact is pushed out** to make room. One that a new fact implies may go. -/
  stays : lim.evict = false
  rounds : k + 2 ≤ lim.rounds

instance {lim : Limits} {caps : List (Direction × Int)} {spared : List Direction} {k : Nat} : Decidable (Twice n gs lim b caps spared k) :=
  decidable_of_iff (2 ≤ b ∧ (∀ g ∈ gs, g.cs.length = n ∧ M95Reach.total (g.cs, g.k) < 2 ^ b) ∧ (long n b ≤ lim.caps.table ∧ long n b ≤ lim.caps.final ∧ long n b ≤ lim.caps.rounds) ∧
      gs.length + cost spared (sumsOf n) ≤ lim.facts ∧ 2 * cost spared (sumsOf n) ≤ lim.archive ∧
      Rest n (top gs) lim (b * (n + 1) + n) (gs.length + firstOf n (rowsOf gs) caps spared) (2 * firstOf n (rowsOf gs) caps spared) (divisorsOf (rowsOf gs) + moreOf n (rowsOf gs) caps) k ∧
      lim.evict = false ∧ k + 2 ≤ lim.rounds)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

variable {lim : Limits} {caps : List (Direction × Int)} {spared : List Direction} {levels : List (List (Direction × Int))}

/-- **The second half says no**, if it gets the steps. Nothing is said of the first half. -/
theorem Twice.later (T : Twice n gs lim b caps spared levels.length) (c : Levels n (rowsOf gs) (caps :: levels)) (sp : ∀ d ∈ spared, Spared n (rowsOf gs) d) {w : Notes ν μ} (fuel allow : Nat)
    (steps : stepsOf n (top gs) (rowsOf gs) caps spared levels.length ≤ fuel) (s : ν) (e : μ) :
    ∃ D h, (M92Joint.rounds (secondHalf n gs lim.toLimits lim.early) n gs lim.caps.inner w lim.rounds fuel allow none ⟨{ st := M51Retire.initial gs }, s, e⟩).told
      (secondHalf n gs lim.toLimits lim.early) lim.caps = .closed (.said (.replied (.excluded (n := n) (gs := gs) D h))) := by
  let a : Kept M51Retire.State ν μ := ⟨{ st := M51Retire.initial gs }, s, e⟩
  have init : seen a.held.st = M46Allow.initial gs := seen_initial gs
  have wide : ∀ g ∈ gs, g.cs.length = n := fun g hg => (T.rows g hg).1
  have rows : (seen a.held.st).facts.map (·.2) = rowsOf gs := by rw [init]; exact M196Round.initial_rows gs
  have lenR : (rowsOf gs).length = gs.length := List.length_map _
  have len : a.held.st.facts.length = gs.length := by rw [← M196Round.initial_length gs, ← init]; exact (List.length_map _).symm
  have R : Begun n b gs.length 0 (divisorsOf (rowsOf gs)) (top gs) lim.caps.rounds gs a.held.st :=
    ⟨init ▸ M97Rounds.initial_told wide, Narrow.nil, init ▸ M196Round.small_rows.mpr ⟨T.two, T.rows⟩, Nat.le_of_eq len, Nat.le_refl _,
      ⟨by unfold weight; rw [rows]; exact Nat.le_refl _, fun f hf => le_top f.2 (rows ▸ List.mem_map_of_mem hf)⟩⟩
  have no := c.none wide
  have G : Ground n b gs lim.toLimits lim.caps.inner spared (seen a.held.st) := ⟨R.told, R.small_, T.size.1, T.size.2.2, T.stays, no, rows.symm ▸ sp⟩
  obtain ⟨k, hk⟩ : ∃ k, lim.rounds = k + 1 := ⟨lim.rounds - 1, by have := T.rounds; omega⟩
  have enough := T.rounds
  rw [hk]
  unfold stepsOf at steps
  rw [lenR] at steps
  rcases M222Steps.settle_decides R.told (Nat.le_succ_of_pred_le (Nat.le_refl (choose (n + (seen a.held.st).facts.length) n - 1))) with ⟨_, _, _, -, against⟩ | ⟨_, _, -, free⟩
  · exact last_round (a := a) R.told R.narrow R.small_ T.size.1 T.size.2.1 (by rw [len]; unfold one at steps; omega) against _ _ _
  have C : Covers (seen a.held.st).facts (rowsOf gs) := fun r hr => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (rows.symm ▸ hr); exact ⟨f, hf, rfl, implied_self _⟩
  have idle : Idle n ((seen a.held.st).facts.map (·.2)) (idleBy n (rowsOf gs) caps) := by
    rw [rows]
    intro r _ d h
    obtain ⟨q, hq, i⟩ := List.any_eq_true.mp h
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq; exact ⟨_, wide g hg, i, .inl (List.mem_map_of_mem hg)⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact ⟨_, capRow_length .., i, .inr ⟨p.1, (c.1 p hp).1, p.2, (c.1 p hp).2, rfl⟩⟩
  obtain ⟨x, fuel', allow', left', fin, R', f', o, capped, same, e⟩ := round_go (w := w) (idle := idleBy n (rowsOf gs) caps) (c₀ := cutsOf n (rowsOf gs) caps) (g₀ := moreOf n (rowsOf gs) caps) R G (top_pos gs)
    idle (by rw [rows]; exact Nat.le_refl _) (by rw [rows]; exact Nat.le_refl _) free T.facts (by rw [Nat.zero_add]; exact T.archive) (fuel := fuel) (by omega) k allow none
  rw [Nat.zero_add] at R'
  have wide' := R'.told.even.facts
  have C' : Covers (seen x.held.st).facts (rowsOf gs) := fun r hr => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (rows.symm ▸ hr)
    obtain ⟨f', hf', i⟩ := o f hf
    exact ⟨f', hf', (R.told.even.facts f hf).trans (wide' f' hf').symm, i⟩
  have C' := level C' wide' fun p hp => capped p.1 (c.1 p hp).1 p.2 (rows.symm ▸ (c.1 p hp).2)
  rw [e]
  by_cases s : x.held.st.added = a.held.st.added
  · refine absurd (Levels.closed R.told.even.facts (fun d hd B h => ?_) (caps :: levels) c C) free
    obtain ⟨f, hf, i⟩ := capped d hd B h
    exact ⟨f, same s ▸ hf, i⟩
  · rw [ite_eq_right s]
    exact levels_go T.stays (top_pos gs) levels allow' left' R' no c.2 C' T.rest (by unfold firstOf at *; omega) (by omega)

/-! ## The command -/

/-- **The finder says no**, if the first half leaves the steps. That one may have an answer itself, and then it is the same one. -/
theorem Twice.run (T : Twice n gs lim b caps spared levels.length) (c : Levels n (rowsOf gs) (caps :: levels)) (sp : ∀ d ∈ spared, Spared n (rowsOf gs) d)
    (steps : stepsOf n (top gs) (rowsOf gs) caps spared levels.length ≤ handed n gs lim) : ∃ D, (M144Stops.look n gs lim ()).1 = .no D := by
  have point := c.none fun g hg => (T.rows g hg).1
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
    obtain ⟨D, h', e⟩ := T.later (w := Notes.none) c sp _ (lim.second.getD a.ending.divisors) steps a.ending.last.tables a.ending.last.events
    refine ⟨M108Support.trim D, ?_⟩
    unfold M144Stops.foundOf M92Joint.two M92Joint.laterPart
    dsimp only
    rw [e]
    cases a.told.halt <;> rfl

/-- **`#logic_neg_find`'s search says no, and the check accepts its evidence for the guards as they were written** (step M205), wherever the divided guards have a contradiction after these levels of limits. -/
theorem Twice.accepted (T : Twice n (gs.map M174Divide.tight) lim b caps spared levels.length) (c : Levels n (rowsOf (gs.map M174Divide.tight)) (caps :: levels)) (sp : ∀ d ∈ spared, Spared n (rowsOf (gs.map M174Divide.tight)) d)
    (steps : stepsOf n (top (gs.map M174Divide.tight)) (rowsOf (gs.map M174Divide.tight)) caps spared levels.length ≤ handed n (gs.map M174Divide.tight) lim) :
    ∃ D, (M182Retry.look n gs lim ()).1 = .no D ∧ M23Round.check n gs D = none := by
  obtain ⟨D, h⟩ := T.run c sp steps
  have look : ∃ D, (M174Divide.look n gs lim ()).1 = .no D := by
    unfold M174Divide.look
    generalize M144Stops.look n (gs.map M174Divide.tight) lim () = r at h ⊢
    obtain ⟨f, bs⟩ := r
    cases (h : f = .no D)
    exact ⟨_, rfl⟩
  obtain ⟨D, e⟩ := look
  have e : (M182Retry.look n gs lim ()).1 = .no D := by rw [M182Retry.look_keeps (fun why h => by rw [e] at h; cases h)]; exact e
  have := M205Lift.command_accepted n gs lim
  rw [e] at this
  exact ⟨D, e, this⟩

/-! ## Where the command's limits end it -/

/-- **A third level is beyond the command's limits**, for any request with two or more unknowns: its bound for the numbers in the sums of that round is at least 157 bits, and a round may have `128`. -/
theorem no_third (h : lim.caps.rounds ≤ 128) (hn : 2 ≤ n) {k : Nat} (hk : 2 ≤ k) : ¬ Twice n gs lim b caps spared k := fun T => by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  have this : 2 * (((b * (n + 1) + n) * (n + 1) + n) * (n + 1)) + 1 ≤ lim.caps.rounds := T.rest.2.2.2.2.2.1
  have h1 : 2 * 3 ≤ b * (n + 1) := Nat.mul_le_mul T.two (Nat.succ_le_succ hn)
  have h2 : 8 * 3 ≤ (b * (n + 1) + n) * (n + 1) := Nat.mul_le_mul (by omega) (Nat.succ_le_succ hn)
  have h3 : 26 * 3 ≤ ((b * (n + 1) + n) * (n + 1) + n) * (n + 1) := Nat.mul_le_mul (by omega) (Nat.succ_le_succ hn)
  omega

end Cleap.Bridge.M231Rounds
