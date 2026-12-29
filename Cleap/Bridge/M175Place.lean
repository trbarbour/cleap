import Cleap.Bridge.M175Cut

/-!
# Cleap.Bridge.M175Place: when a division is certainly tried, and when it certainly finds a place (step M175)

doc/TASK-LEAN-AFTER-1314.md M175; doc/reports/REPORT-M175.md. At the end of a round each fact is divided by 2, 3 and so on up to its largest coefficient, one fact after another. Two budgets can run out before a division that an answer needs.

* **Trials** (`tries`): 1,000 divisions, for all rounds and both halves. Every earlier division uses one, also a refused one.
* **Places** (`takes`): 60 facts. Only an earlier division whose numbers are short enough and that says something new takes one.
* `Fits`: both are enough. It is a test on the facts of the round. `walk_admits`: **then the division, or a fact that implies it, is there when the round ends.**

What follows for the next round is in `Cleap/Bridge/M175Round.lean`. **Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M175Place

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (implied start tryPoint Tab)
open Cleap.Bridge.M46Allow (cut largest)
open Cleap.Bridge.M63Joined (walk divisors Left)
open Cleap.Bridge.M80Search (Over implied_self implied_trans)
open Cleap.Bridge.M83Sums (Engine cutBits)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M97Facts (Told say say_more)
open Cleap.Bridge.M162Corner (Against)
open Cleap.Bridge.M162Found (plain)
open Cleap.Bridge.M175Cut

/-! ## The two budgets -/

/-- One division for each number from 2 to the largest coefficient. -/
def tries (facts : List (Src × Row)) : Nat := (facts.map fun x => largest x.2 - 1).sum

/-- Whether the division of `r` by `d` can take a place: its sum is short enough, and no fact of `now` implies the result. -/
def counts (bits : Nat) (now : List (Src × Row)) (r : Row) (d : Nat) : Bool := decide (cutBits r ≤ bits) && !now.any (implied (divide d r) ·.2)

/-- The places that the divisions of `r` from `d` on can take, `todo` of them. -/
def takesFrom (bits : Nat) (now : List (Src × Row)) (r : Row) : (todo d : Nat) → Nat
  | 0, _ => 0
  | todo + 1, d => (if counts bits now r d then 1 else 0) + takesFrom bits now r todo (d + 1)

def takes (bits : Nat) (now facts : List (Src × Row)) : Nat := (facts.map fun x => takesFrom bits now x.2 (largest x.2 - 1) 2).sum

/-- **The two budgets are enough for one division**: of the fact after `pre`, by `d`. `now` are the facts when the divisions begin. -/
structure Fits (bits allow free : Nat) (now pre : List (Src × Row)) (r : Row) (d : Nat) : Prop where
  least : 2 ≤ d
  most : d ≤ largest r
  short : cutBits r ≤ bits
  tried : tries pre + (d - 2) < allow
  placed : takes bits now pre + takesFrom bits now r (d - 2) 2 < free

/-- The test. The trials come before the places, so it never looks at more divisions than are allowed, however long the numbers are. -/
def fits (bits allow free : Nat) (now pre : List (Src × Row)) (r : Row) (d : Nat) : Bool :=
  decide (2 ≤ d) && (decide (d ≤ largest r) && (decide (cutBits r ≤ bits) && (decide (tries pre + (d - 2) < allow) && decide (takes bits now pre + takesFrom bits now r (d - 2) 2 < free))))

theorem fits_iff {bits allow free : Nat} {now pre : List (Src × Row)} {r : Row} {d : Nat} : fits bits allow free now pre r d = true ↔ Fits bits allow free now pre r d := by
  unfold fits
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-! ## The divisions of a round -/

section Walk

variable {σ ν μ : Type} {n : Nat} {gs : List Con} {E : Engine σ} {I : σ → Prop} {free tick : σ → Nat} (S : Shelf n gs E I free tick) {c : Inner} {w : Notes ν μ}

/-- What stays true from a state of the round on. -/
structure After (E : Engine σ) (I : σ → Prop) (tick : σ → Nat) (b b' : Kept σ ν μ) : Prop where
  holds : I b'.held.st
  over : Over (E.facts b.held.st) (E.facts b'.held.st)
  longer : ∃ xs, E.lines b'.held.st = E.lines b.held.st ++ xs
  /-- Nothing is new, or the counter of new facts went up. -/
  count : (tick b'.held.st = tick b.held.st ∧ E.facts b'.held.st = E.facts b.held.st) ∨ tick b.held.st < tick b'.held.st

theorem cut_held (b : Kept σ ν μ) (s : Src) (r : Row) (d : Nat) (hs : say n gs (E.lines b.held.st) s = .ok r) :
    (Kept.cut E n gs c w b (cut s r d)).held.st = if cutBits r ≤ c.rounds then E.add b.held.st (.cut d) (cut s r d).1 (fun _ => d) else b.held.st := by
  unfold Kept.cut
  rw [add_held]
  unfold M83Sums.gated
  dsimp only
  have e : M83Sums.estimate n gs (E.lines b.held.st) (.cut (cut s r d).2) (cut s r d).1 = cutBits r := by
    show (match M23Round.find n gs (E.lines b.held.st) (E.lines b.held.st).length s with | .ok r => cutBits r | .error _ => 0) = _
    rw [show M23Round.find n gs (E.lines b.held.st) (E.lines b.held.st).length s = .ok r from hs]
  rw [e]
  split <;> rfl

theorem refl {b : Kept σ ν μ} (h : I b.held.st) : After E I tick b b := ⟨h, fun x hx => ⟨x, hx, implied_self _⟩, ⟨[], (List.append_nil _).symm⟩, .inl ⟨rfl, rfl⟩⟩

include S

theorem trans {a b b' : Kept σ ν μ} (ha : I a.held.st) (h1 : After E I tick a b) (h2 : After E I tick b b') : After E I tick a b' where
  holds := h2.holds
  over := M80Search.over_trans (n := n) (S.safe.told _ ha).even.facts (S.safe.told _ h1.holds).even.facts (S.safe.told _ h2.holds).even.facts h1.over h2.over
  longer := by obtain ⟨xs, e1⟩ := h1.longer; obtain ⟨ys, e2⟩ := h2.longer; exact ⟨xs ++ ys, by rw [e2, e1, List.append_assoc]⟩
  count := by
    rcases h1.count with ⟨a1, a2⟩ | a1 <;> rcases h2.count with ⟨b1, b2⟩ | b1
    · exact .inl ⟨b1.trans a1, b2.trans a2⟩
    · exact .inr (a1 ▸ b1)
    · exact .inr (b1.symm ▸ a1)
    · exact .inr (Nat.lt_trans a1 b1)

/-- A sum of the rounds, made or refused. -/
theorem add_after (b : Kept σ ν μ) (p : M83Sums.Place) (ps : List (Int × Src)) (d : Row → Nat) (h : I b.held.st) :
    After E I tick b (b.add E n gs c w p ps d) ∧ free b.held.st ≤ free (b.add E n gs c w p ps d).held.st + 1 := by
  have e := add_held (E := E) (n := n) (gs := gs) (c := c) (w := w) b p ps d
  have key : ∀ x : M83Sums.Held σ, (b.add E n gs c w p ps d).held = x → (x.st = b.held.st ∨ x.st = E.add b.held.st p ps d) →
      After E I tick b (b.add E n gs c w p ps d) ∧ free b.held.st ≤ free (b.add E n gs c w p ps d).held.st + 1 := by
    intro x e hx
    rcases hx with hx | hx
    · have e : (b.add E n gs c w p ps d).held.st = b.held.st := e ▸ hx
      exact ⟨⟨e ▸ h, fun x hx => ⟨x, e.symm ▸ hx, implied_self _⟩, ⟨[], by rw [e, List.append_nil]⟩, .inl (by rw [e]; exact ⟨rfl, rfl⟩)⟩, by rw [e]; exact Nat.le_succ _⟩
    · have e : (b.add E n gs c w p ps d).held.st = E.add b.held.st p ps d := e ▸ hx
      refine ⟨⟨e ▸ S.safe.add _ _ _ _ h, e.symm ▸ S.over _ _ _ _, e.symm ▸ S.longer _ _ _ _ h, ?_⟩, by rw [e]; exact S.less _ _ _ _ h⟩
      rw [e]
      exact (S.step b.held.st p ps d).imp id fun h => by rw [h]; exact Nat.lt_succ_self _
  refine key _ e ?_
  unfold M83Sums.gated
  dsimp only
  split
  · exact .inr rfl
  · exact .inl rfl

variable {now : List (Src × Row)}

/-- One division: what it can take. -/
theorem cut_free {b : Kept σ ν μ} (h : I b.held.st) (hw : ∀ x ∈ now, x.2.1.length = n) (ho : Over now (E.facts b.held.st)) {s : Src} {r : Row} (hs : say n gs (E.lines b.held.st) s = .ok r) {d : Nat} (hd : 2 ≤ d) :
    free b.held.st ≤ free (Kept.cut E n gs c w b (cut s r d)).held.st + if counts c.rounds now r d then 1 else 0 := by
  rw [cut_held b s r d hs]
  by_cases h1 : cutBits r ≤ c.rounds
  · rw [ite_eq_left h1]
    unfold counts
    rw [decide_eq_true h1, Bool.true_and]
    by_cases h2 : now.any (implied (divide d r) ·.2) = true
    · rw [h2]
      obtain ⟨x, hx, i⟩ := any_iff.mp h2
      obtain ⟨x', hx', i'⟩ := ho x hx
      refine S.still _ _ _ _ h hd hs ⟨x', hx', ?_⟩
      exact implied_trans (n := n) (a := (.row 0, divide d r)) (by show (r.1.map _).length = n; rw [List.length_map]; exact M97Facts.say_even (S.safe.told _ h).even hs) (hw x hx)
        ((S.safe.told _ h).even.facts x' hx') i i'
    · rw [(Bool.not_eq_true _).mp h2]; exact S.less _ _ _ _ h
  · rw [ite_eq_right h1]; exact Nat.le_add_right ..

/-- **All divisions of one fact.** -/
theorem divisors_all {s : Src} {r : Row} (hw : ∀ x ∈ now, x.2.1.length = n) : ∀ (todo allow d : Nat) (b : Kept σ ν μ), 2 ≤ d → I b.held.st → Over now (E.facts b.held.st) → say n gs (E.lines b.held.st) s = .ok r →
    todo ≤ allow → takesFrom c.rounds now r todo d < free b.held.st →
    ∃ b', divisors (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) s r allow todo d b = (b', allow - todo, none) ∧ After E I tick b b' ∧ free b.held.st ≤ free b'.held.st + takesFrom c.rounds now r todo d
  | 0, allow, _, b, _, h, _, _, _, _ => ⟨b, by unfold divisors; rfl, refl h, Nat.le_add_right ..⟩
  | todo + 1, 0, _, _, _, _, _, _, ha, _ => absurd ha (Nat.not_succ_le_zero _)
  | todo + 1, allow + 1, d, b, hd, h, ho, hs, ha, hf => by
    have hf : (if counts c.rounds now r d then 1 else 0) + takesFrom c.rounds now r todo (d + 1) < free b.held.st := hf
    have h1 : After E I tick b (Kept.cut E n gs c w b (cut s r d)) := (add_after S b _ _ _ h).1
    have h2 := cut_free (c := c) (w := w) S h hw ho hs hd
    obtain ⟨xs, hx⟩ := h1.longer
    have ho' : Over now (E.facts (Kept.cut E n gs c w b (cut s r d)).held.st) :=
      M80Search.over_trans (n := n) hw (S.safe.told _ h).even.facts (S.safe.told _ h1.holds).even.facts ho h1.over
    obtain ⟨b', e, h3, h4⟩ := divisors_all hw todo allow (d + 1) _ (Nat.le_succ_of_le hd) h1.holds ho' (by rw [hx]; exact say_more hs xs) (Nat.le_of_succ_le_succ ha) (by omega)
    refine ⟨b', ?_, trans S h h1 h3, ?_⟩
    · unfold divisors
      rw [ite_eq_right (by rw [S.busy _ (by omega)]; exact Bool.false_ne_true), e, Nat.succ_sub_succ]
    · show _ ≤ _ + ((if counts c.rounds now r d then 1 else 0) + takesFrom c.rounds now r todo (d + 1)); omega

/-- The rest of a fact's divisions, and of the walk, forgets nothing. -/
theorem divisors_after {s : Src} {r : Row} (allow todo d : Nat) (b : Kept σ ν μ) (h : I b.held.st) :
    After E I tick b (divisors (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) s r allow todo d b).1 :=
  M63Joined.divisors_keeps (P := After E I tick b) (fun b' _ h' => trans S h h' (add_after S b' _ _ _ h'.holds).1) s r allow todo d b (refl h)

theorem walk_after (facts : List (Src × Row)) (allow : Nat) (b : Kept σ ν μ) (h : I b.held.st) :
    After E I tick b (walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) facts allow b).1 :=
  M63Joined.walk_keeps (P := After E I tick b) (fun b' _ h' => trans S h h' (add_after S b' _ _ _ h'.holds).1) facts allow b (refl h)

/-- **One division of a fact**, if both budgets reach it. -/
theorem divisors_admit {s : Src} {r : Row} (hw : ∀ x ∈ now, x.2.1.length = n) (hb : cutBits r ≤ c.rounds) : ∀ (k todo allow d : Nat) (b : Kept σ ν μ), 2 ≤ d → I b.held.st → Over now (E.facts b.held.st) →
    say n gs (E.lines b.held.st) s = .ok r → k < todo → k < allow → takesFrom c.rounds now r k d < free b.held.st →
    ∃ x ∈ E.facts (divisors (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) s r allow todo d b).1.held.st, implied (divide (d + k) r) x.2 = true
  | _, 0, _, _, _, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | _, _ + 1, 0, _, _, _, _, _, _, _, ha, _ => absurd ha (Nat.not_lt_zero _)
  | k, todo + 1, allow + 1, d, b, hd, h, ho, hs, hk, ha, hf => by
    have h1 : After E I tick b (Kept.cut E n gs c w b (cut s r d)) := (add_after S b _ _ _ h).1
    unfold divisors
    rw [ite_eq_right (by rw [S.busy _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hf)]; exact Bool.false_ne_true)]
    cases k with
    | zero =>
      have : ∃ x ∈ E.facts (Kept.cut E n gs c w b (cut s r d)).held.st, implied (divide d r) x.2 = true := by
        rw [cut_held b s r d hs, ite_eq_left hb]
        exact S.admit _ _ _ _ h hd hs (Nat.lt_of_le_of_lt (Nat.zero_le _) hf)
      obtain ⟨x, hx, i⟩ := this
      have h2 := divisors_after (c := c) (w := w) S (s := s) (r := r) allow todo (d + 1) _ h1.holds
      obtain ⟨x', hx', i'⟩ := h2.over x hx
      refine ⟨x', hx', implied_trans (n := n) (a := (.row 0, divide d r)) ?_ ((S.safe.told _ h1.holds).even.facts x hx) ((S.safe.told _ h2.holds).even.facts x' hx') i i'⟩
      show (r.1.map _).length = n; rw [List.length_map]; exact M97Facts.say_even (S.safe.told _ h).even hs
    | succ k =>
      have hf : (if counts c.rounds now r d then 1 else 0) + takesFrom c.rounds now r k (d + 1) < free b.held.st := hf
      have h2 := cut_free (c := c) (w := w) S h hw ho hs hd
      obtain ⟨xs, hx⟩ := h1.longer
      have ho' : Over now (E.facts (Kept.cut E n gs c w b (cut s r d)).held.st) :=
        M80Search.over_trans (n := n) hw (S.safe.told _ h).even.facts (S.safe.told _ h1.holds).even.facts ho h1.over
      have := divisors_admit hw hb k todo allow (d + 1) _ (Nat.le_succ_of_le hd) h1.holds ho' (by rw [hx]; exact say_more hs xs) (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ ha) (by omega)
      rw [show d + (k + 1) = d + 1 + k by omega]; exact this

/-- **A division that both budgets reach is there when the round ends**, or a fact that implies it. `b` is the state when the divisions begin. -/
theorem walk_admits {s : Src} {r : Row} {d : Nat} {post : List (Src × Row)} : ∀ (pre : List (Src × Row)) (allow : Nat) (b : Kept σ ν μ), I b.held.st → (∀ x ∈ now, x.2.1.length = n) → Over now (E.facts b.held.st) →
    (∀ x ∈ pre ++ (s, r) :: post, say n gs (E.lines b.held.st) x.1 = .ok x.2) → Fits c.rounds allow (free b.held.st) now pre r d →
    ∃ x ∈ E.facts (walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) (pre ++ (s, r) :: post) allow b).1.held.st, implied (divide d r) x.2 = true
  | [], allow, b, h, hw, ho, hs, f => by
    have hs1 := hs (s, r) (.head _)
    have f3 := f.placed
    have := divisors_admit (c := c) (w := w) S hw f.short (d - 2) (largest r - 1) allow 2 b (Nat.le_refl 2) h ho hs1 (by have := f.least; have := f.most; omega)
      (by have := f.tried; rw [show tries [] = 0 from rfl] at this; omega) (by rw [show takes c.rounds now [] = 0 from rfl] at f3; omega)
    rw [show 2 + (d - 2) = d by have := f.least; omega] at this
    rw [List.nil_append]
    unfold walk
    have hd := divisors_after (c := c) (w := w) S (s := s) (r := r) allow (largest r - 1) 2 b h
    generalize divisors (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) s r allow (largest r - 1) 2 b = x at this hd
    obtain ⟨b', l, m⟩ := x
    cases m with
    | some => exact this
    | none =>
      obtain ⟨x, hx, i⟩ := this
      have h2 := walk_after (c := c) (w := w) S post l b' hd.holds
      obtain ⟨x', hx', i'⟩ := h2.over x hx
      refine ⟨x', hx', implied_trans (n := n) (a := (.row 0, divide d r)) ?_ ((S.safe.told _ hd.holds).even.facts x hx) ((S.safe.told _ h2.holds).even.facts x' hx') i i'⟩
      show (r.1.map _).length = n; rw [List.length_map]; exact M97Facts.say_even (S.safe.told _ h).even hs1
  | (s', r') :: pre, allow, b, h, hw, ho, hs, f => by
    have f1 : largest r' - 1 + tries pre + (d - 2) < allow := by have := f.tried; rwa [show tries ((s', r') :: pre) = largest r' - 1 + tries pre from List.sum_cons] at this
    have f2 : takesFrom c.rounds now r' (largest r' - 1) 2 + takes c.rounds now pre + takesFrom c.rounds now r (d - 2) 2 < free b.held.st := by
      have := f.placed; rwa [show takes c.rounds now ((s', r') :: pre) = takesFrom c.rounds now r' (largest r' - 1) 2 + takes c.rounds now pre from List.sum_cons] at this
    obtain ⟨b', e, h1, h2⟩ := divisors_all (c := c) (w := w) S (s := s') (r := r') hw (largest r' - 1) allow 2 b (Nat.le_refl 2) h ho (hs (s', r') (.head _)) (by omega) (by omega)
    obtain ⟨xs, hx⟩ := h1.longer
    rw [List.cons_append]
    unfold walk
    rw [e]
    exact walk_admits pre _ b' h1.holds hw (M80Search.over_trans (n := n) hw (S.safe.told _ h).even.facts (S.safe.told _ h1.holds).even.facts ho h1.over)
      (fun x hm => by rw [hx]; exact say_more (hs x (.tail _ hm)) xs) ⟨f.least, f.most, f.short, by omega, by omega⟩

end Walk

end Cleap.Bridge.M175Place
