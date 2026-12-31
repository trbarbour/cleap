import Cleap.Bridge.M161Last
import Cleap.Bridge.M182Retry

/-!
# Cleap.Bridge.M210Same: when longer sums and another order can't help the second search (step M210)

doc/TASK-LEAN-AFTER-1570.md M210; doc/reports/REPORT-M210.md. After a missed division the search for a change of an input makes a small second search (`M182Retry.look`). It differs from the first one in four ways: longer sums in the rounds, easy facts first, the guards as they were written,
and smaller counts of steps, divisions and facts. Here is a test on the guards and on what stopped the first search, after which the first three make no difference.

* `walk_dividable`: facts that no divisor is tried on don't matter to a pass of divisions. `walk_leaves`: a pass that wants more divisions than are allowed leaves one out, and then none is allowed any more or the search has stopped trying them.
* `over_same`: **from then on the order of the facts doesn't matter**, in any later round. `rounds_same`: so the order has to be compared on the guards alone.
* `find_same`: the finder with the order is the finder without it, with the same reply, limits, steps and notes.
* `quiet`: the test. `quiet_only`: **after a first search without an answer that passes it, the second search with the first one's counts has no answer either.**

**It does not say that the second search has none**: with its smaller counts it can find what a larger search misses (`Cleap/Tests/M210Tests.lean`, `fewer_finds`). So the test is no reason to skip it.

**Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M210Same

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M41Pair (Direction)
open Cleap.Bridge.M63Joined (walk Left divisors)
open Cleap.Bridge.M46Allow (largest Cut cut)
open Cleap.Bridge.M83Sums (Engine Place)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M175Order (Order firstBy laterBy findBy runBy firstOf)
open Cleap.Bridge.M175Round (arrive roundsBy rounds_arrive)

/-! ## One pass over the facts -/

/-- A row that some divisor of the search is tried on. -/
def dividable (r : Row) : Bool := decide (2 ≤ largest r)

/-- The divisions that one pass over these facts wants to try. -/
def trials (fs : List (Src × Row)) : Nat := (fs.map fun f => largest f.2 - 1).sum

section Pass

variable {σ : Type} {stop : σ → Bool} {f : σ → Cut → σ}

/-- **Facts without a divisor don't matter to a pass.** -/
theorem walk_dividable : ∀ (fs : List (Src × Row)) (allow : Nat) (st : σ), walk stop f (fs.filter (dividable ·.2)) allow st = walk stop f fs allow st
  | [], _, _ => rfl
  | (s, r) :: fs, allow, st => by
    rw [List.filter_cons]
    by_cases h : 2 ≤ largest r
    · rw [ite_eq_left (show dividable r = true from decide_eq_true h)]
      show (match divisors stop f s r allow (largest r - 1) 2 st with | (st, left, none) => _ | (st, left, some m) => _) = (match divisors stop f s r allow (largest r - 1) 2 st with | (st, left, none) => _ | (st, left, some m) => _)
      cases divisors stop f s r allow (largest r - 1) 2 st with | mk st x => cases x with | mk left m => cases m with
        | none => exact walk_dividable fs left st
        | some m => rfl
    · rw [ite_eq_right (show ¬ dividable r = true from fun e => h (of_decide_eq_true e)), walk_dividable fs allow st]
      show _ = (match divisors stop f s r allow (largest r - 1) 2 st with | (st, left, none) => _ | (st, left, some m) => _)
      rw [show largest r - 1 = 0 by omega]
      cases allow <;> rfl

theorem divisors_out (s : Src) (r : Row) : ∀ (todo allow d : Nat) (st : σ),
    match divisors stop f s r allow todo d st with
    | (_, left, none) => left + todo = allow
    | (st', left, some _) => left = 0 ∨ stop st' = true
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, _ => rfl
  | _ + 1, 0, _, _ => .inl rfl
  | todo + 1, allow + 1, d, st => by
    unfold divisors
    by_cases h : stop st = true
    · rw [ite_eq_left h]; exact .inr h
    · rw [ite_eq_right h]
      have := divisors_out s r todo allow (d + 1) (f st (cut s r d))
      revert this
      generalize divisors stop f s r allow todo (d + 1) (f st (cut s r d)) = x
      obtain ⟨st', left, m⟩ := x
      cases m with
      | none => intro h; show left + (todo + 1) = allow + 1; have h : left + todo = allow := h; omega
      | some => exact id

/-- **How a pass ends**: it has tried every divisor, or none is allowed any more, or the search has stopped trying them. -/
theorem walk_out : ∀ (fs : List (Src × Row)) (allow : Nat) (st : σ),
    match walk stop f fs allow st with
    | (_, left, none) => left + trials fs = allow
    | (st', left, some _) => left = 0 ∨ stop st' = true
  | [], _, _ => rfl
  | (s, r) :: fs, allow, st => by
    unfold walk
    have := divisors_out (stop := stop) (f := f) s r (largest r - 1) allow 2 st
    revert this
    generalize divisors stop f s r allow (largest r - 1) 2 st = x
    obtain ⟨st', left, m⟩ := x
    cases m with
    | some => exact id
    | none =>
      intro h
      have h : left + (largest r - 1) = allow := h
      have ih := walk_out fs left st'
      revert ih
      dsimp only
      generalize walk stop f fs left st' = y
      obtain ⟨st'', left', m⟩ := y
      cases m with
      | some => exact id
      | none =>
        intro ih
        have ih : left' + trials fs = left := ih
        show left' + ((largest r - 1) + trials fs) = allow
        omega

/-- **A pass with more divisions than are allowed leaves one out.** Then none is allowed any more, or the search has stopped trying them. -/
theorem walk_leaves {fs : List (Src × Row)} {allow : Nat} {st : σ} (h : allow < trials fs) :
    (∃ m, (walk stop f fs allow st).2.2 = some m) ∧ ((walk stop f fs allow st).2.1 = 0 ∨ stop (walk stop f fs allow st).1 = true) := by
  have := walk_out (stop := stop) (f := f) fs allow st
  revert this
  generalize walk stop f fs allow st = x
  obtain ⟨st', left, m⟩ := x
  cases m with
  | none => intro h'; exact absurd h (Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h')))
  | some m => exact fun h => ⟨⟨m, rfl⟩, h⟩

theorem divisors_over (s : Src) (r : Row) {allow : Nat} {st : σ} (h : allow = 0 ∨ stop st = true) (d : Nat) : ∀ todo, ∃ m, divisors stop f s r allow todo d st = (st, allow, m)
  | 0 => ⟨none, by cases allow <;> rfl⟩
  | todo + 1 => by
    cases allow with
    | zero => exact ⟨_, rfl⟩
    | succ allow =>
      have h : stop st = true := h.resolve_left (Nat.succ_ne_zero _)
      exact ⟨some ⟨.skipped, s, d⟩, by unfold divisors; rw [ite_eq_left h]⟩

/-- **After that a pass does nothing**, whatever the facts. -/
theorem walk_over {allow : Nat} {st : σ} (h : allow = 0 ∨ stop st = true) : ∀ fs, ∃ m, walk stop f fs allow st = (st, allow, m)
  | [] => ⟨none, rfl⟩
  | (s, r) :: fs => by
    obtain ⟨m, e⟩ := divisors_over (f := f) s r h 2 (largest r - 1)
    unfold walk
    rw [e]
    cases m with
    | none => exact walk_over h fs
    | some m => exact ⟨some m, rfl⟩

theorem divisors_fewer (s : Src) (r : Row) : ∀ (todo allow d : Nat) (st : σ), (divisors stop f s r allow todo d st).2.1 ≤ allow
  | 0, 0, _, _ => Nat.le_refl _
  | 0, _ + 1, _, _ => Nat.le_refl _
  | _ + 1, 0, _, _ => Nat.le_refl _
  | todo + 1, allow + 1, d, st => by
    unfold divisors
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (divisors_fewer s r todo allow (d + 1) _)

theorem walk_fewer : ∀ (fs : List (Src × Row)) (allow : Nat) (st : σ), (walk stop f fs allow st).2.1 ≤ allow
  | [], _, _ => Nat.le_refl _
  | (s, r) :: fs, allow, st => by
    have h := divisors_fewer (stop := stop) (f := f) s r (largest r - 1) allow 2 st
    unfold walk
    revert h
    generalize divisors stop f s r allow (largest r - 1) 2 st = x
    obtain ⟨st', left, m⟩ := x
    cases m with
    | some => exact id
    | none => exact fun h => Nat.le_trans (walk_fewer fs left st') h

end Pass

/-! ## The rounds -/

section Rounds

variable {σ ν μ : Type} {E : Engine σ} {n : Nat} {gs : List Con} {c : Inner} {w : Notes ν μ}

/-- Once the search has stopped trying divisors, it doesn't start again. -/
def Lasting (E : Engine σ) : Prop := ∀ st p ps d, E.idle st = true → E.idle (E.add st p ps d) = true

theorem add_idle (hl : Lasting E) {a : Kept σ ν μ} (h : E.idle a.held.st = true) (p : Place) (ps : List (Int × Src)) (d : Row → Nat) : E.idle (a.add E n gs c w p ps d).held.st = true := by
  have g : E.idle ((M83Sums.gated E n gs (some c.rounds)).add a.held p ps d).st = true := by
    unfold M83Sums.gated; dsimp only; split
    · exact hl _ _ _ _ h
    · exact h
  unfold Kept.add; dsimp only; split <;> exact g

theorem bounds_idle (hl : Lasting E) : ∀ (js : List Nat) (fuel : Nat) (t : M30Bound.Tab) (a : Kept σ ν μ), E.idle a.held.st = true → E.idle (bounds E n gs c w js fuel t a).2.2.held.st = true
  | [], _, _, _, h => h
  | j :: js, fuel, t, a, h => by
    unfold bounds
    dsimp only
    split
    · exact h
    · exact h
    · split
      · next e => have := M175Round.visit_held e; rw [this]; exact h
      · next e => exact bounds_idle hl js _ _ _ (by rw [M175Round.visit_held e]; exact h)
    · split
      · next e => rw [M175Round.visit_held e]; exact add_idle hl (by exact h) _ _ _
      · next e => exact bounds_idle hl js _ _ _ (by rw [M175Round.visit_held e]; exact add_idle hl (by exact h) _ _ _)

theorem sums_idle (hl : Lasting E) : ∀ (ds : List Direction) (fuel : Nat) (t : M30Bound.Tab) (a : Kept σ ν μ), E.idle a.held.st = true → E.idle (sums E n gs c w ds fuel t a).2.2.held.st = true
  | [], _, _, _, h => h
  | dir :: ds, fuel, t, a, h => by
    unfold sums
    dsimp only
    split
    · split
      · exact h
      · exact h
      · split
        · next e => rw [M175Round.visit_held e]; exact h
        · next e => exact sums_idle hl ds _ _ _ (by rw [M175Round.visit_held e]; exact h)
      · split
        · next e => rw [M175Round.visit_held e]; exact add_idle hl (by exact h) _ _ _
        · next e => exact sums_idle hl ds _ _ _ (by rw [M175Round.visit_held e]; exact add_idle hl (by exact h) _ _ _)
    · exact h

theorem arrive_idle (hl : Lasting E) {k fuel allow fuel' : Nat} {left : Option Left} {a b : Kept σ ν μ} (e : arrive E n gs c w k fuel allow left a = .ok (fuel', b)) (h : E.idle a.held.st = true) :
    E.idle b.held.st = true := by
  unfold arrive at e
  split at e
  · cases e
  · cases e
  · cases e
  · next t f0 s _ =>
    split at e
    · cases e
    · next hv =>
      have h1 := M175Round.visit_held hv
      split at e
      · cases e
      · next f1 b1 hb =>
        have h2 : E.idle b1.held.st = true := by
          have := bounds_idle (n := n) (gs := gs) (c := c) (w := w) hl (List.range n) f0 t _ (show E.idle _ = true by rw [h1]; exact h)
          rw [hb] at this; exact this
        split at e
        · cases e
        · next hs =>
          have := sums_idle (n := n) (gs := gs) (c := c) (w := w) hl E.dirs f1 t _ h2
          rw [hs] at this
          injection e with e; injection e with e1 e2
          rw [← e2]; exact this

/-- **Once a division was left out, the order of the facts doesn't matter.** -/
theorem over_same (hl : Lasting E) (ord : Order) : ∀ (k fuel allow : Nat) (m : Left) (a : Kept σ ν μ), allow = 0 ∨ E.idle a.held.st = true →
    roundsBy E n gs c w ord k fuel allow (some m) a = rounds E n gs c w k fuel allow (some m) a
  | 0, _, _, _, _, _ => rfl
  | k + 1, fuel, allow, m, a, h => by
    rw [rounds_arrive]
    unfold roundsBy
    cases e : arrive E n gs c w k fuel allow (some m) a with
    | error => rfl
    | ok x =>
      obtain ⟨fuel, b⟩ := x
      have hb : allow = 0 ∨ E.idle b.held.st = true := h.imp_right (arrive_idle hl e)
      obtain ⟨m1, e1⟩ := walk_over (stop := fun a : Kept σ ν μ => E.idle a.held.st) (f := Kept.cut E n gs c w) hb (ord (E.facts a.held.st))
      obtain ⟨m2, e2⟩ := walk_over (stop := fun a : Kept σ ν μ => E.idle a.held.st) (f := Kept.cut E n gs c w) hb (E.facts a.held.st)
      dsimp only
      rw [e1, e2]
      dsimp only
      rw [show (some m <|> m1) = some m from rfl, show (some m <|> m2) = some m from rfl, over_same hl ord k fuel allow m b hb]

/-- The order moves no fact that some divisor is tried on. -/
def Keeps (ord : Order) (fs : List (Src × Row)) : Prop := (ord fs).filter (dividable ·.2) = fs.filter (dividable ·.2)

/-- **The rounds are the same with the order and without**, if it moves no fact with a divisor at the start, and these facts ask for more divisions than are allowed. -/
theorem rounds_same (hl : Lasting E) {ord : Order} {k fuel allow : Nat} {left : Option Left} {a : Kept σ ν μ} (hk : Keeps ord (E.facts a.held.st)) (ht : allow < trials (E.facts a.held.st)) :
    roundsBy E n gs c w ord k fuel allow left a = rounds E n gs c w k fuel allow left a := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [rounds_arrive]
    unfold roundsBy
    cases e : arrive E n gs c w k fuel allow left a with
    | error => rfl
    | ok x =>
      obtain ⟨fuel, b⟩ := x
      dsimp only
      rw [← walk_dividable (ord _), show _ = _ from hk, walk_dividable]
      obtain ⟨⟨m, hm⟩, ho⟩ := walk_leaves (stop := fun a : Kept σ ν μ => E.idle a.held.st) (f := Kept.cut E n gs c w) (st := b) ht
      rw [hm]
      cases left with
      | none => rw [show (none <|> some m) = some m from rfl, over_same hl ord k _ _ m _ ho]
      | some l => rw [show (some l <|> some m) = some l from rfl, over_same hl ord k _ _ l _ ho]

end Rounds

section More

variable {σ ν μ : Type} {E : Engine σ} {n : Nat} {gs : List Con} {c : Inner} {w : Notes ν μ}

/-- No round gives divisions back. -/
theorem rounds_fewer : ∀ (k fuel allow : Nat) (left : Option Left) (a : Kept σ ν μ), (rounds E n gs c w k fuel allow left a).divisors ≤ allow
  | 0, _, _, _, _ => Nat.le_refl _
  | k + 1, fuel, allow, left, a => by
    rw [rounds_arrive]
    cases e : arrive E n gs c w k fuel allow left a with
    | error x => 
      unfold arrive at e
      dsimp only
      split at e
      · cases e; exact Nat.le_refl _
      · cases e; exact Nat.le_refl _
      · cases e; exact Nat.le_refl _
      · split at e
        · cases e; exact Nat.le_refl _
        · split at e
          · cases e; exact Nat.le_refl _
          · split at e
            · cases e; exact Nat.le_refl _
            · cases e
    | ok x =>
      obtain ⟨fuel, b⟩ := x
      have hw := walk_fewer (stop := fun a : Kept σ ν μ => E.idle a.held.st) (f := Kept.cut E n gs c w) (E.facts a.held.st) allow b
      dsimp only
      split
      · exact hw
      · exact Nat.le_trans (rounds_fewer k _ _ _ _) hw

end More

/-! ## Both halves -/

section Halves

variable {ν μ : Type} {n : Nat} {gs : List Con} {lim : Limits} {w : Notes ν μ} {s : ν} {e : μ}

theorem first_lasting (limit : Nat) (early : M63Joined.Early) : Lasting (M83Sums.firstHalf n gs limit early) := fun st _ ps d h => by
  have grows : st.facts.length ≤ (st.add n gs limit ps d).facts.length := by
    unfold M30Bound.State.add
    dsimp only
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · dsimp only; rw [List.length_append]; exact Nat.le_add_right _ _
  show early.test₁ limit _ = true
  have h : early.test₁ limit st = true := h
  unfold M63Joined.Early.test₁ at h ⊢
  split at h
  · cases h
  · exact decide_eq_true (Nat.le_trans (of_decide_eq_true h) grows)

theorem later_lasting (limits : M51Retire.Limits) : Lasting (M83Sums.secondHalf n gs limits .sound) := fun st p ps d h => by
  have h : M63Joined.stuck limits st = true := h
  show M63Joined.stuck limits _ = true
  unfold M83Sums.secondHalf
  dsimp only
  split
  · exact (M63Joined.stuck_kept (n := n) (gs := gs)).add _ _ _ h
  · exact (M63Joined.stuck_kept (n := n) (gs := gs)).add _ _ _ ((M63Joined.stuck_kept (n := n) (gs := gs)).touch _ _ h)

/-- **A question on which the order of the divisions can't matter**: it moves no guard with a divisor, and the guards ask for more divisions than are allowed. Both are read from the guards. -/
def settled (ord : Order) (gs : List Con) (allow : Nat) : Bool :=
  let fs := (M46Allow.initial gs).facts
  decide ((ord fs).filter (dividable ·.2) = fs.filter (dividable ·.2)) && decide (allow < trials fs)

theorem later_facts : (M83Sums.secondHalf n gs lim.toLimits lim.early).facts (M51Retire.initial gs) = (M46Allow.initial gs).facts := by
  have h : M162Found.seen (M51Retire.initial gs) = M46Allow.initial gs := by
    unfold M162Found.seen M51Retire.initial M46Allow.initial; dsimp only; rw [List.map_map]; rfl
  exact congrArg (·.facts) h

/-- **The finder with the order is the finder without it**: the same reply, limits, steps and notes. -/
theorem find_same (he : lim.early = .sound) (hs : lim.second = none) {ord : Order} (h : settled ord gs lim.divisors = true) : findBy ord n gs lim w s e = M92Joint.find n gs lim w s e := by
  obtain ⟨hk, ht⟩ := Bool.and_eq_true_iff.mp h
  have hk := of_decide_eq_true hk
  have ht := of_decide_eq_true ht
  have h1 : firstBy ord n gs lim w s e = firstPart n gs lim w s e := by
    unfold firstBy firstPart
    dsimp only
    rw [rounds_same (E := M83Sums.firstHalf n gs lim.facts lim.early) (a := ⟨{ st := M46Allow.initial gs }, s, e⟩) (first_lasting _ _) hk ht]
  have h2 : ∀ a : Part n gs M30Bound.State ν μ, a.ending.divisors ≤ lim.divisors → laterBy ord n gs lim w a = laterPart n gs lim w a := by
    intro a ha
    unfold laterBy laterPart
    dsimp only
    rw [rounds_same (by rw [he]; exact later_lasting _)
      (by show Keeps ord ((M83Sums.secondHalf n gs lim.toLimits lim.early).facts (M51Retire.initial gs)); rw [later_facts]; exact hk)
      (by show _ < trials ((M83Sums.secondHalf n gs lim.toLimits lim.early).facts (M51Retire.initial gs)); rw [later_facts, hs]; exact Nat.lt_of_le_of_lt ha ht)]
  unfold findBy M92Joint.find
  dsimp only
  rw [h1, h2 _ (rounds_fewer ..)]

end Halves

/-! ## The command's two searches -/

section Command

variable {n : Nat} {gs : List Con} {lim : Limits}

/-- **Longer sums and another order give no answer that wasn't there**, where no sum was refused and the order moves nothing. -/
theorem no_gain (he : lim.early = .sound) (hs : lim.second = none) {r : Nat} (hr : lim.caps.rounds ≤ r) (hrf : r ≤ lim.caps.final) {ord : Order}
    (h : settled ord gs lim.divisors = true) (hc : M145Equal.clear (M92Joint.run n gs lim) = true) :
    (runBy ord n gs (M145Equal.wider lim r lim.caps.final)).found.answers = (M92Joint.run n gs lim).found.answers := by
  show (findBy ord n gs (M145Equal.wider lim r lim.caps.final) .none () ()).found.answers = _
  rw [find_same (lim := M145Equal.wider lim r lim.caps.final) he hs h]
  exact M155Again.nothing_new hr hrf hc

def isSum (b : M135Miss.Barrier) : Bool := b matches .sum _

/-- **The test**: the guards have no common divisors, no sum was refused, and the order can't matter. -/
def quiet (gs : List Con) (lim : Limits) (bs : List M135Miss.Barrier) : Bool :=
  decide (gs.map M174Divide.tight = gs) && !bs.any isSum && settled M182Retry.order gs lim.divisors

/-- Without a refused sum among the barriers there was none in either half. -/
theorem clear_of {x : Result n gs Unit Unit} (ha : x.found.answers = false) (h : x.barriers.any isSum = false) : M145Equal.clear x = true := by
  unfold Result.barriers at h
  rw [ite_eq_right (by rw [ha]; exact Bool.false_ne_true), List.any_append] at h
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
  have one : ∀ {σ : Type} (p : Part n gs σ Unit Unit), (M135Miss.barriers p).any isSum = false → p.ending.last.held.wide.isNone = true := by
    intro σ p h
    cases e : p.ending.last.held.wide with
    | none => rfl
    | some v =>
      unfold M135Miss.barriers at h
      rw [e, List.any_append, List.any_append] at h
      have := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp h).1).2
      cases this
  unfold M145Equal.clear
  rw [one _ h1]
  cases e : x.second with
  | none => rfl
  | some b => rw [e] at h2; exact one b h2

/-- **What the test guarantees**: after a first search without an answer that passes it, the second search with the first one's counts has no answer either. So only its smaller counts could bring one. -/
theorem quiet_only (he : lim.early = .sound) (hs : lim.second = none) (hr : lim.caps.rounds ≤ 1024) (hf : lim.caps.final = 1024) {why : NegFind.End} {bs : List M135Miss.Barrier}
    (hl : M174Divide.look n gs lim () = (.stopped why, bs)) (hq : quiet gs lim bs = true) :
    (runBy M182Retry.order n gs (M145Equal.wider lim 1024 1024)).found.answers = false := by
  obtain ⟨hq, ho⟩ := Bool.and_eq_true_iff.mp hq
  obtain ⟨ht, hw⟩ := Bool.and_eq_true_iff.mp hq
  have ht := of_decide_eq_true ht
  have hw : bs.any isSum = false := by revert hw; cases bs.any isSum <;> decide
  have hr1 : NegFind.Found.stopped why = (M144Stops.look n gs lim ()).1 ∧ bs = (M144Stops.look n gs lim ()).2 := by
    unfold M174Divide.look at hl
    rw [ht] at hl
    generalize M144Stops.look n gs lim () = x at hl
    obtain ⟨g, cs⟩ := x
    cases g with
    | no => cases hl
    | yes => cases hl
    | stopped => cases hl; exact ⟨rfl, rfl⟩
  unfold M144Stops.look at hr1
  dsimp only at hr1
  rw [M113Look.run_same] at hr1
  obtain ⟨h1, h2⟩ := hr1
  have ha : (M92Joint.run n gs lim).found.answers = false := by
    have := M161Last.says_of (M92Joint.run n gs lim)
    rw [← h1] at this
    rw [M161Last.answers_of]
    cases e1 : (M92Joint.run n gs lim).found.solves with
    | true => rw [e1] at this; cases this
    | false => cases e2 : (M92Joint.run n gs lim).found.excludes with
      | true => rw [e1, e2] at this; cases this
      | false => rfl
  have := no_gain he hs hr (Nat.le_of_eq hf.symm) ho (clear_of ha (h2 ▸ hw))
  rw [hf, ha] at this
  exact this

end Command

end Cleap.Bridge.M210Same
