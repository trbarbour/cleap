import Cleap.Bridge.M46Allow
import Cleap.Bridge.M51Retire

/-!
# Cleap.Bridge.M63Joined: one search with limits for divisors, active facts and evidence (step M63, an experiment)

doc/TASK-LEAN-AFTER-692.md M63; doc/reports/REPORT-M63.md. Step M46 pays for each divisor before its terms are made, and proves that a list of facts that can
only grow doesn't change any more once it is full. Step M51 lets a new fact push out those that follow from it. Here both are in one search, **and the first
one's early stop isn't true of the second one's facts**: a full list still changes (`M63Tests.displaced`). So the search may only stop trying divisors where
no divisor can change anything (`stuck`).

* `divisors`, `walk`: the cuts, one at a time, paid for before they are made, with a test for stopping. `walk_paid`: what was paid is what was made.
* `Left`: why a divisor wasn't tried. **Exhausted** is the allowance, **skipped** is the early stop. A stop of the search has that beside its own reason.
* `stuck_add`: where the search is stuck, a cut changes no fact and no line. `find_early`: **the early stop loses no answer**, if the allowance is enough or if
  each part has one of its own. With one small allowance for both it can (`M63Tests.saved`).
* `find_whole`: if no divisor was left out, this is step M51's finder: the same reply, evidence, work and state.
* `rounds_good`, `rounds_live`, `rounds_archive`, `find_divisors`: the evidence is whole, and each of the limits holds by itself.
* `find_keeps`: an answer of the first part, which is step M30's search, stays as it is.

**Nothing here is trusted**, and no rule, table or command reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M63Joined

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Stop Work Tab start push accept pruned lowest tryPoint cuts)
open Cleap.Bridge.M41Pair (Direction directions)
open Cleap.Bridge.M46Allow (Cut Missed cut largest)
open Cleap.Bridge.M51Retire (Fact State Kept Good bounds sums quiet initial)

/-! ## The cuts, one at a time -/

inductive Cause where
  /-- The allowance was used up. -/
  | exhausted
  /-- The search was over for divisors, whatever they would have given. -/
  | skipped
  deriving DecidableEq, Repr

/-- The first divisor that wasn't tried, and why. -/
structure Left where
  cause : Cause
  first : Missed
  deriving DecidableEq, Repr

section Walk

variable {σ : Type} (stop : σ → Bool) (f : σ → Cut → σ)

/-- The divisors of one fact from `d` on, `todo` of them. -/
def divisors (s : Src) (r : Row) : (allow todo d : Nat) → σ → σ × Nat × Option Left
  | allow, 0, _, st => (st, allow, none)
  | 0, _ + 1, d, st => (st, 0, some ⟨if stop st then .skipped else .exhausted, s, d⟩)
  | allow + 1, todo + 1, d, st => if stop st then (st, allow + 1, some ⟨.skipped, s, d⟩) else divisors s r allow todo (d + 1) (f st (cut s r d))

/-- All facts. With the result, what is left of the allowance, and the first divisor that wasn't tried. -/
def walk : List (Src × Row) → Nat → σ → σ × Nat × Option Left
  | [], allow, st => (st, allow, none)
  | (s, r) :: facts, allow, st => match divisors stop f s r allow (largest r - 1) 2 st with
    | (st, left, none) => walk facts left st
    | (st, left, some m) => (st, left, some m)

/-- Every divisor that there is allowance for. -/
def never : σ → Bool := fun _ => false

end Walk

/-! ## The finder -/

/-- When to stop trying divisors. -/
inductive Early where
  | never
  /-- Where nothing can change any more (`stuck`). -/
  | sound
  /-- **A broken control**: step M46's test, that the facts are at their limit, whether or not a new fact can push out others. -/
  | copied
  deriving DecidableEq, Repr

structure Limits extends M51Retire.Limits where
  evict := false
  /-- Divisors tried, in all rounds of the first part, and with what is left of them in the second. -/
  divisors : Nat := 1000
  /-- Or an allowance of its own for the second part, whatever the first one left. -/
  second : Option Nat := none
  early : Early := .sound

/-- **No cut can change the facts or the lines from here on**: there is no room for a line, or none for a fact while none ever leaves. -/
def stuck (lim : M51Retire.Limits) (st : State) : Bool :=
  decide (lim.archive ≤ st.lines.length) || (!lim.dominance && !lim.evict && decide (lim.facts ≤ st.facts.length))

def Early.test (e : Early) (lim : M51Retire.Limits) (st : State) : Bool :=
  match e with
  | .never => false
  | .sound => stuck lim st
  | .copied => stuck lim st || decide (lim.facts ≤ st.facts.length)

/-- In the first part no fact ever leaves. -/
def Early.test₁ (e : Early) (limit : Nat) (st : M30Bound.State) : Bool :=
  match e with
  | .never => false
  | _ => decide (limit ≤ st.facts.length)

/-- The end of a part: the reply, what is left of rounds, simplex steps and divisors, the first divisor that wasn't tried, and the state. -/
structure Done (ρ σ : Type) where
  found : ρ
  rounds : Nat
  pivots : Nat
  divisors : Nat
  left : Option Left
  last : σ

section Finder

variable (n : Nat) (gs : List Con)

/-- **The first part**, step M30's rounds. -/
def opening (limit : Nat) (stop : M30Bound.State → Bool) : (k fuel allow : Nat) → Option Left → M30Bound.State → Done (Reply n gs) M30Bound.State
  | 0, fuel, allow, left, st => ⟨.stopped .rounds, 0, fuel, allow, left, st⟩
  | k + 1, fuel, allow, left, st => match M46Allow.before n gs limit fuel st with
    | .done r fuel => ⟨r, k + 1, fuel, allow, left, st⟩
    | .go st' fuel =>
      let w := walk stop (M46Allow.keep n gs limit) st.facts allow st'
      if w.1.facts.length = st.facts.length then ⟨.stopped (if w.1.full then .facts else .closed), k + 1, fuel, w.2.1, left <|> w.2.2, st⟩
      else opening limit stop k fuel w.2.1 (left <|> w.2.2) w.1

/-- What step M51 does with a cut. -/
def keep (lim : M51Retire.Limits) (st : State) (c : Cut) : State := st.add lim n gs c.1 fun _ => c.2

/-- **The second part**, step M51's rounds. -/
def rounds (lim : M51Retire.Limits) (stop : State → Bool) : (k fuel allow : Nat) → Option Left → State → Done (M51Retire.Found n gs) State
  | 0, fuel, allow, left, st => ⟨.replied (.stopped .rounds), 0, fuel, allow, left, st⟩
  | k + 1, fuel, allow, left, st =>
    match (start n (st.facts.map Fact.pair)).settle fuel with
    | (.spent, fuel) => ⟨.replied (.stopped .pivots), k + 1, fuel, allow, left, st⟩
    | (.clash t r, fuel) =>
      let reply := match push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
        | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
        | none => .stopped (.refused none)
      ⟨.replied reply, k + 1, fuel, allow, left, st⟩
    | (.reached t, fuel) => match (t.corner n).bind (tryPoint n gs) with
      | some r => ⟨.replied r, k + 1, fuel, allow, left, st⟩
      | none => match bounds lim n gs (List.range n) fuel t st with
        | (some r, fuel, st') => ⟨.replied r, k + 1, fuel, allow, left, st'⟩
        | (none, fuel, st') => match sums lim n gs (directions {} n) fuel t st' with
          | (some r, fuel, st') => ⟨.replied r, k + 1, fuel, allow, left, st'⟩
          | (none, fuel, st') =>
            let w := walk stop (keep n gs lim) (st.facts.map Fact.pair) allow st'
            if w.1.added = st.added then ⟨quiet n gs w.1, k + 1, fuel, w.2.1, left <|> w.2.2, w.1⟩
            else rounds lim stop k fuel w.2.1 (left <|> w.2.2) w.1

/-- **A reply as step M51 has it, where every divisor was tried or an answer was found all the same.** Or a stop after a divisor was left out. That one never
says that nothing is left to find. -/
inductive Found where
  | whole (f : M51Retire.Found n gs)
  /-- `why` is the reason of the stop, or nothing if it is the limit of the archive. -/
  | short (left : Left) (why : Option Stop)

variable {n gs}

def conclude (d : Done (M51Retire.Found n gs) State) : Found n gs :=
  match d.found, d.left with
  | .replied (.stopped why), some l => .short l (some why)
  | .archive, some l => .short l none
  | f, _ => .whole f

variable (n gs)

/-- The first part, from the guards. -/
def first (lim : Limits) : Done (Reply n gs) M30Bound.State :=
  opening n gs lim.facts (lim.early.test₁ lim.facts) lim.rounds lim.pivots lim.divisors none (M46Allow.initial gs)

/-- The divisors for the second part, after this first one. -/
def Limits.given {ρ σ : Type} (lim : Limits) (d : Done ρ σ) : Nat := lim.second.getD d.divisors

/-- The second part, after this first one. It has the simplex steps that the first one didn't take. **The first part is handed over as a value**: a second call
of `first` in here would run it again. -/
def later (lim : Limits) (d : Done (Reply n gs) M30Bound.State) : Done (M51Retire.Found n gs) State :=
  let used := lim.pivots - d.pivots
  rounds n gs lim.toLimits (lim.early.test lim.toLimits) lim.rounds (lim.pivots - used) (lim.given d) none (initial gs)

/-- The same, from the guards. -/
def after (lim : Limits) : Done (M51Retire.Found n gs) State := later n gs lim (first n gs lim)

structure Used extends Work where
  divisors : Nat
  deriving DecidableEq, Repr

/-- **The finder.** The end of the second part is there if it ran. -/
def find (lim : Limits) : Found n gs × Used × Option (Done (M51Retire.Found n gs) State) :=
  let d := first n gs lim
  match d.found with
  | .stopped _ =>
    let e := later n gs lim d
    (conclude e, ⟨⟨(lim.rounds - d.rounds) + (lim.rounds - e.rounds), lim.pivots - e.pivots, e.last.facts.length⟩, 
      (lim.divisors - d.divisors) + (lim.given d - e.divisors)⟩, some e)
  | r => (.whole (.replied r), ⟨⟨lim.rounds - d.rounds, lim.pivots - d.pivots, d.last.facts.length⟩, lim.divisors - d.divisors⟩, none)

end Finder

/-! ## The walk -/

section Walk

variable {σ τ : Type} {stop : σ → Bool} {f : σ → Cut → σ}

theorem divisors_keeps {P : σ → Prop} (H : ∀ st c, P st → P (f st c)) (s : Src) (r : Row) :
    ∀ (allow todo d : Nat) (st : σ), P st → P (divisors stop f s r allow todo d st).1
  | _, 0, _, _, h => by unfold divisors; exact h
  | 0, _ + 1, _, _, h => h
  | allow + 1, todo + 1, d, st, h => by
    unfold divisors
    split
    · exact h
    · exact divisors_keeps H s r allow todo (d + 1) _ (H _ _ h)

/-- **What each cut keeps, the walk keeps.** -/
theorem walk_keeps {P : σ → Prop} (H : ∀ st c, P st → P (f st c)) : ∀ (facts : List (Src × Row)) (allow : Nat) (st : σ), P st → P (walk stop f facts allow st).1
  | [], _, _, h => h
  | (s, r) :: facts, allow, st, h => by
    unfold walk
    have h := divisors_keeps (stop := stop) H s r allow (largest r - 1) 2 st h
    generalize divisors stop f s r allow (largest r - 1) 2 st = e at h ⊢
    obtain ⟨st', left, m⟩ := e
    cases m with
    | none => exact walk_keeps H facts left st' h
    | some => exact h

/-- The same walk, which counts its cuts. -/
def counted (stop : σ → Bool) (f : σ → Cut → σ) (facts : List (Src × Row)) (allow : Nat) (st : σ) : (σ × Nat) × Nat × Option Left :=
  walk (fun x => stop x.1) (fun x c => (f x.1 c, x.2 + 1)) facts allow (st, 0)

theorem divisors_paid (s : Src) (r : Row) : ∀ (allow todo d : Nat) (st : σ) (k : Nat),
    let x := divisors (fun x => stop x.1) (fun x c => (f x.1 c, x.2 + 1)) s r allow todo d (st, k)
    let y := divisors stop f s r allow todo d st
    x.1.1 = y.1 ∧ x.2 = y.2 ∧ x.1.2 + x.2.1 = k + allow
  | _, 0, _, _, _ => by unfold divisors; exact ⟨rfl, rfl, rfl⟩
  | 0, _ + 1, _, _, _ => ⟨rfl, rfl, rfl⟩
  | allow + 1, todo + 1, d, st, k => by
    unfold divisors
    dsimp only
    by_cases h : stop st = true
    · rw [ite_eq_left h, ite_eq_left h]; exact ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right h, ite_eq_right h]
      have := divisors_paid s r allow todo (d + 1) (f st (cut s r d)) (k + 1)
      exact ⟨this.1, this.2.1, this.2.2.trans (by omega)⟩

theorem walk_paid' : ∀ (facts : List (Src × Row)) (allow : Nat) (st : σ) (k : Nat),
    let x := walk (fun x => stop x.1) (fun x c => (f x.1 c, x.2 + 1)) facts allow (st, k)
    let y := walk stop f facts allow st
    x.1.1 = y.1 ∧ x.2 = y.2 ∧ x.1.2 + x.2.1 = k + allow
  | [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | (s, r) :: facts, allow, st, k => by
    have h := divisors_paid (stop := stop) (f := f) s r allow (largest r - 1) 2 st k
    unfold walk
    dsimp only at h ⊢
    generalize divisors (fun x : σ × Nat => stop x.1) (fun x c => (f x.1 c, x.2 + 1)) s r allow (largest r - 1) 2 (st, k) = x at h ⊢
    generalize divisors stop f s r allow (largest r - 1) 2 st = y at h ⊢
    obtain ⟨⟨a, i⟩, l, m⟩ := x
    obtain ⟨b, l', m'⟩ := y
    obtain ⟨h1, h2, h3⟩ := h
    cases h1; cases h2
    cases m with
    | none =>
      have := walk_paid' facts l a i
      exact ⟨this.1, this.2.1, this.2.2.trans h3⟩
    | some => exact ⟨rfl, rfl, h3⟩

/-- **Each cut is paid for before it is made**: counting them changes nothing, and with what is left they are the allowance. -/
theorem walk_paid (facts : List (Src × Row)) (allow : Nat) (st : σ) :
    (counted stop f facts allow st).1.1 = (walk stop f facts allow st).1 ∧ (counted stop f facts allow st).2 = (walk stop f facts allow st).2 ∧
    (counted stop f facts allow st).1.2 + (walk stop f facts allow st).2.1 = allow := by
  have h := walk_paid' (stop := stop) (f := f) facts allow st 0
  exact ⟨h.1, h.2.1, by rw [← h.2.1]; exact h.2.2.trans (Nat.zero_add _)⟩

theorem walk_left (facts : List (Src × Row)) (allow : Nat) (st : σ) : (walk stop f facts allow st).2.1 ≤ allow :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (walk_paid facts allow st).2.2)

/-- **If no divisor was left out, all of step M30's cuts were made**, in its order. -/
theorem divisors_whole (s : Src) (r : Row) : ∀ (allow todo d : Nat) (st : σ), (divisors stop f s r allow todo d st).2.2 = none →
    (divisors stop f s r allow todo d st).1 = (M46Allow.cutsFrom s r d todo).foldl f st
  | _, 0, _, _, _ => by unfold divisors; rfl
  | 0, _ + 1, _, _, h => nomatch h
  | allow + 1, todo + 1, d, st, h => by
    unfold divisors at h ⊢
    split at h
    · cases h
    · rename_i hs
      rw [ite_eq_right hs, divisors_whole s r allow todo (d + 1) _ h]
      rfl

theorem walk_whole : ∀ (facts : List (Src × Row)) (allow : Nat) (st : σ), (walk stop f facts allow st).2.2 = none →
    (walk stop f facts allow st).1 = (cuts facts).foldl f st
  | [], _, _, _ => rfl
  | (s, r) :: facts, allow, st, h => by
    unfold walk at h ⊢
    rw [M46Allow.cuts_cons, List.foldl_append]
    have h1 := divisors_whole (stop := stop) (f := f) s r allow (largest r - 1) 2 st
    generalize divisors stop f s r allow (largest r - 1) 2 st = e at h h1 ⊢
    obtain ⟨st', left, m⟩ := e
    cases m with
    | none => rw [← h1 rfl]; exact walk_whole facts left st' h
    | some => cases h

/-- A walk pays for as many cuts as the facts have, or fewer. For all of them, if no divisor was left out. -/
theorem divisors_left (s : Src) (r : Row) : ∀ (allow todo d : Nat) (st : σ),
    allow ≤ (divisors stop f s r allow todo d st).2.1 + todo ∧
    ((divisors stop f s r allow todo d st).2.2 = none → (divisors stop f s r allow todo d st).2.1 + todo = allow)
  | _, 0, _, _ => by unfold divisors; exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | 0, _ + 1, _, _ => ⟨Nat.zero_le _, nofun⟩
  | allow + 1, todo + 1, d, st => by
    unfold divisors
    split
    · exact ⟨Nat.le_add_right _ _, nofun⟩
    · have h := divisors_left s r allow todo (d + 1) (f st (cut s r d))
      exact ⟨Nat.succ_le_succ h.1, fun e => congrArg (· + 1) (h.2 e)⟩

theorem walk_cuts : ∀ (facts : List (Src × Row)) (allow : Nat) (st : σ),
    allow ≤ (walk stop f facts allow st).2.1 + (cuts facts).length ∧
    ((walk stop f facts allow st).2.2 = none → (walk stop f facts allow st).2.1 + (cuts facts).length = allow)
  | [], _, _ => ⟨Nat.le_refl _, fun _ => rfl⟩
  | (s, r) :: facts, allow, st => by
    have h := divisors_left (stop := stop) (f := f) s r allow (largest r - 1) 2 st
    unfold walk
    rw [M46Allow.cuts_cons, List.length_append, M46Allow.cutsFrom_length]
    generalize divisors stop f s r allow (largest r - 1) 2 st = e at h ⊢
    obtain ⟨st', left, m⟩ := e
    dsimp only at h
    cases m with
    | none =>
      have g := walk_cuts facts left st'
      have := h.2 rfl
      dsimp only
      exact ⟨by have := g.1; omega, fun e => by have := g.2 e; omega⟩
    | some => exact ⟨by have := h.1; dsimp only; omega, nofun⟩

/-! ### An early stop -/

/-- **When a test may end the walk**: `π` is what matters of a state, the cuts and the test depend on nothing else, and where the test holds a cut changes
nothing that matters. -/
structure Idle (π : σ → τ) (stop : σ → Bool) (f : σ → Cut → σ) : Prop where
  test : ∀ {a b}, π a = π b → stop a = stop b
  step : ∀ {a b} c, π a = π b → π (f a c) = π (f b c)
  idle : ∀ {a} (s r) {d}, stop a = true → 2 ≤ d → π (f a (cut s r d)) = π a

variable {π : σ → τ}

theorem divisors_idle (H : Idle π stop f) {any : σ → Bool} (s : Src) (r : Row) : ∀ (allow todo d : Nat) (st : σ), stop st = true → 2 ≤ d →
    π (divisors any f s r allow todo d st).1 = π st
  | _, 0, _, _, _, _ => by unfold divisors; rfl
  | 0, _ + 1, _, _, _, _ => rfl
  | allow + 1, todo + 1, d, st, h, hd => by
    unfold divisors
    split
    · rfl
    · have e := H.idle s r h hd
      exact (divisors_idle H s r allow todo (d + 1) _ ((H.test e).trans h) (Nat.le_succ_of_le hd)).trans e

theorem walk_idle (H : Idle π stop f) {any : σ → Bool} : ∀ (facts : List (Src × Row)) (allow : Nat) (st : σ), stop st = true →
    π (walk any f facts allow st).1 = π st
  | [], _, _, _ => rfl
  | (s, r) :: facts, allow, st, h => by
    unfold walk
    have h1 := divisors_idle H (any := any) s r allow (largest r - 1) 2 st h (Nat.le_refl _)
    generalize divisors any f s r allow (largest r - 1) 2 st = e at h1 ⊢
    obtain ⟨st', left, m⟩ := e
    cases m with
    | none => exact (walk_idle H facts left st' ((H.test h1).trans h)).trans h1
    | some => exact h1

/-- The allowances of two searches, the second of which stops early: the same, or it doesn't matter any more, or enough in both. -/
def Ahead (over : Bool) (a b : Nat) (l : Option Left) : Prop := over = true ∨ a = b ∨ (a ≤ b ∧ l = none)

/-- How the walks of the two end. -/
def Level (over : Bool) (a b : Nat) (x y : Nat × Option Left) : Prop :=
  over = true ∨ (x.2.isNone = y.2.isNone ∧ (x.1 = y.1 ∨ (a ≠ b ∧ x.1 ≤ y.1 ∧ x.2 = none)))

theorem divisors_early (H : Idle π stop f) (s : Src) (r : Row) : ∀ (todo a b d : Nat) (st st' : σ), 2 ≤ d → π st = π st' →
    Ahead (stop st) a b (divisors never f s r a todo d st).2.2 →
    π (divisors never f s r a todo d st).1 = π (divisors stop f s r b todo d st').1 ∧
    Level (stop (divisors never f s r a todo d st).1) a b (divisors never f s r a todo d st).2 (divisors stop f s r b todo d st').2
  | 0, a, b, d, st, st', _, e, h => by
    unfold divisors at h ⊢
    exact ⟨e, h.imp_right fun h => ⟨rfl, (Nat.decEq a b).byCases .inl fun hn => .inr ⟨hn, h.elim (absurd · hn) (·.1), rfl⟩⟩⟩
  | todo + 1, a, b, d, st, st', hd, e, h => by
    by_cases hs : stop st = true
    · have h1 := divisors_idle H (any := never) s r a (todo + 1) d st hs hd
      have h2 := divisors_idle H (any := stop) s r b (todo + 1) d st' ((H.test e).symm.trans hs) hd
      exact ⟨h1.trans (e.trans h2.symm), .inl ((H.test h1).trans hs)⟩
    · have hs' : ¬ stop st' = true := fun h => hs ((H.test e).trans h)
      cases a with
      | zero =>
        rcases h with h | h | ⟨_, h⟩
        · exact absurd h hs
        · subst h; exact ⟨e, .inr ⟨rfl, .inl rfl⟩⟩
        · cases h
      | succ a =>
        cases b with
        | zero => exact absurd h fun h => h.elim hs fun h => h.elim nofun fun h => absurd h.1 (Nat.not_succ_le_zero _)
        | succ b =>
          have hn : ¬ never st = true := nofun
          rw [divisors, ite_eq_right hn] at h ⊢
          rw [divisors, ite_eq_right hs']
          refine (divisors_early H s r todo a b (d + 1) _ _ (Nat.le_succ_of_le hd) (H.step _ e) ?_).imp_right
            (Or.imp_right (And.imp_right (Or.imp_right fun h => ⟨fun e => h.1 (Nat.succ.inj e), h.2⟩)))
          rcases h with h | h | ⟨h, g⟩
          · exact absurd h hs
          · exact .inr (.inl (Nat.succ.inj h))
          · exact .inr (.inr ⟨Nat.le_of_succ_le_succ h, g⟩)

/-- **Two walks, one of which stops early, come to the same** in all that matters. -/
theorem walk_early (H : Idle π stop f) : ∀ (facts : List (Src × Row)) (a b : Nat) (st st' : σ), π st = π st' →
    Ahead (stop st) a b (walk never f facts a st).2.2 →
    π (walk never f facts a st).1 = π (walk stop f facts b st').1 ∧
    Level (stop (walk never f facts a st).1) a b (walk never f facts a st).2 (walk stop f facts b st').2
  | [], a, b, st, st', e, h => ⟨e, h.imp_right fun h => ⟨rfl, (Nat.decEq a b).byCases .inl fun hn => .inr ⟨hn, h.elim (absurd · hn) (·.1), rfl⟩⟩⟩
  | (s, r) :: facts, a, b, st, st', e, h => by
    have h' : Ahead (stop st) a b (divisors never f s r a (largest r - 1) 2 st).2.2 := by
      refine h.imp_right (Or.imp_right fun h => ⟨h.1, ?_⟩)
      have h := h.2
      unfold walk at h
      generalize divisors never f s r a (largest r - 1) 2 st = x at h ⊢
      obtain ⟨_, _, m⟩ := x
      cases m with
      | none => rfl
      | some => cases h
    have h1 := divisors_early H s r (largest r - 1) a b 2 st st' (Nat.le_refl _) e h'
    have hx : (walk never f ((s, r) :: facts) a st).2.2 = none → ∀ {x y}, divisors never f s r a (largest r - 1) 2 st = (x, y, none) →
        (walk never f facts y x).2.2 = none := fun h x y e => by unfold walk at h; rw [e] at h; exact h
    have hh : stop st = true ∨ a = b ∨ (walk never f ((s, r) :: facts) a st).2.2 = none := h.imp_right (Or.imp_right And.right)
    unfold walk
    generalize he : divisors never f s r a (largest r - 1) 2 st = x at h1 hx ⊢
    generalize divisors stop f s r b (largest r - 1) 2 st' = y at h1 ⊢
    obtain ⟨x, i, m⟩ := x
    obtain ⟨y, j, l⟩ := y
    obtain ⟨h1, h2⟩ := h1
    dsimp only at h1 h2
    by_cases hs : stop x = true
    · have hs' : stop y = true := (H.test h1).symm.trans hs
      have i1 := walk_idle H (any := never) facts i x hs
      have i2 := walk_idle H (any := stop) facts j y hs'
      cases m with
      | none =>
        cases l with
        | none => exact ⟨i1.trans (h1.trans i2.symm), .inl ((H.test i1).trans hs)⟩
        | some => exact ⟨i1.trans h1, .inl ((H.test i1).trans hs)⟩
      | some =>
        cases l with
        | none => exact ⟨h1.trans i2.symm, .inl hs⟩
        | some => exact ⟨h1, .inl hs⟩
    · rcases h2 with h2 | ⟨h2, h3⟩
      · exact absurd h2 hs
      · cases m with
        | none =>
          cases l with
          | some => cases h2
          | none =>
            rcases h3 with h3 | ⟨hn, h3, _⟩
            · subst h3
              exact (walk_early H facts i i x y h1 (.inr (.inl rfl))).imp_right (Or.imp_right (And.imp_right (Or.imp_right fun h => absurd rfl h.1)))
            · have hw := hx (hh.elim (fun h => absurd ((H.test (divisors_idle H s r a _ 2 st h (Nat.le_refl _))).trans h) (by rw [he]; exact hs))
                (·.elim (absurd · hn) id)) rfl
              exact (walk_early H facts i j x y h1 (.inr (.inr ⟨h3, hw⟩))).imp_right
                (Or.imp_right (And.imp_right (Or.imp_right fun h => ⟨hn, h.2⟩)))
        | some =>
          cases l with
          | none => cases h2
          | some =>
            rcases h3 with h3 | ⟨_, _, h3⟩
            · exact ⟨h1, .inr ⟨rfl, .inl h3⟩⟩
            · cases h3

end Walk

theorem or_none {α : Type} {a b : Option α} (h : (a <|> b) = none) : a = none ∧ b = none := by
  cases a with
  | none => exact ⟨rfl, h⟩
  | some => cases h

/-! ## Where the search is stuck -/

section Stuck

variable {lim : M51Retire.Limits} {n : Nat} {gs : List Con}

/-- A state without the two notes on what was left out. Everything that the search uses is in it. -/
def bare (st : State) : State := { st with full := false, spent := false }

theorem add_bare {a b : State} (e : bare a = bare b) (ps : List (Int × Src)) (d : Row → Nat) :
    bare (a.add lim n gs ps d) = bare (b.add lim n gs ps d) := by
  obtain ⟨l, f, c, ad, dm, ev, pk, u, v⟩ := a
  obtain ⟨l', f', c', ad', dm', ev', pk', u', v'⟩ := b
  cases e
  unfold State.add
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

theorem touch_bare {a b : State} (e : bare a = bare b) (ps : List (Int × Src)) : bare (a.touch ps) = bare (b.touch ps) := by
  obtain ⟨l, f, c, ad, dm, ev, pk, u, v⟩ := a
  obtain ⟨l', f', c', ad', dm', ev', pk', u', v'⟩ := b
  cases e
  rfl

theorem stuck_bare {a b : State} (e : bare a = bare b) : stuck lim a = stuck lim b := by
  have h1 : a.lines = b.lines := (congrArg State.lines e : (bare a).lines = (bare b).lines)
  have h2 : a.facts = b.facts := (congrArg State.facts e : (bare a).facts = (bare b).facts)
  unfold stuck
  rw [h1, h2]

/-- A division always needs a line. -/
theorem propose_longer {ls ls' : List Line} {ps : List (Int × Src)} {d : Nat} {s : Src} {r : Row} (hd : 2 ≤ d)
    (e : M51Retire.propose n gs ls ps (fun _ => d) = some (ls', s, r)) : ls.length < ls'.length := by
  unfold M51Retire.propose at e
  dsimp only at e
  obtain ⟨⟨l1, s1, r1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at h2
  rw [ite_eq_right (Nat.not_le.mpr hd)] at h2
  have h2 := M51Retire.push_length h2
  have h1 : ls.length ≤ l1.length := by
    split at h1
    · split at h1
      · cases h1; exact Nat.le_refl _
      · cases h1
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (M51Retire.push_length h1).symm)
  omega

/-- Without a way out, a full list has no room. -/
theorem no_room {st : State} (h : (!lim.dominance && !lim.evict && decide (lim.facts ≤ st.facts.length)) = true) (r : Row) :
    M51Retire.room lim (if lim.dominance then M51Retire.undominated r st.facts else st.facts) = none := by
  have h := Bool.and_eq_true_iff.mp h
  have g := Bool.and_eq_true_iff.mp h.1
  have hf : ¬ st.facts.length < lim.facts := Nat.not_lt.mpr (of_decide_eq_true h.2)
  unfold M51Retire.room
  rw [(Bool.not_eq_true' _).mp g.1, (Bool.not_eq_true' _).mp g.2]
  show (if st.facts.length < lim.facts then _ else _) = none
  rw [ite_eq_right hf]
  rfl

theorem propose_grows {ls ls' : List Line} {ps : List (Int × Src)} {d : Row → Nat} {s : Src} {r : Row}
    (e : M51Retire.propose n gs ls ps d = some (ls', s, r)) : ls.length ≤ ls'.length := by
  unfold M51Retire.propose at e
  dsimp only at e
  obtain ⟨⟨l1, s1, r1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp e
  have g : ls.length ≤ l1.length := by
    split at h1
    · split at h1
      · cases h1; exact Nat.le_refl _
      · cases h1
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (M51Retire.push_length h1).symm)
  dsimp only at h2
  split at h2
  · cases h2; exact g
  · have := M51Retire.push_length h2; omega

/-- **Where the search is stuck, a cut changes no fact and no line.** At most it notes that something was left out. -/
theorem stuck_add {st : State} (h : stuck lim st = true) (ps : List (Int × Src)) {d : Nat} (hd : 2 ≤ d) :
    bare (st.add lim n gs ps fun _ => d) = bare st := by
  unfold State.add
  split
  · rfl
  · rename_i lines s r hp
    have hl := propose_longer hd hp
    split
    · rfl
    · dsimp only
      split
      · rfl
      · rename_i left out hr
        split
        · rfl
        · rename_i ha
          exfalso
          rcases Bool.or_eq_true_iff.mp h with h | h
          · have := of_decide_eq_true h; omega
          · rw [no_room h r] at hr; cases hr

theorem stuck_idle : Idle bare (stuck lim) (keep n gs lim) where
  test := stuck_bare
  step _ e := add_bare e _ _
  idle _ _ _ h hd := stuck_add h _ hd

/-- What the bounds and the sums give from two states that are the same in all that matters. -/
def Near (x y : Option (Reply n gs) × Nat × State) : Prop := x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ bare x.2.2 = bare y.2.2

theorem bounds_near : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a b : State), bare a = bare b →
    Near (bounds lim n gs js fuel t a) (bounds lim n gs js fuel t b)
  | [], _, _, _, _, e => ⟨rfl, rfl, e⟩
  | j :: js, fuel, t, a, b, e => by
    unfold bounds
    dsimp only
    generalize t.bound j fuel = x
    obtain ⟨x, fuel⟩ := x
    cases x with
    | spent => exact ⟨rfl, rfl, e⟩
    | unbounded t =>
      dsimp only
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some => exact ⟨rfl, rfl, e⟩
      | none => exact bounds_near js fuel t _ _ e
    | bounded t r =>
      dsimp only
      have e := add_bare (lim := lim) (n := n) (gs := gs) (touch_bare e (t.parts r)) (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some => exact ⟨rfl, rfl, e⟩
      | none => exact bounds_near js fuel t _ _ e

theorem sums_near : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (a b : State), bare a = bare b →
    Near (sums lim n gs ds fuel t a) (sums lim n gs ds fuel t b)
  | [], _, _, _, _, e => ⟨rfl, rfl, e⟩
  | dir :: ds, fuel, t, a, b, e => by
    unfold sums
    dsimp only
    generalize Tab.bound _ fuel _ = x
    obtain ⟨x, fuel⟩ := x
    cases x with
    | spent => exact ⟨rfl, rfl, e⟩
    | unbounded t =>
      dsimp only
      generalize (Tab.corner _ n).bind (tryPoint n gs) = p
      cases p with
      | some => exact ⟨rfl, rfl, e⟩
      | none => exact sums_near ds fuel _ _ _ e
    | bounded t r =>
      dsimp only
      have e := add_bare (lim := lim) (n := n) (gs := gs) (touch_bare e (t.parts r)) (lowest (t.parts r)) M41Pair.common
      generalize (Tab.corner _ n).bind (tryPoint n gs) = p
      cases p with
      | some => exact ⟨rfl, rfl, e⟩
      | none => exact sums_near ds fuel _ _ _ e

/-- The archive never gets shorter, and without a way out the facts don't get fewer. So a search that is stuck stays so. -/
theorem stuck_kept : Kept lim n gs fun st => stuck lim st = true where
  touch st ps h := by
    have : (st.touch ps).facts.length = st.facts.length := List.length_map ..
    unfold stuck at h ⊢
    rw [this]; exact h
  add st ps d h := by
    unfold State.add
    split
    · exact h
    · rename_i lines s r hp
      split
      · exact h
      · dsimp only
        split
        · exact h
        · rename_i left out hr
          split
          · exact h
          · rcases Bool.or_eq_true_iff.mp h with h | h
            · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (Nat.le_trans (of_decide_eq_true h) (propose_grows hp))))
            · rw [no_room h r] at hr; cases hr

end Stuck

/-! ## The second part -/

section Rounds

variable {lim : M51Retire.Limits} {n : Nat} {gs : List Con} {stop : State → Bool}

/-- **What step M51's operations keep, this search keeps**, whenever it stops trying divisors. -/
theorem rounds_keeps {P : State → Prop} (H : Kept lim n gs P) : ∀ (k fuel allow : Nat) (left : Option Left) (st : State), P st →
    P (rounds n gs lim stop k fuel allow left st).last
  | 0, _, _, _, _, h => h
  | k + 1, fuel, allow, left, st, h => by
    unfold rounds
    split
    · exact h
    · exact h
    · split
      · exact h
      · split
        · rename_i e; exact (congrArg (fun x => P x.2.2) e).mp (M51Retire.bounds_keeps H _ _ _ _ h)
        · rename_i e
          have h1 := (congrArg (fun x => P x.2.2) e).mp (M51Retire.bounds_keeps H _ _ _ _ h)
          split
          · rename_i e; exact (congrArg (fun x => P x.2.2) e).mp (M51Retire.sums_keeps H _ _ _ _ h1)
          · rename_i e
            have h2 := (congrArg (fun x => P x.2.2) e).mp (M51Retire.sums_keeps H _ _ _ _ h1)
            have h3 := walk_keeps (stop := stop) (f := keep n gs lim) (fun st c h => H.add st c.1 (fun _ => c.2) h) (st.facts.map Fact.pair) allow _ h2
            dsimp only
            split
            · exact h3
            · exact rounds_keeps H k _ _ _ _ h3

/-- **The evidence is whole at the end**: step M23's check accepts the archive, and each active fact is the row of its source there. -/
theorem rounds_good {k fuel allow : Nat} {left : Option Left} {st : State} (h : Good n gs st) : Good n gs (rounds n gs lim stop k fuel allow left st).last :=
  rounds_keeps M51Retire.good_kept k fuel allow left st h

/-- **The limit of the active facts holds at every moment**, by itself. More guards than the limit are the only exception. -/
theorem rounds_live {k fuel allow : Nat} {left : Option Left} {st : State} {b : Nat} (hb : lim.facts ≤ b) (h : st.facts.length ≤ st.peak ∧ st.peak ≤ b) :
    (rounds n gs lim stop k fuel allow left st).last.facts.length ≤ (rounds n gs lim stop k fuel allow left st).last.peak ∧
      (rounds n gs lim stop k fuel allow left st).last.peak ≤ b :=
  rounds_keeps (P := fun s => s.facts.length ≤ s.peak ∧ s.peak ≤ b)
    ⟨fun s ps h => ⟨by show (s.facts.map _).length ≤ _; rw [List.length_map]; exact h.1, h.2⟩, fun s ps d h => by
      rcases M51Retire.add_cases (lim := lim) (n := n) (gs := gs) s ps d with ⟨_, e2, e3⟩ | ⟨_, _, _, left, _, _, hl, _, _, e2, e3⟩
      · rw [e2, e3]; exact h
      · rw [e2, e3, List.length_append]
        exact ⟨Nat.le_max_right _ _, Nat.max_le.mpr ⟨h.2, Nat.le_trans hl hb⟩⟩⟩ k fuel allow left st h

/-- **So does the limit of the archive.** -/
theorem rounds_archive {k fuel allow : Nat} {left : Option Left} {st : State} (h : st.lines.length ≤ lim.archive) :
    (rounds n gs lim stop k fuel allow left st).last.lines.length ≤ lim.archive :=
  rounds_keeps (P := fun s => s.lines.length ≤ lim.archive) ⟨fun _ _ h => h, fun s ps d h => by
    rcases M51Retire.add_cases (lim := lim) (n := n) (gs := gs) s ps d with ⟨e1, _, _⟩ | ⟨_, _, _, _, _, _, _, ha, e1, _, _⟩
    · rw [e1]; exact h
    · rw [e1]; exact ha⟩ k fuel allow left st h

/-- **And that of the divisors.** -/
theorem rounds_divisors : ∀ (k fuel allow : Nat) (left : Option Left) (st : State), (rounds n gs lim stop k fuel allow left st).divisors ≤ allow
  | 0, _, _, _, _ => Nat.le_refl _
  | k + 1, fuel, allow, left, st => by
    unfold rounds
    split
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · split
          · exact Nat.le_refl _
          · dsimp only
            split
            · exact walk_left ..
            · exact Nat.le_trans (rounds_divisors k _ _ _ _) (walk_left ..)

/-- What was left out stays noted. -/
theorem rounds_some (m : Left) : ∀ (k fuel allow : Nat) (st : State), (rounds n gs lim stop k fuel allow (some m) st).left = some m
  | 0, _, _, _ => rfl
  | k + 1, fuel, allow, st => by
    unfold rounds
    split
    · rfl
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · dsimp only
            split
            · rfl
            · exact rounds_some m k _ _ _

theorem rounds_none {k fuel allow : Nat} {left : Option Left} {st : State} (h : (rounds n gs lim stop k fuel allow left st).left = none) : left = none := by
  cases left with
  | none => rfl
  | some m => rw [rounds_some] at h; cases h

/-- **If no divisor was left out, these are step M51's rounds.** -/
theorem rounds_whole : ∀ (k fuel allow : Nat) (left : Option Left) (st : State), (rounds n gs lim stop k fuel allow left st).left = none →
    let d := rounds n gs lim stop k fuel allow left st
    (⟨d.found, d.rounds, d.pivots, d.last⟩ : M51Retire.Done n gs) = M51Retire.rounds lim n gs k fuel st
  | 0, _, _, _, _, _ => rfl
  | k + 1, fuel, allow, left, st, h => by
    unfold rounds at h ⊢
    unfold M51Retire.rounds
    generalize (start n (st.facts.map Fact.pair)).settle fuel = c at h ⊢
    obtain ⟨c, fuel⟩ := c
    cases c with
    | spent => rfl
    | clash => rfl
    | reached t =>
      dsimp only at h ⊢
      generalize (t.corner n).bind (tryPoint n gs) = p at h ⊢
      cases p with
      | some => rfl
      | none =>
        dsimp only at h ⊢
        generalize bounds lim n gs (List.range n) fuel t st = x at h ⊢
        obtain ⟨o, f, s⟩ := x
        cases o with
        | some => rfl
        | none =>
          dsimp only at h ⊢
          generalize sums lim n gs (directions {} n) f t s = x at h ⊢
          obtain ⟨o, f, s⟩ := x
          cases o with
          | some => rfl
          | none =>
            dsimp only at h ⊢
            have hw := walk_whole (stop := stop) (f := keep n gs lim) (st.facts.map Fact.pair) allow s
            have hg : (walk stop (keep n gs lim) (st.facts.map Fact.pair) allow s).2.2 = none := by
              split at h
              · exact (or_none h).2
              · exact (or_none (rounds_none h)).2
            replace hw : _ = (cuts (st.facts.map Fact.pair)).foldl (fun st (parts, d) => st.add lim n gs parts fun _ => d) s := hw hg
            rw [← hw]
            split
            · rfl
            · rename_i ha
              rw [ite_eq_right ha] at h
              exact rounds_whole k f _ _ _ h

/-- An exclusion or a point, with its evidence. -/
def answer : M51Retire.Found n gs → Option (Reply n gs)
  | .replied (.stopped _) => none
  | .replied r => some r
  | .archive => none

theorem answer_quiet (st : State) : answer (quiet n gs st) = none := by
  unfold quiet
  split <;> rfl

/-- The same end, but for the reason of a stop and the divisors. -/
def Alike (d e : Done (M51Retire.Found n gs) State) : Prop :=
  answer d.found = answer e.found ∧ d.rounds = e.rounds ∧ d.pivots = e.pivots ∧ bare d.last = bare e.last

/-- **The early stop loses no answer, with any allowance.** `a` and `b` are the divisors that are left. They may differ if the search is stuck, or if `a` is
enough. -/
theorem rounds_early : ∀ (k fuel a b : Nat) (l m : Option Left) (st st' : State), bare st = bare st' →
    Ahead (stuck lim st) a b (rounds n gs lim never k fuel a l st).left →
    Alike (rounds n gs lim never k fuel a l st) (rounds n gs lim (stuck lim) k fuel b m st')
  | 0, _, _, _, _, _, _, _, e, _ => ⟨rfl, rfl, rfl, e⟩
  | k + 1, fuel, a, b, l, m, st, st', e, h => by
    have h1 : st'.lines = st.lines := (congrArg State.lines e : (bare st).lines = (bare st').lines).symm
    have h2 : st'.facts = st.facts := (congrArg State.facts e : (bare st).facts = (bare st').facts).symm
    have h3 : st'.added = st.added := (congrArg State.added e : (bare st).added = (bare st').added).symm
    unfold rounds at h ⊢
    rw [h1, h2, h3]
    generalize (start n (st.facts.map Fact.pair)).settle fuel = c at h ⊢
    obtain ⟨c, fuel⟩ := c
    cases c with
    | spent => exact ⟨rfl, rfl, rfl, e⟩
    | clash => exact ⟨rfl, rfl, rfl, e⟩
    | reached t =>
      dsimp only at h ⊢
      generalize (t.corner n).bind (tryPoint n gs) = p at h ⊢
      cases p with
      | some => exact ⟨rfl, rfl, rfl, e⟩
      | none =>
        dsimp only at h ⊢
        have hb := bounds_near (lim := lim) (n := n) (gs := gs) (List.range n) fuel t st st' e
        have hk := M51Retire.bounds_keeps (lim := lim) (n := n) (gs := gs) stuck_kept (List.range n) fuel t st
        generalize bounds lim n gs (List.range n) fuel t st = x at h hb hk ⊢
        generalize bounds lim n gs (List.range n) fuel t st' = y at hb ⊢
        obtain ⟨o, f, s⟩ := x
        obtain ⟨o', f', s'⟩ := y
        obtain ⟨g1, g2, g3⟩ := hb
        dsimp only at g1 g2 g3 hk
        subst g1 g2
        cases o with
        | some => exact ⟨rfl, rfl, rfl, g3⟩
        | none =>
          dsimp only at h ⊢
          have hb := sums_near (lim := lim) (n := n) (gs := gs) (directions {} n) f t s s' g3
          have hk := fun h => M51Retire.sums_keeps (lim := lim) (n := n) (gs := gs) stuck_kept (directions {} n) f t s (hk h)
          clear g3
          generalize sums lim n gs (directions {} n) f t s = x at h hb hk ⊢
          generalize sums lim n gs (directions {} n) f t s' = y at hb ⊢
          obtain ⟨o, f, s⟩ := x
          obtain ⟨o', f', s'⟩ := y
          obtain ⟨g1, g2, g3⟩ := hb
          dsimp only at g1 g2 g3 hk
          subst g1 g2
          cases o with
          | some => exact ⟨rfl, rfl, rfl, g3⟩
          | none =>
            dsimp only at h ⊢
            have hw := walk_early (stuck_idle (lim := lim) (n := n) (gs := gs)) (st.facts.map Fact.pair) a b s s' g3 (by
              rcases h with h | h | ⟨h, g⟩
              · exact .inl (hk h)
              · exact .inr (.inl h)
              · refine .inr (.inr ⟨h, ?_⟩)
                split at g
                · exact (or_none g).2
                · exact (or_none (rounds_none g)).2)
            have hk' := walk_keeps (stop := never) (f := keep n gs lim) (P := fun st => stuck lim st = true)
              (fun st c h => stuck_kept.add st c.1 (fun _ => c.2) h) (st.facts.map Fact.pair) a s
            generalize walk never (keep n gs lim) (st.facts.map Fact.pair) a s = x at h hw hk' ⊢
            generalize walk (stuck lim) (keep n gs lim) (st.facts.map Fact.pair) b s' = y at hw ⊢
            obtain ⟨x, i, u⟩ := x
            obtain ⟨y, j, v⟩ := y
            obtain ⟨g1, g2⟩ := hw
            dsimp only at g1 g2 h hk' ⊢
            have h4 : y.added = x.added := (congrArg State.added g1 : (bare x).added = (bare y).added).symm
            rw [h4]
            by_cases hs : x.added = st.added
            · rw [ite_eq_left hs, ite_eq_left hs]
              exact ⟨(answer_quiet _).trans (answer_quiet _).symm, rfl, rfl, g1⟩
            · rw [ite_eq_right hs] at h ⊢
              rw [ite_eq_right hs]
              refine rounds_early k f i j _ _ x y g1 ?_
              rcases g2 with g2 | ⟨_, g2 | ⟨hn, g2, _⟩⟩
              · exact .inl g2
              · exact .inr (.inl g2)
              · rcases h with h | h | ⟨_, h⟩
                · exact .inl (hk' (hk h))
                · exact absurd h hn
                · exact .inr (.inr ⟨g2, h⟩)

end Rounds

/-! ## The first part -/

section Opening

variable {limit : Nat} {n : Nat} {gs : List Con} {stop : M30Bound.State → Bool}

/-- What the search uses of a state of step M30. -/
def core (st : M30Bound.State) : List Line × List (Src × Row) := (st.lines, st.facts)

theorem add_core {a b : M30Bound.State} (e : core a = core b) (ps : List (Int × Src)) (d : Row → Nat) :
    core (a.add n gs limit ps d) = core (b.add n gs limit ps d) := by
  obtain ⟨l, f, u⟩ := a
  obtain ⟨l', f', u'⟩ := b
  cases e
  unfold M30Bound.State.add
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem opening_idle : Idle core (fun st => decide (limit ≤ st.facts.length)) (M46Allow.keep n gs limit) where
  test {a b} e := by rw [show a.facts = b.facts from congrArg Prod.snd e]
  step _ e := add_core e _ _
  idle _ _ _ h _ := Prod.ext (M46Allow.keep_full _ (of_decide_eq_true h)).2 (M46Allow.keep_full _ (of_decide_eq_true h)).1

def Near₁ (x y : (Reply n gs ⊕ M30Bound.State) × Nat) : Prop :=
  match x, y with
  | (.inl r, f), (.inl q, g) => r = q ∧ f = g
  | (.inr a, f), (.inr b, g) => core a = core b ∧ f = g
  | _, _ => False

theorem bounds_near₁ : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a b : M30Bound.State), core a = core b →
    Near₁ (M30Bound.bounds n gs limit js fuel t a) (M30Bound.bounds n gs limit js fuel t b)
  | [], _, _, _, _, e => ⟨e, rfl⟩
  | j :: js, fuel, t, a, b, e => by
    unfold M30Bound.bounds
    dsimp only
    generalize t.bound j fuel = x
    obtain ⟨x, fuel⟩ := x
    cases x with
    | spent => exact ⟨rfl, rfl⟩
    | unbounded t =>
      dsimp only
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some => exact ⟨rfl, rfl⟩
      | none => exact bounds_near₁ js fuel t _ _ e
    | bounded t r =>
      dsimp only
      have e := add_core (n := n) (gs := gs) (limit := limit) e (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some => exact ⟨rfl, rfl⟩
      | none => exact bounds_near₁ js fuel t _ _ e

/-- `before` on two states that are the same in all that matters. -/
def Near₂ (x y : M46Allow.Before n gs) : Prop :=
  match x, y with
  | .done r f, .done q g => r = q ∧ f = g
  | .go a f, .go b g => core a = core b ∧ f = g
  | _, _ => False

theorem before_near {fuel : Nat} {a b : M30Bound.State} (e : core a = core b) :
    Near₂ (M46Allow.before n gs limit fuel a) (M46Allow.before n gs limit fuel b) := by
  have h1 : a.lines = b.lines := congrArg Prod.fst e
  have h2 : a.facts = b.facts := congrArg Prod.snd e
  unfold M46Allow.before
  rw [h1, h2]
  generalize (start n b.facts).settle fuel = c
  obtain ⟨c, fuel⟩ := c
  cases c with
  | spent => exact ⟨rfl, rfl⟩
  | clash => exact ⟨rfl, rfl⟩
  | reached t =>
    dsimp only
    generalize (t.corner n).bind (tryPoint n gs) = p
    cases p with
    | some => exact ⟨rfl, rfl⟩
    | none =>
      dsimp only
      have h := bounds_near₁ (n := n) (gs := gs) (limit := limit) (List.range n) fuel t a b e
      generalize M30Bound.bounds n gs limit (List.range n) fuel t a = x at h ⊢
      generalize M30Bound.bounds n gs limit (List.range n) fuel t b = y at h ⊢
      obtain ⟨x, f⟩ := x
      obtain ⟨y, g⟩ := y
      cases x <;> cases y <;> exact h

theorem opening_divisors : ∀ (k fuel allow : Nat) (left : Option Left) (st : M30Bound.State),
    (opening n gs limit stop k fuel allow left st).divisors ≤ allow
  | 0, _, _, _, _ => Nat.le_refl _
  | k + 1, fuel, allow, left, st => by
    unfold opening
    split
    · exact Nat.le_refl _
    · dsimp only
      split
      · exact walk_left ..
      · exact Nat.le_trans (opening_divisors k _ _ _ _) (walk_left ..)

theorem opening_some (m : Left) : ∀ (k fuel allow : Nat) (st : M30Bound.State), (opening n gs limit stop k fuel allow (some m) st).left = some m
  | 0, _, _, _ => rfl
  | k + 1, fuel, allow, st => by
    unfold opening
    split
    · rfl
    · dsimp only
      split
      · rfl
      · exact opening_some m k _ _ _

theorem opening_none {k fuel allow : Nat} {left : Option Left} {st : M30Bound.State} (h : (opening n gs limit stop k fuel allow left st).left = none) :
    left = none := by
  cases left with
  | none => rfl
  | some m => rw [opening_some] at h; cases h

/-- **If no divisor was left out, these are step M30's rounds.** -/
theorem opening_whole : ∀ (k fuel allow : Nat) (left : Option Left) (st : M30Bound.State), (opening n gs limit stop k fuel allow left st).left = none →
    let d := opening n gs limit stop k fuel allow left st
    (d.found, d.rounds, d.pivots, d.last.facts.length) = M30Bound.rounds n gs limit k fuel st
  | 0, _, _, _, _, _ => rfl
  | k + 1, fuel, allow, left, st, h => by
    unfold opening at h ⊢
    rw [M46Allow.old_succ]
    generalize M46Allow.before n gs limit fuel st = b at h ⊢
    cases b with
    | done => rfl
    | go s f =>
      dsimp only at h ⊢
      have hw := walk_whole (stop := stop) (f := M46Allow.keep n gs limit) st.facts allow s (by
        split at h
        · exact (or_none h).2
        · exact (or_none (opening_none h)).2)
      rw [← hw]
      split
      · rfl
      · rename_i ha
        rw [ite_eq_right ha] at h
        exact opening_whole k f _ _ _ h

def answer₁ : Reply n gs → Option (Reply n gs)
  | .stopped _ => none
  | r => some r

theorem length_kept (ps : List (Int × Src)) (d : Row → Nat) (st : M30Bound.State) (h : limit ≤ st.facts.length) :
    limit ≤ (st.add n gs limit ps d).facts.length := by
  unfold M30Bound.State.add
  dsimp only
  split
  · exact h
  · split
    · exact h
    · exact h

/-- The list of facts gets no shorter before the cuts. -/
theorem before_length {fuel : Nat} {st st' : M30Bound.State} {f : Nat} (h : limit ≤ st.facts.length)
    (e : M46Allow.before n gs limit fuel st = .go st' f) : limit ≤ st'.facts.length := by
  have hb : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (st : M30Bound.State), limit ≤ st.facts.length → ∀ {st' f},
      M30Bound.bounds n gs limit js fuel t st = (.inr st', f) → limit ≤ st'.facts.length := by
    intro js
    induction js with
    | nil => intro _ _ _ h _ _ e; cases e; exact h
    | cons j js ih =>
      intro fuel t st h st' f e
      unfold M30Bound.bounds at e
      dsimp only at e
      split at e
      · cases e
      · split at e
        · cases e
        · exact ih _ _ _ h e
      · split at e
        · cases e
        · exact ih _ _ _ (length_kept _ _ _ h) e
  unfold M46Allow.before at e
  split at e
  · cases e
  · cases e
  · split at e
    · cases e
    · split at e
      · cases e
      · rename_i hx; cases e; exact hb _ _ _ _ h hx

/-- **The early stop loses no answer of the first part, with any allowance.** Where the allowance is enough, it also leaves at least as much of it. -/
theorem opening_early : ∀ (k fuel a b : Nat) (l m : Option Left) (st st' : M30Bound.State), core st = core st' →
    Ahead (decide (limit ≤ st.facts.length)) a b (opening n gs limit never k fuel a l st).left →
    let d := opening n gs limit never k fuel a l st
    let e := opening n gs limit (fun st => decide (limit ≤ st.facts.length)) k fuel b m st'
    answer₁ d.found = answer₁ e.found ∧ d.rounds = e.rounds ∧ d.pivots = e.pivots ∧ core d.last = core e.last ∧
      (a ≤ b → d.left = none → d.divisors ≤ e.divisors)
  | 0, _, _, _, _, _, _, _, e, _ => ⟨rfl, rfl, rfl, e, fun h _ => h⟩
  | k + 1, fuel, a, b, l, m, st, st', e, h => by
    have h2 : st'.facts = st.facts := (congrArg Prod.snd e).symm
    have hb := before_near (n := n) (gs := gs) (limit := limit) (fuel := fuel) e
    have hk := fun s f => before_length (n := n) (gs := gs) (limit := limit) (fuel := fuel) (st := st) (st' := s) (f := f)
    unfold opening at h ⊢
    rw [h2]
    generalize M46Allow.before n gs limit fuel st = x at h hb hk ⊢
    generalize M46Allow.before n gs limit fuel st' = y at hb ⊢
    cases x with
    | done r f =>
      cases y with
      | go => exact hb.elim
      | done => obtain ⟨rfl, rfl⟩ := hb; exact ⟨rfl, rfl, rfl, e, fun h _ => h⟩
    | go s f =>
      cases y with
      | done => exact hb.elim
      | go s' f' =>
        obtain ⟨hc, rfl⟩ := hb
        have hk := fun h => hk s f h rfl
        dsimp only at h ⊢
        have hn : ∀ {o : Prop} [Decidable o] {x y : Done (Reply n gs) M30Bound.State} {w : Option Left}, (if o then x else y).left = none →
            (x.left = none → w = none) → (y.left = none → w = none) → w = none := fun h f g => by
            split at h <;> first | exact f h | exact g h
        have hw := walk_early (opening_idle (limit := limit) (n := n) (gs := gs)) st.facts a b s s' hc (by
          rcases h with h | h | ⟨h, g⟩
          · exact .inl (decide_eq_true (hk (of_decide_eq_true h)))
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨h, hn g (fun h => (or_none h).2) fun h => (or_none (opening_none h)).2⟩))
        have hl : a ≤ b → (walk never (M46Allow.keep n gs limit) st.facts a s).2.2 = none → (walk never (M46Allow.keep n gs limit) st.facts a s).2.1 ≤
            (walk (fun st : M30Bound.State => decide (limit ≤ st.facts.length)) (M46Allow.keep n gs limit) st.facts b s').2.1 := fun hab hn => by
          have h1 := (walk_cuts (stop := never) (f := M46Allow.keep n gs limit) st.facts a s).2 hn
          have h2 := (walk_cuts (stop := fun st : M30Bound.State => decide (limit ≤ st.facts.length)) (f := M46Allow.keep n gs limit) st.facts b s').1
          omega
        have hs' := walk_keeps (stop := never) (f := M46Allow.keep n gs limit) (P := fun st => limit ≤ st.facts.length)
          (fun st c h => length_kept c.1 (fun _ => c.2) st h) st.facts a s
        generalize walk never (M46Allow.keep n gs limit) st.facts a s = x at h hw hl hs' ⊢
        generalize walk (fun st : M30Bound.State => decide (limit ≤ st.facts.length)) (M46Allow.keep n gs limit) st.facts b s' = y at hw hl ⊢
        obtain ⟨hw, g2⟩ := hw
        have h4 : y.1.facts = x.1.facts := (congrArg Prod.snd hw).symm
        rw [h4]
        by_cases hs : x.1.facts.length = st.facts.length
        · rw [ite_eq_left hs, ite_eq_left hs]
          exact ⟨rfl, rfl, rfl, e, fun hab h => hl hab (or_none h).2⟩
        · rw [ite_eq_right hs] at h ⊢
          rw [ite_eq_right hs]
          have ih := opening_early k f x.2.1 y.2.1 (l <|> x.2.2) (m <|> y.2.2) x.1 y.1 hw (by
            rcases g2 with g2 | ⟨_, g2 | ⟨hn, g2, _⟩⟩
            · exact .inl g2
            · exact .inr (.inl g2)
            · rcases h with h | h | ⟨_, h⟩
              · exact .inl (decide_eq_true (hs' (hk (of_decide_eq_true h))))
              · exact absurd h hn
              · exact .inr (.inr ⟨g2, h⟩))
          exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, fun hab h => ih.2.2.2.2 (hl hab (or_none (opening_none h)).2) h⟩

end Opening

/-! ## The finder and the steps before -/

section Agreement

variable {lim : Limits} {n : Nat} {gs : List Con}

/-- **The divisors never pass their limit**: the one for both parts, or the two together. -/
theorem find_divisors : (find n gs lim).2.1.divisors ≤ lim.divisors + lim.second.getD 0 := by
  have h1 : (first n gs lim).divisors ≤ lim.divisors := opening_divisors ..
  have h2 : lim.given (first n gs lim) ≤ (first n gs lim).divisors + lim.second.getD 0 := by
    unfold Limits.given
    cases lim.second with
    | none => exact Nat.le_refl _
    | some => exact Nat.le_add_left _ _
  unfold find
  dsimp only
  split
  · dsimp only; omega
  · dsimp only; omega

theorem first_whole (h : (first n gs lim).left = none) :
    ((first n gs lim).found, (⟨lim.rounds - (first n gs lim).rounds, lim.pivots - (first n gs lim).pivots, (first n gs lim).last.facts.length⟩ : Work)) =
      M51Retire.first lim.toLimits n gs := by
  have e := opening_whole lim.rounds lim.pivots lim.divisors none (M46Allow.initial gs) h
  have hf : M51Retire.first lim.toLimits n gs = (let (r, k, fuel, facts) := M30Bound.rounds n gs lim.facts lim.rounds lim.pivots (M46Allow.initial gs);
    (r, ⟨lim.rounds - k, lim.pivots - fuel, facts⟩)) := rfl
  rw [hf, ← e]
  rfl

theorem conclude_none {d : Done (M51Retire.Found n gs) State} (h : d.left = none) : conclude d = .whole d.found := by
  obtain ⟨r, _, _, _, l, _⟩ := d
  cases h
  cases r with
  | archive => rfl
  | replied r => cases r <;> rfl

/-- **If no divisor was left out, this is step M51's finder**: the same reply with the same evidence, the same work, and the same state at the end. -/
theorem find_whole (h₁ : (first n gs lim).left = none) (h₂ : (after n gs lim).left = none) :
    (find n gs lim).1 = .whole (M51Retire.find lim.toLimits n gs).1 ∧ (find n gs lim).2.1.toWork = (M51Retire.find lim.toLimits n gs).2.1 ∧
      (find n gs lim).2.2.map Done.last = (M51Retire.find lim.toLimits n gs).2.2 := by
  have e := first_whole h₁
  have g : (⟨(after n gs lim).found, (after n gs lim).rounds, (after n gs lim).pivots, (after n gs lim).last⟩ : M51Retire.Done n gs) =
      M51Retire.after lim.toLimits n gs := by
    unfold M51Retire.after
    rw [← e]
    exact rounds_whole _ _ _ _ _ h₂
  unfold find M51Retire.find
  rw [← e, ← g]
  dsimp only
  rw [show later n gs lim (first n gs lim) = after n gs lim from rfl]
  generalize first n gs lim = d
  obtain ⟨r, _, _, _, _, _⟩ := d
  cases r with
  | excluded | point => exact ⟨rfl, rfl, rfl⟩
  | stopped => exact ⟨conclude_none h₂, rfl, rfl⟩

/-- An exclusion or a point, with its evidence. -/
def Found.answer : Found n gs → Option (Reply n gs)
  | .whole f => M63Joined.answer f
  | .short .. => none

theorem answer_conclude (d : Done (M51Retire.Found n gs) State) : (conclude d).answer = answer d.found := by
  obtain ⟨r, _, _, _, l, _⟩ := d
  cases l with
  | none => rw [conclude_none rfl]; rfl
  | some => cases r with
    | archive => rfl
    | replied r => cases r <;> rfl

/-- **The early stop loses no answer** where the allowance is enough without it, or where the second part has an allowance of its own, however small. The search
has the same exclusion or point then, with the same evidence, or it stops as well, after as many rounds and simplex steps. **The condition is needed**: with one
small allowance for both parts, the divisors that the first part saves go to the second, and that can lose an answer (`M63Tests.saved`). -/
theorem find_early (h : lim.early = .sound) (hs : lim.second.isSome = true ∨
      (first n gs { lim with early := .never }).left = none ∧ (after n gs { lim with early := .never }).left = none) :
    (find n gs lim).1.answer = (find n gs { lim with early := .never }).1.answer ∧
      (find n gs lim).2.1.toWork = (find n gs { lim with early := .never }).2.1.toWork := by
  obtain ⟨l, dv, sc, e⟩ := lim
  cases h
  obtain ⟨g1, g2, g3, g4, g5⟩ := opening_early (n := n) (gs := gs) (limit := l.facts) l.rounds l.pivots dv dv none none (M46Allow.initial gs) _ rfl
    (.inr (.inl rfl))
  have ga : Alike (after n gs ⟨l, dv, sc, .never⟩) (after n gs ⟨l, dv, sc, .sound⟩) := by
    unfold after later Limits.given
    dsimp only
    have : (first n gs ⟨l, dv, sc, .never⟩).pivots = (first n gs ⟨l, dv, sc, .sound⟩).pivots := g3
    rw [this]
    refine rounds_early _ _ _ _ _ _ _ _ rfl ?_
    cases sc with
    | some => exact .inr (.inl rfl)
    | none =>
      rcases hs with hs | ⟨h₁, h₂⟩
      · cases hs
      · refine .inr (.inr ⟨g5 (Nat.le_refl _) h₁, ?_⟩)
        rw [← this]
        exact h₂
  obtain ⟨a1, a2, a3, a4⟩ := ga
  have a4 : (after n gs ⟨l, dv, sc, .never⟩).last.facts = (after n gs ⟨l, dv, sc, .sound⟩).last.facts :=
    (congrArg State.facts a4 : (bare _).facts = (bare _).facts)
  replace g1 : answer₁ (first n gs ⟨l, dv, sc, .never⟩).found = answer₁ (first n gs ⟨l, dv, sc, .sound⟩).found := g1
  replace g2 : (first n gs ⟨l, dv, sc, .never⟩).rounds = (first n gs ⟨l, dv, sc, .sound⟩).rounds := g2
  replace g3 : (first n gs ⟨l, dv, sc, .never⟩).pivots = (first n gs ⟨l, dv, sc, .sound⟩).pivots := g3
  replace g4 : (first n gs ⟨l, dv, sc, .never⟩).last.facts = (first n gs ⟨l, dv, sc, .sound⟩).last.facts := congrArg Prod.snd g4
  unfold find
  dsimp only
  rw [show ∀ e, later n gs ⟨l, dv, sc, e⟩ (first n gs ⟨l, dv, sc, e⟩) = after n gs ⟨l, dv, sc, e⟩ from fun _ => rfl,
    show ∀ e, later n gs ⟨l, dv, sc, e⟩ (first n gs ⟨l, dv, sc, e⟩) = after n gs ⟨l, dv, sc, e⟩ from fun _ => rfl, g2, g3, g4, a2, a3, a4]
  generalize (first n gs ⟨l, dv, sc, .never⟩).found = x at g1 ⊢
  generalize (first n gs ⟨l, dv, sc, .sound⟩).found = y at g1 ⊢
  cases x <;> cases y <;> first
    | exact ⟨(answer_conclude _).trans (a1.symm.trans (answer_conclude _).symm), rfl⟩
    | (cases g1; exact ⟨rfl, rfl⟩)
    | (cases g1; done)

/-- **An answer of the first part stays**, with its evidence and its work, whatever the second part would do. -/
theorem find_keeps (h : (first n gs lim).found.excludes = true ∨ (first n gs lim).found.solves = true) :
    (find n gs lim).1 = .whole (.replied (first n gs lim).found) ∧ (find n gs lim).2.2 = none := by
  unfold find
  dsimp only
  generalize (first n gs lim).found = r at h ⊢
  cases r with
  | excluded | point => exact ⟨rfl, rfl⟩
  | stopped => cases h with | inl h => cases h | inr h => cases h

end Agreement

/-! ## What a reply says -/

section Request

variable {n : Nat} {gs : List Con}

def Found.excludes : Found n gs → Bool
  | .whole f => f.excludes
  | .short .. => false

def Found.solves : Found n gs → Bool
  | .whole f => f.solves
  | .short .. => false

theorem Found.unsolvable {f : Found n gs} (h : f.excludes = true) (y : List Nat) : ¬ Sol gs y := match f, h with
  | .whole _, h => M51Retire.Found.unsolvable h y

theorem Found.solvable {f : Found n gs} (h : f.solves = true) : ∃ y : List Nat, y.length = n ∧ Sol gs y := match f, h with
  | .whole _, h => M51Retire.Found.solvable h

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {lim : Limits}

/-- The finder on the guards of a request, for any value. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) := find (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 lim

/-- The finder on the rows of one requested value. -/
def seekValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) := find (valueSystem ρ e v).1 (valueSystem ρ e v).2 lim

/-- **An exclusion is one of the original term.** -/
theorem seek_excl (h : (seek lim ρ e).1.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Found.unsolvable h y hy

theorem seekValue_excl (h : (seekValue lim ρ e v).1.excludes = true) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨y, _, hy⟩ := valueSystem_sol hv hd
  Found.unsolvable h y hy

/-- **A point is a result**, in the grammar of step M26. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek lim ρ e).1.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Found.solvable h)

end Request

end Cleap.Bridge.M63Joined
