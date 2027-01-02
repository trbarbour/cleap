import Cleap.Bridge.M221Resume

/-!
# Cleap.Bridge.M232Inside: a second search that begins inside the first one's divisions (step M232)

doc/TASK-LEAN-AFTER-1702.md M232; doc/reports/REPORT-M232.md. Step M221's second search begins where the first one tried its first division. The divisions of that round are the next thing that both do, and most of them are the same.

* `run`, `run_walk`: the divisions of a round as one loop over places (`At`).
* `upTo`: the first search's divisions, as long as a state shows nothing that the second search's limits would change. `upTo_self`: the first search goes on from there, and nothing is done twice.
* `follow`: whether another order of the facts gives the same divisions so far. It compares the facts' rows **and their sources**, so that the evidence is the same too.
* `upTo_run`: **the safe rule.** The same divisions in the same order, few enough of them, and a state that fits: then the second search's divisions go on from that state, with the same result.
* `findFrom`, `findFrom_same`, `look`, `look_same`: the second search from there, and the command's two searches so. They give the command's answer.
* `arrive_again`: the rule for the work before the divisions of a later round. It asks for the same state.

Each condition is needed (`Cleap/Tests/M232Tests.lean`).

**Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M232Inside
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M46Allow (Cut largest cut)
open Cleap.Bridge.M63Joined (Left walk divisors)
open Cleap.Bridge.M83Sums (Engine)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M175Order (Order runBy)
open Cleap.Bridge.M175Round (arrive roundsBy)
open Cleap.Bridge.M221Resume hiding findMarked findFrom look findFrom_same findMarked_same look_same marked resumed Marks marked_same marked_arrive resumed_same

/-! ## The divisions as one loop -/

/-- The next division: this fact by `d`, then `more` larger numbers, then the facts after it. -/
structure At where
  src : Src
  row : Row
  more : Nat
  d : Nat
  facts : List (Src × Row)

def first : List (Src × Row) → Option At
  | [] => none
  | (s, r) :: facts => match largest r - 1 with
    | 0 => first facts
    | more + 1 => some ⟨s, r, more, 2, facts⟩

def At.next (x : At) : Option At := match x.more with
  | 0 => first x.facts
  | more + 1 => some { x with more, d := x.d + 1 }

def At.cut (x : At) : Cut := M46Allow.cut x.src x.row x.d

section Loop

variable {σ : Type} (stop : σ → Bool) (f : σ → Cut → σ)

/-- **The divisions from a place on.** -/
def run : Nat → Option At → σ → σ × Nat × Option Left
  | allow, none, st => (st, allow, none)
  | 0, some x, st => (st, 0, some ⟨if stop st then .skipped else .exhausted, x.src, x.d⟩)
  | allow + 1, some x, st => if stop st then (st, allow + 1, some ⟨.skipped, x.src, x.d⟩) else run allow x.next (f st x.cut)

theorem run_none (allow : Nat) (st : σ) : run stop f allow none st = (st, allow, none) := by unfold run; rfl

theorem run_divisors (s : Src) (r : Row) (facts : List (Src × Row)) : ∀ (more allow d : Nat) (st : σ), run stop f allow (some ⟨s, r, more, d, facts⟩) st = match divisors stop f s r allow (more + 1) d st with
      | (st, left, none) => run stop f left (first facts) st
      | (st, left, some m) => (st, left, some m) := by
  intro more
  induction more with
  | zero =>
    intro allow d st
    cases allow with
    | zero => rfl
    | succ allow =>
      conv => lhs; unfold run
      unfold divisors
      split
      · rfl
      · unfold divisors; rfl
  | succ more ih =>
    intro allow d st
    cases allow with
    | zero => rfl
    | succ allow =>
      conv => lhs; unfold run
      unfold divisors
      split
      · rfl
      · exact ih allow (d + 1) _

theorem run_walk : ∀ (facts : List (Src × Row)) (allow : Nat) (st : σ), walk stop f facts allow st = run stop f allow (first facts) st
  | [], allow, st => by unfold first; rw [run_none]; rfl
  | (s, r) :: facts, allow, st => by
    unfold walk first
    cases largest r - 1 with
    | zero => unfold divisors; exact run_walk facts allow st
    | succ more =>
      dsimp only
      rw [run_divisors]
      generalize divisors stop f s r allow (more + 1) 2 st = x
      obtain ⟨st, left, m⟩ := x
      cases m with
      | none => exact run_walk facts left st
      | some => rfl

variable (good : σ → Bool)

/-- **The divisions as long as the states are good**: the last such state, what is left of the allowance, and the place. -/
def upTo : Nat → Option At → σ → σ × Nat × Option At
  | 0, x, st => (st, 0, x)
  | allow + 1, none, st => (st, allow + 1, none)
  | allow + 1, some x, st =>
    if stop st then (st, allow + 1, some x)
    else
      let st' := f st x.cut
      if good st' then upTo allow x.next st' else (st, allow + 1, some x)

variable {stop f good}

theorem upTo_least : ∀ {allow : Nat} {p : Option At} {a : σ}, (upTo stop f good allow p a).2.1 ≤ allow
  | 0, _, _ => by unfold upTo; exact Nat.le_refl _
  | _ + 1, none, _ => by unfold upTo; exact Nat.le_refl _
  | allow + 1, some x, a => by
    unfold upTo; dsimp only
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_succ_of_le upTo_least
      · exact Nat.le_refl _

/-- **The search itself goes on from there**, with what it was allowed in all. -/
theorem upTo_self {stop₀ : σ → Bool} (hs : ∀ a, stop₀ a = true → stop a = true) : ∀ {allow₀ allow : Nat} {p : Option At} {a : σ}, allow ≤ allow₀ →
    let x := upTo stop f good allow p a
    run stop₀ f (allow₀ - (allow - x.2.1)) x.2.2 x.1 = run stop₀ f allow₀ p a
  | _, 0, _, _, _ => by unfold upTo; dsimp only; rw [Nat.sub_self]; rfl
  | _, _ + 1, none, _, _ => by unfold upTo; dsimp only; rw [Nat.sub_self]; rfl
  | 0, _ + 1, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | allow₀ + 1, allow + 1, some x, a, h => by
    unfold upTo; dsimp only
    split
    · dsimp only; rw [Nat.sub_self]; rfl
    · next h0 =>
      split
      · have ih := upTo_self hs (allow₀ := allow₀) (allow := allow) (p := x.next) (a := f a x.cut) (Nat.le_of_succ_le_succ h)
        have hl := upTo_least (stop := stop) (f := f) (good := good) (allow := allow) (p := x.next) (a := f a x.cut)
        conv => rhs; unfold run
        rw [ite_eq_right fun e => h0 (hs _ e)]
        dsimp only at ih ⊢
        rw [← ih, Nat.succ_sub hl, Nat.add_sub_add_right]
      · dsimp only; rw [Nat.sub_self]; rfl

end Loop

/-- **The place after `k` divisions from `q`, if they are those from `p`**: the same facts with the same sources, by the same numbers, in the same order. -/
def follow : Nat → Option At → Option At → Option (Option At)
  | 0, _, q => some q
  | k + 1, some x, some y => if x.src = y.src ∧ x.row = y.row ∧ x.d = y.d then follow k x.next y.next else none
  | _ + 1, _, _ => none

/-- **The safe rule.** `f` and `f'` do the same as long as the result is `ok`. If the divisions from `p` led from `a` to an `ok` state `b`, the other search makes the same ones in its order, and it may make as many, then it goes on from `b`. It never stops before, because its `stop'` is one of the reasons to stop here. -/
theorem upTo_run {σ : Type} {stop stop' good : σ → Bool} {f f' : σ → Cut → σ} {I ok : σ → Prop} (keeps : ∀ a c, I a → I (f a c)) (near : ∀ a c, I a → ok (f a c) → ok a ∧ f' a c = f a c)
    (hs : ∀ a, stop' a = true → stop a = true) : ∀ {allow allow' : Nat} {p p' q : Option At} {a : σ}, I a →
    let x := upTo stop f good allow p a
    ok x.1 → follow (allow - x.2.1) p p' = some q → allow - x.2.1 ≤ allow' → ok a ∧ run stop' f' (allow' - (allow - x.2.1)) q x.1 = run stop' f' allow' p' a
  | 0, _, _, _, _, _, _ => by
    unfold upTo; dsimp only; rw [Nat.sub_self]
    intro ho hq _; cases hq; exact ⟨ho, rfl⟩
  | _ + 1, _, none, _, _, _, _ => by
    unfold upTo; dsimp only; rw [Nat.sub_self]
    intro ho hq _; cases hq; exact ⟨ho, rfl⟩
  | allow + 1, allow', some x, p', q, a, hi => by
    unfold upTo; dsimp only
    split
    · dsimp only; rw [Nat.sub_self]; intro ho hq _; cases hq; exact ⟨ho, rfl⟩
    · next h0 =>
      split
      · have ih := @upTo_run σ stop stop' good f f' I ok keeps near hs allow (allow' - 1) x.next
        have hl := upTo_least (stop := stop) (f := f) (good := good) (allow := allow) (p := x.next) (a := f a x.cut)
        rw [Nat.succ_sub hl]
        intro ho hq hn
        cases p' with
        | none => cases hq
        | some y =>
          unfold follow at hq
          split at hq
          case isFalse => cases hq
          case isTrue e =>
            obtain ⟨m, rfl⟩ : ∃ m, allow' = m + 1 := ⟨allow' - 1, (Nat.succ_pred_eq_of_pos (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn)).symm⟩
            obtain ⟨h1, h2⟩ := ih (keeps a x.cut hi) ho hq (Nat.le_of_succ_le_succ hn)
            obtain ⟨h3, h4⟩ := near a x.cut hi h1
            refine ⟨h3, ?_⟩
            conv => rhs; unfold run
            have ec : y.cut = x.cut := by unfold At.cut; rw [e.1, e.2.1, e.2.2]
            rw [ite_eq_right fun e => h0 (hs _ e), ec, h4, Nat.add_sub_add_right]
            exact h2
      · dsimp only; rw [Nat.sub_self]; intro ho hq _; cases hq; exact ⟨ho, rfl⟩

/-! ## The rounds -/

section Rounds

variable {σ : Type} {n : Nat} {gs : List Con}

/-- **Where a search stood among its first divisions**, besides where it began them: the place it began at, how many it had tried, and its state after them. -/
structure Mark (σ : Type) extends M221Resume.Mark σ where
  place : Option At
  tried : Nat
  inner : Kept σ Unit Unit

section Run

variable (E : Engine σ) (n gs) (c : Inner) (ord : Order)

/-- What a round does after its divisions. -/
def close (k fuel : Nat) (a : Kept σ Unit Unit) (x : Kept σ Unit Unit × Nat × Option Left) : End n gs σ Unit Unit :=
  if E.same x.1.held.st a.held.st then ⟨.met ((E.quiet x.1.held.st).elim .archive fun s => .reply (.stopped s)), k + 1, fuel, x.2.1, x.2.2, a, x.1⟩
  else roundsBy E n gs c .none ord k fuel x.2.1 x.2.2 x.1

abbrev divide (allow : Nat) (p : Option At) (b : Kept σ Unit Unit) := run (fun a => E.idle a.held.st) (Kept.cut E n gs c .none) allow p b

/-- The rounds, with a mark for a search that has `most` divisions and whose divisions are idle where `idle` says so. -/
def marked (idle : σ → Bool) (good : Kept σ Unit Unit → Bool) (most : Nat) : (k fuel allow : Nat) → Kept σ Unit Unit → End n gs σ Unit Unit × Option (Mark σ)
  | 0, fuel, allow, a => (roundsBy E n gs c .none ord 0 fuel allow none a, none)
  | k + 1, fuel, allow, a => match arrive E n gs c .none k fuel allow none a with
    | .error e => (e, none)
    | .ok (left, b) =>
      let p := first (ord (E.facts a.held.st))
      let m := min most allow
      let x := upTo (fun a => E.idle a.held.st || idle a.held.st) (Kept.cut E n gs c .none) good m p b
      (close n gs E c ord k left a (divide n gs E c (allow - (m - x.2.1)) x.2.2 x.1), some ⟨⟨fuel, left, b⟩, p, m - x.2.1, x.1⟩)

/-- **The rounds from a mark**: from among its divisions, or else from where they began, or else from the start. -/
def resumed (test : Kept σ Unit Unit → Bool) (k fuel allow : Nat) (a : Kept σ Unit Unit) (m : Option (Mark σ)) : End n gs σ Unit Unit := match k, m with
  | k + 1, some m =>
    if m.used ≤ fuel && test m.state then
      match if m.tried ≤ allow && test m.inner then follow m.tried m.place (first (ord (E.facts a.held.st))) else none with
      | some q => close n gs E c ord k (fuel - m.used) a (divide n gs E c (allow - m.tried) q m.inner)
      | none => onward n gs E c ord k (fuel - m.used) allow a m.state
    else roundsBy E n gs c .none ord (k + 1) fuel allow none a
  | k, _ => roundsBy E n gs c .none ord k fuel allow none a

end Run

/-- What holds of every state holds of the one that the divisions begin with. -/
theorem arrive_keeps {E E' : Engine σ} {I ok : σ → Prop} (N : Near E E' I ok) {c : Inner} {k f al l : Nat} {left : Option Left} {a b : Kept σ Unit Unit} (h : arrive E n gs c .none k f al left a = .ok (l, b)) (hi : I a.held.st) : I b.held.st := by
  unfold arrive at h
  generalize (Notes.none.meter c).solve f _ a.tables = r at h
  match r with
  | .error _ | .ok ((.spent, _), _) | .ok ((.clash .., _), _) => cases h
  | .ok ((.reached t, m), _) =>
    dsimp only at h
    rw [visit_unit] at h
    generalize (t.corner n).bind (M30Bound.tryPoint n gs) = v at h
    cases v with
    | some => cases h
    | none =>
      dsimp only at h
      have hb := bounds_near (n := n) (gs := gs) N (Nat.le_refl c.table) (Nat.le_refl c.rounds) (List.range n) m m t a
      change Stage _ _ _ _ _ (bounds E n gs c .none (List.range n) m t { a with tables := _ }) _ at hb
      generalize bounds E n gs c .none (List.range n) m t _ = x at h hb
      obtain ⟨o, m₁, a₁⟩ := x
      cases o with
      | some => cases h
      | none =>
        dsimp only at h
        have hd := sums_near (n := n) (gs := gs) N (Nat.le_refl c.table) (Nat.le_refl c.rounds) E.dirs m₁ m₁ t a₁
        generalize sums E n gs c .none E.dirs m₁ t a₁ = x at h hd
        obtain ⟨o, m₂, a₂⟩ := x
        cases o with
        | some => cases h
        | none => cases h; exact hd.2.1 (hb.2.1 hi)

theorem onward_close {E : Engine σ} {c : Inner} {ord : Order} {k fuel allow : Nat} {a b : Kept σ Unit Unit} :
    onward n gs E c ord k fuel allow a b = close n gs E c ord k fuel a (divide n gs E c allow (first (ord (E.facts a.held.st))) b) := by
  unfold divide; rw [← run_walk]; rfl

theorem marked_same {E : Engine σ} {c : Inner} {ord : Order} {idle : σ → Bool} {good : Kept σ Unit Unit → Bool} {most : Nat} :
    ∀ {k fuel allow : Nat} {a : Kept σ Unit Unit}, (marked n gs E c ord idle good most k fuel allow a).1 = roundsBy E n gs c .none ord k fuel allow none a
  | 0, _, _, _ => rfl
  | k + 1, fuel, allow, a => by
    rw [roundsBy_onward]; unfold marked; dsimp only
    cases arrive E n gs c .none k fuel allow none a with
    | error => rfl
    | ok x =>
      dsimp only
      rw [onward_close]
      unfold divide
      rw [upTo_self (stop₀ := fun a : Kept σ Unit Unit => E.idle a.held.st) (fun a h => by rw [show E.idle a.held.st = true from h]; rfl) (Nat.min_le_right ..)]

/-- **From the mark it is the same search**, in everything that it returns. -/
theorem resumed_same {E E' : Engine σ} {I ok : σ → Prop} {c c' : Inner} {ord ord' : Order} {test good : Kept σ Unit Unit → Bool}
    (ht : ∀ b, test b = true → Near E E' I ok ∧ c.table ≤ c'.table ∧ c.rounds ≤ c'.rounds ∧ Fits ok b)
    {most k f al k' f' al' : Nat} {a : Kept σ Unit Unit} (hi : I a.held.st) :
    resumed n gs E' c' ord' test k' f' al' a (marked n gs E c ord E'.idle good most k f al a).2 = roundsBy E' n gs c' .none ord' k' f' al' none a := by
  cases k' with
  | zero => rfl
  | succ k' =>
    cases k with
    | zero => rfl
    | succ k =>
      unfold marked
      dsimp only
      cases e : arrive E n gs c .none k f al none a with
      | error => rfl
      | ok x =>
        obtain ⟨left, b⟩ := x
        dsimp only
        unfold resumed
        dsimp only
        split
        case isFalse => rfl
        case isTrue h =>
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨N, t1, t2, t3⟩ := ht _ h2
          have h1 : f - left ≤ f' := of_decide_eq_true h1
          have e' := (arrive_near (k' := k') (al' := al') (left' := none) N t1 t2 e).1 h1 hi t3
          rw [roundsBy_onward, e']
          dsimp only
          split
          case h_2 => rfl
          case h_1 q hq =>
            split at hq
            case isFalse => cases hq
            case isTrue h =>
              obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h
              have hb : I b.held.st := arrive_keeps N e hi
              rw [onward_close]
              unfold divide
              have := (upTo_run (stop := fun a : Kept σ Unit Unit => E.idle a.held.st || E'.idle a.held.st) (stop' := fun a : Kept σ Unit Unit => E'.idle a.held.st) (good := good) (f := Kept.cut E n gs c .none) (f' := Kept.cut E' n gs c' .none)
                (I := fun a => I a.held.st) (ok := Fits ok) (fun a k h => add_keeps N h ..) (fun a k h ho => add_near N t2 h ho)
                (fun a h => by rw [show E'.idle a.held.st = true from h, Bool.or_true]) (a := b) hb (ht _ h4).2.2.2 hq (of_decide_eq_true h3)).2
              rw [this]; rfl

end Rounds

/-! ## The finder -/

section Finder

variable (n : Nat) (gs : List Con)

structure Marks where
  first : Option (Mark M30Bound.State) := none
  later : Option (Mark M51Retire.State) := none

/-- **The finder, with marks for a search with the limits `lim'`.** It notes the last state among its first divisions that passes the test for them. -/
def findMarked (ord : Order) (lim lim' : Limits) : Result n gs Unit Unit × Marks :=
  let E := M83Sums.firstHalf n gs lim.facts lim.early
  let (x, m) := marked n gs E lim.caps.inner ord (lim'.early.test₁ lim'.facts) (test₁ lim lim') lim'.divisors lim.rounds lim.pivots lim.divisors (start₁ gs)
  let a : Part n gs _ Unit Unit := ⟨x.told E lim.caps, x⟩
  if a.told.answers then (⟨one a, a, none⟩, ⟨m, none⟩)
  else
    let E := M83Sums.secondHalf n gs lim.toLimits lim.early
    let (x, m') := marked n gs E lim.caps.inner ord (lim'.early.test lim'.toLimits) (test₂ lim lim') lim'.divisors lim.rounds (lim.pivots - (lim.pivots - a.ending.pivots)) (lim.second.getD a.ending.divisors) (start₂ gs)
    let b : Part n gs _ Unit Unit := ⟨x.told E lim.caps, x⟩
    (⟨two a b, a, some b⟩, ⟨m, m'⟩)

/-- **The finder with the limits `lim'`**, from the marks of a search with `lim`. -/
def findFrom (ord : Order) (lim lim' : Limits) (ms : Marks) : Result n gs Unit Unit :=
  let E := M83Sums.firstHalf n gs lim'.facts lim'.early
  let x := resumed n gs E lim'.caps.inner ord (test₁ lim lim') lim'.rounds lim'.pivots lim'.divisors (start₁ gs) ms.first
  let a : Part n gs _ Unit Unit := ⟨x.told E lim'.caps, x⟩
  if a.told.answers then ⟨one a, a, none⟩
  else
    let E := M83Sums.secondHalf n gs lim'.toLimits lim'.early
    let x := resumed n gs E lim'.caps.inner ord (test₂ lim lim') lim'.rounds (lim'.pivots - (lim'.pivots - a.ending.pivots)) (lim'.second.getD a.ending.divisors) (start₂ gs) ms.later
    let b : Part n gs _ Unit Unit := ⟨x.told E lim'.caps, x⟩
    ⟨two a b, a, some b⟩

variable {n gs} {ord ord' : Order} {lim lim' : Limits}

theorem findMarked_same : (findMarked n gs ord lim lim').1 = runBy ord n gs lim := by
  unfold findMarked
  dsimp only
  rw [marked_same]
  show _ = M175Order.findBy ord n gs lim .none () ()
  unfold M175Order.findBy
  dsimp only
  show Prod.fst (if (M175Order.firstBy ord n gs lim .none () ()).told.answers = true then _ else _) = _
  by_cases h : (M175Order.firstBy ord n gs lim .none () ()).told.answers = true
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h, marked_same]; rfl

/-- **The second search may begin among the first one's divisions**: the same answer, the same evidence, the same steps and limits, whatever the limits and orders of the two are. -/
theorem findFrom_same : findFrom n gs ord' lim lim' (findMarked n gs ord lim lim').2 = runBy ord' n gs lim' := by
  have h₁ : resumed n gs (M83Sums.firstHalf n gs lim'.facts lim'.early) lim'.caps.inner ord' (test₁ lim lim') lim'.rounds lim'.pivots lim'.divisors (start₁ gs) (findMarked n gs ord lim lim').2.first =
      roundsBy (M83Sums.firstHalf n gs lim'.facts lim'.early) n gs lim'.caps.inner .none ord' lim'.rounds lim'.pivots lim'.divisors none (start₁ gs) := by
    have e : (findMarked n gs ord lim lim').2.first = (marked n gs (M83Sums.firstHalf n gs lim.facts lim.early) lim.caps.inner ord (lim'.early.test₁ lim'.facts) (test₁ lim lim') lim'.divisors lim.rounds lim.pivots lim.divisors (start₁ gs)).2 := by
      unfold findMarked; dsimp only; split <;> rfl
    rw [e]
    exact resumed_same (E' := M83Sums.firstHalf n gs lim'.facts lim'.early) (fun b h => have h := test₁_ok h; ⟨first_near h.1 .., h.2⟩) trivial
  have h₂ (f al : Nat) : resumed n gs (M83Sums.secondHalf n gs lim'.toLimits lim'.early) lim'.caps.inner ord' (test₂ lim lim') lim'.rounds f al (start₂ gs) (findMarked n gs ord lim lim').2.later =
      roundsBy (M83Sums.secondHalf n gs lim'.toLimits lim'.early) n gs lim'.caps.inner .none ord' lim'.rounds f al none (start₂ gs) := by
    have e : (findMarked n gs ord lim lim').2.later = none ∨ ∃ f₀ al₀, (findMarked n gs ord lim lim').2.later =
        (marked n gs (M83Sums.secondHalf n gs lim.toLimits lim.early) lim.caps.inner ord (lim'.early.test lim'.toLimits) (test₂ lim lim') lim'.divisors lim.rounds f₀ al₀ (start₂ gs)).2 := by
      unfold findMarked; dsimp only; split
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    rcases e with e | ⟨f₀, al₀, e⟩
    · rw [e]; unfold resumed; split <;> first | rfl | (rename_i h; cases h)
    · rw [e]
      refine resumed_same (E' := M83Sums.secondHalf n gs lim'.toLimits lim'.early) (fun b h => have h := test₂_ok h; ⟨later_near h.1.1 h.1.2 .., h.2⟩) ?_
      show (gs.zipIdx.map _).length ≤ gs.length
      rw [List.length_map, List.length_zipIdx]; exact Nat.le_refl _
  unfold findFrom
  dsimp only
  rw [h₁]
  simp only [h₂]
  rfl

end Finder

/-! ## The command's two searches -/

open Cleap.Bridge.M20Linear (gcds)
open Cleap.Bridge.NegFind (Found)
open Cleap.Bridge.M135Miss (Barrier)

/-- **`M182Retry.look`, where the second search begins among the first one's divisions.** Where a guard has a common divisor, the second search starts from the beginning, as in step M221. -/
def look (n : Nat) (gs : List Con) (lim : Limits) : Found × List Barrier :=
  if gs.all fun c => gcds c.cs ≤ 1 then
    let (r, ms) := findMarked n gs id lim (M182Retry.small lim)
    match M144Stops.foundOf r with
    | .stopped why =>
      if M182Retry.missed r.barriers then match M144Stops.foundOf (findFrom n gs M182Retry.order lim (M182Retry.small lim) ms) with
        | .stopped _ => (.stopped why, r.barriers)
        | found => (found, r.barriers)
      else (.stopped why, r.barriers)
    | found => (found, r.barriers)
  else M182Retry.look n gs lim ()

/-- **It gives the command's answer**, and what stopped the first search. -/
theorem look_same (n : Nat) (gs : List Con) (lim : Limits) : look n gs lim = M182Retry.look n gs lim () := by
  unfold look
  split
  case isFalse => rfl
  case isTrue h =>
    have h := List.all_eq_true.mp h
    have first : M174Divide.look n gs lim () = (M144Stops.foundOf (findMarked n gs id lim (M182Retry.small lim)).1, (findMarked n gs id lim (M182Retry.small lim)).1.barriers) := by
      rw [M174Divide.look_plain fun c hc => of_decide_eq_true (h c hc), findMarked_same]
      show (M144Stops.foundOf (M113Look.run n gs lim), (M113Look.run n gs lim).barriers) = _
      rw [M113Look.run_same]
      unfold runBy
      rw [M175Order.findBy_id]; rfl
    unfold M182Retry.look
    rw [first]
    have again : M144Stops.foundOf (findFrom n gs M182Retry.order lim (M182Retry.small lim) (findMarked n gs id lim (M182Retry.small lim)).2) = M182Retry.again n gs lim := by rw [findFrom_same]; rfl
    dsimp only
    rw [again]
    cases M144Stops.foundOf (findMarked n gs id lim (M182Retry.small lim)).1 with
    | stopped why =>
      dsimp only
      split
      · cases M182Retry.again n gs lim <;> rfl
      · rfl
    | _ => rfl

/-! ## A later round -/

/-- **The safe rule for the work before the divisions of any round**: if the second search stands at the first one's state, no sum was refused up to the end of that work, and its end fits, then the work needn't be done again. It takes as many steps. The state has the facts in their order, with their sources, and the archive. -/
theorem arrive_again {σ : Type} {n : Nat} {gs : List Con} {E E' : Engine σ} {I ok : σ → Prop} {c c' : Inner} (N : Near E E' I ok) (ht : c.table ≤ c'.table) (hc : c.rounds ≤ c'.rounds)
    {k k' f f' al al' l : Nat} {a a' b : Kept σ Unit Unit} (h : arrive E n gs c .none k f al none a = .ok (l, b)) (same : a'.held = a.held) (enough : f - l ≤ f') (hi : I a.held.st) (fits : Fits ok b) :
    arrive E' n gs c' .none k' f' al' none a' = .ok (f' - (f - l), b) := by
  obtain ⟨a', _, _⟩ := a'
  obtain ⟨a, _, _⟩ := a
  cases (same : a' = a)
  exact (arrive_near N ht hc h).1 enough hi fits

end Cleap.Bridge.M232Inside
