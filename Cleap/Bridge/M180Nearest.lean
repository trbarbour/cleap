import Cleap.Bridge.M171Change
import Cleap.Bridge.M178Ways

/-!
# Cleap.Bridge.M180Nearest: the nearest change of an input, over all alternatives of a query with choices (step M180, an experiment)

doc/TASK-LEAN-AFTER-1379.md M180; doc/reports/REPORT-M180.md. Step M178 reads a query with choices as its alternatives, and step M171 says how an input has to change for a query without choices. The nearest number for the query is
the nearest one over the alternatives. **So it is exact only if every other alternative is excluded up to it.**

* `works_iff`: an input's number has a result exactly where it has one in some alternative.
* `Low`: what is known to be excluded: nothing, all numbers before `n`, or all. `Low.meet`: for two alternatives together, the nearer of the two, and **nothing if one of them is open**.
* `nearest?`: from one exclusion for each alternative, or none for one that is open, and one plan. `nearest_ok`: what comes out holds for the query's own term.
* `Nearest.enough`: a number that is enough, where an open alternative leaves it undecided whether a nearer one is too. **It isn't called exact.**

No rule, table or command uses this.
-/

namespace Cleap.Bridge.M180Nearest

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M148Short (inputs)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M163Plan (eval)
open Cleap.Bridge.M167Repair (Far Works Answer Found)
open Cleap.Bridge.M171Change (Withheld answer? answer_ok today? today_eq openRows)
open Cleap.Bridge.M178Ways (ways yes_iff)
open Cleap.Bridge.NegFind.Change (putN numbers_eq reads_put)

/-! ## The alternatives of a changed request -/

section Works

variable {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {i : Nat} {side : Side}

/-- **A number of the input has a result exactly where it has one in some alternative.** -/
theorem works_iff {m : Nat} : Works ρ e i side m ↔ ∃ b ∈ ways e, Works ρ b i side m :=
  ⟨fun ⟨hm, h⟩ => let ⟨b, hb, h⟩ := yes_iff.mp h; ⟨b, hb, hm, h⟩, fun ⟨b, hb, hm, h⟩ => ⟨hm, yes_iff.mpr ⟨b, hb, h⟩⟩⟩

end Works

/-! ## What is excluded -/

/-- The numbers of one direction that are known to have no result. -/
inductive Low where
  /-- Nothing is known. -/
  | unknown
  /-- Every number with a result is `n` or further. -/
  | before (n : Nat)
  | all
  deriving DecidableEq, Repr

/-- `t` is today's number, and `P` are the numbers with a result. -/
def Low.Holds (side : Side) (t : Nat) (P : Nat → Prop) : Low → Prop
  | .unknown => True
  | .before n => n ≠ t ∧ Far side t n ∧ ∀ m, P m → Far side n m
  | .all => ∀ m, ¬ P m

/-- For two together. **An open one leaves nothing.** -/
def Low.meet (side : Side) : Low → Low → Low
  | .unknown, _ | .before _, .unknown | .all, .unknown => .unknown
  | .all, .all => .all
  | .all, .before n | .before n, .all => .before n
  | .before n, .before m => if Far side n m then .before n else .before m

theorem far_trans {side : Side} {a b c : Nat} (h : Far side a b) (h' : Far side b c) : Far side a c := by
  cases side with
  | atLeast => exact Nat.le_trans h h'
  | atMost => exact Nat.le_trans h' h

theorem far_total {side : Side} {a b : Nat} (h : ¬ Far side a b) : Far side b a := by
  cases side with
  | atLeast => exact Nat.le_of_not_le h
  | atMost => exact Nat.le_of_not_le h

theorem Low.meet_holds {side : Side} {t : Nat} {P Q : Nat → Prop} : ∀ {x y : Low}, x.Holds side t P → y.Holds side t Q → (x.meet side y).Holds side t fun m => P m ∨ Q m
  | .unknown, _, _, _ => trivial
  | .before _, .unknown, _, _ | .all, .unknown, _, _ => trivial
  | .all, .all, hx, hy => fun m h => h.elim (hx m) (hy m)
  | .all, .before _, hx, hy => ⟨hy.1, hy.2.1, fun m h => h.elim (fun h => (hx m h).elim) (hy.2.2 m)⟩
  | .before _, .all, hx, hy => ⟨hx.1, hx.2.1, fun m h => h.elim (hx.2.2 m) (fun h => (hy m h).elim)⟩
  | .before n, .before k, hx, hy => by
    show (if Far side n k then Low.before n else .before k).Holds side t _
    split
    · next hf => exact ⟨hx.1, hx.2.1, fun m h => h.elim (hx.2.2 m) fun h => far_trans hf (hy.2.2 m h)⟩
    · next hf => exact ⟨hy.1, hy.2.1, fun m h => h.elim (fun h => far_trans (far_total hf) (hx.2.2 m h)) (hy.2.2 m)⟩

/-- What step M171's answer excludes. -/
def Low.of : Answer → Low
  | .exactly n | .atLeast n => .before n
  | .never => .all

/-- Why there is no answer. -/
inductive Refusal where
  /-- There isn't one exclusion for each alternative. -/
  | length
  | way (w : Withheld)
  /-- The proposed number has no result by these private numbers in this alternative, or it is today's or in the other direction. -/
  | plan
  /-- An alternative is open and there is no plan. So nothing can be said. -/
  | nothing
  deriving DecidableEq, Repr

/-- **One exclusion for each alternative**, `none` for an open one. A plan in it isn't looked at. -/
def lows {Γ : Ctx} (ns : Nums Γ) (i : Nat) (side : Side) : List (Tm Γ .nat) → List (Option Found) → Except Refusal Low
  | [], [] => .ok .all
  | b :: bs, f :: fs => match lows ns i side bs fs with
    | .error w => .error w
    | .ok l => match f with
      | none => .ok .unknown
      | some f => match answer? ns b i side f with
        | .error w => .error (.way w)
        | .ok a => .ok ((Low.of a).meet side l)
  | _, _ => .error .length

/-! ## The answer -/

/-- **How the chosen input has to change in one direction**, for a query with choices. Alternatives are counted from 0. -/
inductive Nearest where
  /-- The nearest number with a result, by alternative `w`. -/
  | exactly (n w : Nat)
  /-- `n` is enough, by alternative `w`. A nearer number may be enough too, but none before `least`, if that is there. -/
  | enough (n w : Nat) (least : Option Nat)
  /-- Every number with a result is `n` or further. That `n` is enough isn't said. -/
  | atLeast (n : Nat)
  | never
  deriving DecidableEq, Repr

section Meaning

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} {i : Nat} {side : Side}

/-- Alternative `w` has a result at the number `n`. -/
def ByWay (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) (w n : Nat) : Prop := ∃ b, (ways e)[w]? = some b ∧ Works ρ b i side n

theorem ByWay.works {w n : Nat} (h : ByWay ρ e i side w n) : Works ρ e i side n := let ⟨b, hb, h⟩ := h; works_iff.mpr ⟨b, List.mem_of_getElem? hb, h⟩

/-- **What the answer says**, about the whole query and in step M167's words. -/
def Nearest.Means (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) : Nearest → Prop
  | .exactly n w => (Answer.exactly n).Means ρ e i side ∧ ByWay ρ e i side w n
  | .enough n w least => n ≠ (inputs ρ).getD i 0 ∧ ByWay ρ e i side w n ∧ ∀ l, least = some l → (Answer.atLeast l).Means ρ e i side
  | .atLeast n => (Answer.atLeast n).Means ρ e i side
  | .never => Answer.never.Means ρ e i side

/-- A plan: the alternative, the number of the input, and the private numbers with the outermost first. -/
structure Plan where
  way : Nat
  at_ : Nat
  us : List Nat
  deriving Repr

/-- Whether the plan is one: the reader of step M163 computes the result of this alternative. -/
def Plan.holds (ns : Nums Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) (p : Plan) : Bool := match today? ns i, (ways e)[p.way]? with
  | some t, some b => decide (p.at_ ≠ t) && decide (Far side t p.at_) && (eval p.us (M163Any.inputs (putN ns i p.at_)) b).isSome
  | _, _ => false

/-- **The answer.** It is exact only where the exclusions of all alternatives reach as far as the plan. -/
def nearest? (ns : Nums Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) (fs : List (Option Found)) (plan : Option Plan) : Except Refusal Nearest :=
  match lows ns i side (ways e) fs, plan with
  | .error w, _ => .error w
  | .ok l, some p => if p.holds ns e i side then .ok (match l with
      | .before n => if n = p.at_ then .exactly n p.way else .enough p.at_ p.way (some n)
      | _ => .enough p.at_ p.way none) else .error .plan
  | .ok .unknown, none => .error .nothing
  | .ok (.before n), none => .ok (.atLeast n)
  | .ok .all, none => .ok .never

theorem lows_ok (h : Reads ρ ns) : ∀ {bs : List (Tm Γ .nat)} {fs : List (Option Found)} {l : Low}, lows ns i side bs fs = .ok l →
    l.Holds side ((inputs ρ).getD i 0) fun m => ∃ b ∈ bs, Works ρ b i side m
  | [], [], _, hl => by
    cases hl
    exact fun m ⟨_, hb, _⟩ => nomatch hb
  | [], _ :: _, _, hl => nomatch hl
  | _ :: _, [], _, hl => nomatch hl
  | b :: bs, f :: fs, l, hl => by
    unfold lows at hl
    split at hl
    · cases hl
    · rename_i l' hl'
      split at hl
      · cases hl; trivial
      · split at hl
        · cases hl
        · rename_i a ha
          cases hl
          have hb : (Low.of a).Holds side ((inputs ρ).getD i 0) (Works ρ b i side) := by
            have := answer_ok h ha
            cases a with
            | exactly n => exact ⟨this.1, this.2.1.1, this.2.2⟩
            | atLeast n => exact this
            | never => exact this
          have := Low.meet_holds hb (lows_ok h hl')
          have to {m : Nat} : (∃ c ∈ b :: bs, Works ρ c i side m) → Works ρ b i side m ∨ ∃ c ∈ bs, Works ρ c i side m := fun ⟨c, hc, hw⟩ => by
            cases hc with
            | head => exact .inl hw
            | tail _ hc => exact .inr ⟨c, hc, hw⟩
          revert this
          generalize (Low.of a).meet side l' = x
          intro this
          cases x with
          | unknown => trivial
          | before n => exact ⟨this.1, this.2.1, fun m hw => this.2.2 m (to hw)⟩
          | all => exact fun m hw => this m (to hw)

theorem Plan.holds_ok (h : Reads ρ ns) {p : Plan} (hp : p.holds ns e i side = true) : p.at_ ≠ (inputs ρ).getD i 0 ∧ ByWay ρ e i side p.way p.at_ := by
  unfold Plan.holds at hp
  split at hp
  · rename_i t b ht hb
    have ht : (inputs ρ).getD i 0 = t := by rw [← numbers_eq h]; exact today_eq ht
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h2
    obtain ⟨v, h3, h4⟩ := M163Plan.eval_at p.us _ b (M163Any.gives (reads_put h i p.at_)) hr
    subst ht
    exact ⟨of_decide_eq_true h0, b, hb, of_decide_eq_true h1, v, M163Plan.total_of_num? h3, h4.derives⟩
  · cases hp

/-- **What the answer says holds** of the query's own term and environment. -/
theorem nearest_ok (h : Reads ρ ns) {fs : List (Option Found)} {plan : Option Plan} {a : Nearest} (ha : nearest? ns e i side fs plan = .ok a) : a.Means ρ e i side := by
  unfold nearest? at ha
  split at ha
  · cases ha
  · rename_i l p hl
    have low := lows_ok h hl
    split at ha
    · rename_i hp
      have hp := Plan.holds_ok h hp
      cases ha
      split
      · rename_i n
        have least : (Answer.atLeast n).Means ρ e i side := ⟨low.1, low.2.1, fun m hw => low.2.2 m (works_iff.mp hw)⟩
        split
        · rename_i hn
          subst hn
          exact ⟨⟨hp.1, hp.2.works, least.2.2⟩, hp.2⟩
        · exact ⟨hp.1, hp.2, fun l hl => by cases hl; exact least⟩
      · exact ⟨hp.1, hp.2, nofun⟩
    · cases ha
  · cases ha
  · rename_i n hl
    cases ha
    have low := lows_ok h hl
    exact ⟨low.1, low.2.1, fun m hw => low.2.2 m (works_iff.mp hw)⟩
  · rename_i hl
    cases ha
    exact fun m hw => lows_ok h hl m (works_iff.mp hw)

/-- The same from the reading of the request that the plain reply has too. -/
theorem nearest_reading {input : NegTable.Inp Γ} (h : NegFind.Reading input (.any : M33First.Ask .nat) ns none) {fs : List (Option Found)} {plan : Option Plan} {a : Nearest}
    (ha : nearest? ns e i side fs plan = .ok a) : a.Means (NegTable.Inp.env input) e i side :=
  nearest_ok h.inputs ha

/-- **An open alternative never leaves "exactly", "at least" or "never"**, whatever the others say. -/
theorem open_inexact {bs : List (Tm Γ .nat)} {fs : List (Option Found)} {l : Low} (hl : lows ns i side bs fs = .ok l) (ho : none ∈ fs) : l = .unknown := by
  induction bs generalizing fs l with
  | nil => cases fs with
    | nil => cases ho
    | cons f fs => cases hl
  | cons b bs ih => cases fs with
    | nil => cases ho
    | cons f fs =>
      unfold lows at hl
      split at hl
      · cases hl
      · rename_i l' hl'
        split at hl
        · cases hl; rfl
        · split at hl
          · cases hl
          · rename_i a _
            cases hl
            have : l' = .unknown := ih hl' (by cases ho with | tail _ ho => exact ho)
            subst this
            cases Low.of a <;> rfl

end Meaning

/-- The unknowns and rows of each alternative, with input `i` open. -/
def openAll {Γ : Ctx} (ns : Nums Γ) (e : Tm Γ .nat) (i : Nat) : List (Option (Nat × List Con)) := (ways e).map (openRows ns · i)

end Cleap.Bridge.M180Nearest
