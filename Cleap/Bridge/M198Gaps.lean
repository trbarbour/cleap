import Cleap.Bridge.M188Fixed

/-!
# Cleap.Bridge.M198Gaps: what is still open where the nearest change of an input isn't exact (step M198, an experiment)

doc/TASK-LEAN-AFTER-1508.md M198; doc/reports/REPORT-M198.md. `#logic_neg_find (changing := x)` may say that a number is enough and that a nearer one may be too. Step M180 joins the exclusions of all alternatives into one bound, and what each alternative leaves open is lost.
Here each one keeps its own.

* `Gap`: the numbers of one alternative that nothing excludes and that would still matter. They begin after its own exclusion and end before the nearest number that is known to be enough. `gap?` computes it, and `Gap.head` shows that it is never empty.
* `parts?`: the exclusion of each alternative and the plan, from the search's evidence. `parts_ok`: what comes out holds of the query's own term.
* `least_iff`: **the gaps are what prevents "exactly", and nothing else does.** The number that is enough is the nearest one if and only if no gap has a number with a result. Without such a number, no number helps if and only if no gap has one.
* `no_gap`: without gaps it is exact.

No rule, table or command uses this.
-/

namespace Cleap.Bridge.M198Gaps

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M148Short (inputs)
open Cleap.Bridge.M167Repair (Far Works Answer Found)
open Cleap.Bridge.M171Change (answer? answer_ok)
open Cleap.Bridge.M178Ways (ways)
open Cleap.Bridge.M180Nearest

/-! ## Gaps -/

/-- The numbers from `first` on in one direction, up to the last one that is nearer than `before`, or all of them. -/
structure Gap where
  first : Nat
  before : Option Nat
  deriving DecidableEq, Repr

def Gap.Has (side : Side) (g : Gap) (m : Nat) : Prop := Far side g.first m ∧ ∀ n, g.before = some n → ¬ Far side n m

/-- The next number after `t`. Downwards there is none after 0. -/
def next? (side : Side) (t : Nat) : Option Nat := match side, t with
  | .atLeast, t => some (t + 1)
  | .atMost, 0 => none
  | .atMost, t + 1 => some t

/-- **What an alternative leaves open**, where `t` is today's number and `n`, if there is one, is known to be enough. -/
def gap? (side : Side) (t : Nat) (n : Option Nat) (l : Low) : Option Gap :=
  let first : Option Nat := match l with
    | .all => none
    | .unknown => next? side t
    | .before k => some k
  first.bind fun k => if n.all fun n => ¬ Far side n k then some ⟨k, n⟩ else none

theorem far_refl {side : Side} (a : Nat) : Far side a a := by cases side <;> exact Nat.le_refl a

/-- **A gap that is shown isn't empty.** -/
theorem Gap.head {side : Side} {t : Nat} {n : Option Nat} {l : Low} {g : Gap} (h : gap? side t n l = some g) : g.Has side g.first := by
  unfold gap? at h
  obtain ⟨k, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hk
    cases h
    refine ⟨far_refl k, fun m hm => ?_⟩
    cases hm
    exact of_decide_eq_true hk
  · cases h

theorem next_far {side : Side} {t m : Nat} (h : Far side t m) (hm : m ≠ t) : ∃ k, next? side t = some k ∧ Far side k m := by
  cases side with
  | atLeast => exact ⟨t + 1, rfl, Nat.lt_of_le_of_ne h (Ne.symm hm)⟩
  | atMost => cases t with
    | zero => exact absurd (Nat.le_zero.mp h) hm
    | succ t => exact ⟨t, rfl, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hm)⟩

/-- **Every number that matters is excluded or in the gap.** -/
theorem in_gap {side : Side} {t m : Nat} {n : Option Nat} {l : Low} {P : Nat → Prop} (hl : l.Holds side t P) (hP : P m) (h : Far side t m) (hm : m ≠ t) (hn : ∀ k, n = some k → ¬ Far side k m) :
    ∃ g, gap? side t n l = some g ∧ g.Has side m := by
  have go (k : Nat) (hk : Far side k m) : ∃ g, ((if n.all fun n => ¬ Far side n k then some ⟨k, n⟩ else none : Option Gap)) = some g ∧ g.Has side m := by
    refine ⟨⟨k, n⟩, ?_, hk, hn⟩
    rw [ite_eq_left]
    cases n with
    | none => rfl
    | some j => exact decide_eq_true fun hj => hn j rfl (far_trans hj hk)
  cases l with
  | all => exact absurd hP (hl m)
  | before k => exact go k (hl.2.2 m hP)
  | unknown =>
    obtain ⟨k, e, hk⟩ := next_far h hm
    obtain ⟨g, hg⟩ := go k hk
    refine ⟨g, ?_, hg.2⟩
    unfold gap?
    dsimp only
    rw [e]
    exact hg.1

/-! ## All alternatives -/

/-- What is known: the exclusion of each alternative, in their order, and a number that is enough, with its alternative. -/
structure Parts where
  lows : List Low
  plan : Option (Nat × Nat)
  deriving DecidableEq, Repr

section Meaning

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} {i : Nat} {side : Side}

/-- One exclusion for each alternative. -/
def lows? (ns : Nums Γ) (i : Nat) (side : Side) : List (Tm Γ .nat) → List (Option Found) → Except Refusal (List Low)
  | [], [] => .ok []
  | b :: bs, f :: fs => match lows? ns i side bs fs, f with
    | .error w, _ => .error w
    | .ok ls, none => .ok (.unknown :: ls)
    | .ok ls, some f => match answer? ns b i side f with
      | .error w => .error (.way w)
      | .ok a => .ok (.of a :: ls)
  | _, _ => .error .length

/-- **The parts, from the evidence of the search.** All is checked here. -/
def parts? (ns : Nums Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) (fs : List (Option Found)) (plan : Option Plan) : Except Refusal Parts := match lows? ns i side (ways e) fs, plan with
  | .error w, _ => .error w
  | .ok ls, none => .ok ⟨ls, none⟩
  | .ok ls, some p => if p.holds ns e i side then .ok ⟨ls, some (p.at_, p.way)⟩ else .error .plan

/-- **What the parts say**: every exclusion holds of its alternative, and the number is enough by the alternative that is named. -/
def Parts.Means (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) (s : Parts) : Prop :=
  s.lows.length = (ways e).length ∧ (∀ (w : Nat) b (l : Low), (ways e)[w]? = some b → s.lows[w]? = some l → l.Holds side ((inputs ρ).getD i 0) (Works ρ b i side)) ∧
    ∀ n w, s.plan = some (n, w) → n ≠ (inputs ρ).getD i 0 ∧ ByWay ρ e i side w n

theorem lows_holds (h : Reads ρ ns) : ∀ {bs : List (Tm Γ .nat)} {fs : List (Option Found)} {ls : List Low}, lows? ns i side bs fs = .ok ls →
    ls.length = bs.length ∧ ∀ (w : Nat) b (l : Low), bs[w]? = some b → ls[w]? = some l → l.Holds side ((inputs ρ).getD i 0) (Works ρ b i side)
  | [], [], _, hl => by cases hl; exact ⟨rfl, nofun⟩
  | [], _ :: _, _, hl => nomatch hl
  | _ :: _, [], _, hl => nomatch hl
  | b :: bs, f :: fs, ls, hl => by
    unfold lows? at hl
    have put {l : Low} {ls' : List Low} (hs : lows? ns i side bs fs = .ok ls') (hb : l.Holds side ((inputs ρ).getD i 0) (Works ρ b i side)) :
        (l :: ls').length = (b :: bs).length ∧ ∀ (w : Nat) c k, (b :: bs)[w]? = some c → (l :: ls')[w]? = some k → k.Holds side ((inputs ρ).getD i 0) (Works ρ c i side) := by
      obtain ⟨h1, h2⟩ := lows_holds h hs
      refine ⟨congrArg (· + 1) h1, fun w c k hc hk => ?_⟩
      cases w with
      | zero => cases hc; cases hk; exact hb
      | succ w => exact h2 w c k hc hk
    split at hl
    · cases hl
    · rename_i hs
      cases hl
      exact put hs trivial
    · rename_i hs
      split at hl
      · cases hl
      · rename_i a ha
        cases hl
        refine put hs ?_
        have := answer_ok h ha
        cases a with
        | exactly n => exact ⟨this.1, this.2.1.1, this.2.2⟩
        | atLeast n => exact this
        | never => exact this

/-- **What comes out holds** of the query's own term and environment. -/
theorem parts_ok (h : Reads ρ ns) {fs : List (Option Found)} {plan : Option Plan} {s : Parts} (hs : parts? ns e i side fs plan = .ok s) : s.Means ρ e i side := by
  unfold parts? at hs
  split at hs
  · cases hs
  · rename_i hl
    cases hs
    exact ⟨(lows_holds h hl).1, (lows_holds h hl).2, nofun⟩
  · rename_i hl
    split at hs
    · rename_i hp
      cases hs
      exact ⟨(lows_holds h hl).1, (lows_holds h hl).2, fun n w hn => by cases hn; exact Plan.holds_ok h hp⟩
    · cases hs

/-- The same from the reading of the request, for any request. -/
theorem parts_reading {input : NegTable.Inp Γ} {ask : M33First.Ask .nat} {v : Option Nat} (h : NegFind.Reading input ask ns v) {fs : List (Option Found)} {plan : Option Plan} {s : Parts}
    (hs : parts? ns e i side fs plan = .ok s) : s.Means (NegTable.Inp.env input) e i side :=
  parts_ok h.inputs hs

/-! ## What prevents "exactly" -/

/-- The number that is enough is the nearest one. Without one: no number helps. -/
def Least (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) (n : Option Nat) : Prop := match n with
  | some n => ∀ m, Works ρ e i side m → Far side n m
  | none => ∀ m, ¬ Works ρ e i side m

/-- The gap of each alternative. -/
def Parts.gaps (side : Side) (t : Nat) (s : Parts) : List (Option Gap) := s.lows.map (gap? side t (s.plan.map (·.1)))

/-- **The gaps are what prevents "exactly", and nothing else does**: the answer is the last word if and only if no gap of an alternative has a number with a result by it. Today's number has none, as the plain reply has said. -/
theorem least_iff {s : Parts} (hs : s.Means ρ e i side) (h0 : ¬ Works ρ e i side ((inputs ρ).getD i 0)) :
    Least ρ e i side (s.plan.map (·.1)) ↔ ∀ (w : Nat) b (g : Gap), (ways e)[w]? = some b → (s.gaps side ((inputs ρ).getD i 0))[w]? = some (some g) → ∀ m, g.Has side m → ¬ Works ρ b i side m := by
  constructor
  · intro h w b g hb hg m hm hw
    have hw : Works ρ e i side m := works_iff.mpr ⟨b, List.mem_of_getElem? hb, hw⟩
    unfold Parts.gaps at hg
    rw [List.getElem?_map] at hg
    obtain ⟨l, -, hg⟩ := Option.map_eq_some_iff.mp hg
    unfold gap? at hg
    obtain ⟨k, -, hg⟩ := Option.bind_eq_some_iff.mp hg
    split at hg
    · cases hg
      generalize s.plan.map (·.1) = n at h hm
      cases n with
      | none => exact h m hw
      | some n => exact hm.2 n rfl (h m hw)
    · cases hg
  · intro h
    have key {m : Nat} (hw : Works ρ e i side m) (hn : ∀ k, s.plan.map (·.1) = some k → ¬ Far side k m) : False := by
      obtain ⟨b, hb, hw'⟩ := works_iff.mp hw
      obtain ⟨w, hb⟩ := List.getElem?_of_mem hb
      have hlt : w < s.lows.length := by rw [hs.1]; exact (List.getElem?_eq_some_iff.mp hb).1
      have hl := List.getElem?_eq_getElem hlt
      obtain ⟨g, hg, hm⟩ := in_gap (hs.2.1 w b _ hb hl) hw' hw.1 (fun e => h0 (e ▸ hw)) hn
      refine h w b g hb ?_ m hm hw'
      unfold Parts.gaps
      rw [List.getElem?_map, hl]
      exact congrArg some hg
    generalize s.plan.map (·.1) = n at key ⊢
    cases n with
    | none => exact fun m hw => key hw nofun
    | some n => exact fun m hw => Decidable.byContradiction fun hf => key hw fun k hk => by cases hk; exact hf

/-- **Without gaps it is exact.** -/
theorem no_gap {s : Parts} (hs : s.Means ρ e i side) (h0 : ¬ Works ρ e i side ((inputs ρ).getD i 0)) (hg : ∀ g ∈ s.gaps side ((inputs ρ).getD i 0), g = none) : Least ρ e i side (s.plan.map (·.1)) :=
  (least_iff hs h0).mpr fun _ _ _ _ h => nomatch hg _ (List.mem_of_getElem? h)

/-- The nearest number in the words of the command's own answer. -/
theorem exactly_iff {s : Parts} (hs : s.Means ρ e i side) {n w : Nat} (hp : s.plan = some (n, w)) : (Answer.exactly n).Means ρ e i side ↔ Least ρ e i side (s.plan.map (·.1)) := by
  rw [hp]
  exact ⟨fun h => h.2.2, fun h => ⟨(hs.2.2 n w hp).1, (hs.2.2 n w hp).2.works, h⟩⟩

/-- **Without gaps "exactly" may be said** (step M208). -/
theorem strongest {s : Parts} (hs : s.Means ρ e i side) (h0 : ¬ Works ρ e i side ((inputs ρ).getD i 0)) {n w : Nat} (hp : s.plan = some (n, w)) (hg : ∀ g ∈ s.gaps side ((inputs ρ).getD i 0), g = none) : (Answer.exactly n).Means ρ e i side :=
  (exactly_iff hs hp).mpr (no_gap hs h0 hg)

/-- Without gaps and without a number that is enough, no number helps. -/
theorem strongest_none {s : Parts} (hs : s.Means ρ e i side) (h0 : ¬ Works ρ e i side ((inputs ρ).getD i 0)) (hp : s.plan = none) (hg : ∀ g ∈ s.gaps side ((inputs ρ).getD i 0), g = none) (m : Nat) : ¬ Works ρ e i side m := by
  have h := no_gap hs h0 hg
  rw [hp] at h
  exact h m

/-- **A number that is said to be enough has a result by the alternative that is named**, whatever is open and wherever a nearer question stopped. -/
theorem enough_works {s : Parts} (hs : s.Means ρ e i side) {n w : Nat} (hp : s.plan = some (n, w)) : ByWay ρ e i side w n ∧ Works ρ e i side n :=
  ⟨(hs.2.2 n w hp).2, (hs.2.2 n w hp).2.works⟩

end Meaning

/-! ## Where no number is left (step M208) -/

/-- Below 0 there is none, also if nothing was excluded. -/
theorem gap_zero (n : Option Nat) : gap? .atMost 0 n .unknown = none := rfl

/-- Between today's number and the next one there is none, also if nothing was excluded. -/
theorem gap_adjacent (t : Nat) : gap? .atLeast t (some (t + 1)) .unknown = none ∧ gap? .atMost (t + 1) (some t) .unknown = none := by
  constructor <;> simp [gap?, next?, Far]

end Cleap.Bridge.M198Gaps
