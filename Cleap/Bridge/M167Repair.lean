import Cleap.Bridge.M157Reached

/-!
# Cleap.Bridge.M167Repair: how one chosen input has to change, with a proof (step M167, an experiment)

doc/TASK-LEAN-AFTER-1258.md M167; doc/reports/REPORT-M167.md. Step M157 takes a contradiction for today's numbers and opens an input afterwards. That fails where the contradiction divides this input's guard. **Here the input is
chosen first.** It is one more unknown of the rows, the other inputs are numbers, and the evidence is about a whole range of it.

* `oneOpen`: the guards' rows with one input open. `oneOpen_sol`: a result at the number `m` of this input satisfies them.
* `Side.Far`: the numbers from today's on, in one direction. A repair is always looked for in one direction.
* `Answer`: the nearest number with a result, a number that has to be reached at least, or none in this direction. `Answer.Means` is the statement.
* `answer?`: the answer from a proposed number, a derivation and perhaps a plan. All is checked here: `answer_ok`. **Without a plan at the number itself the word is never "exactly".**

Inputs are counted from 0, the last public one first. `#logic_neg_find` uses this for an input that the user names (step M167A, `NegFindChange`). No rule or table reads it.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M167Repair

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (Derivation Refused check check_sound)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M50Numbers (read reads_read numberAt?)
open Cleap.Bridge.M148Short
open Cleap.Bridge.M157Reached (put)

/-! ## The rows with one input open -/

/-- The first `p` coefficients, and `c` behind them. -/
def tail : Nat → List Int → Int → List Int
  | 0, _, c => [c]
  | p + 1, [], c => 0 :: tail p [] c
  | p + 1, d :: ds, c => d :: tail p ds c

/-- A row over `p` private unknowns and all inputs, with the numbers `xs` for every input but `i`. **Input `i` becomes the unknown at position `p`.** -/
def close (p i : Nat) (xs : List Nat) (c : Con) : Con :=
  ⟨c.guard, tail p c.cs ((c.cs.drop p).getD i 0), c.k + dot (c.cs.drop p) (xs.set i 0)⟩

/-- The number of unknowns, and the rows of the guards. Today's number of input `i` isn't in them (`oneOpen_put`). -/
def oneOpen {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) : Nat × List Con :=
  (privates e + 1, (openSystem e).2.map (close (privates e) i (inputs ρ)))

theorem dot_set : ∀ (cs : List Int) (xs : List Nat) (i : Nat), dot cs xs = cs.getD i 0 * (xs.getD i 0 : Nat) + dot cs (xs.set i 0)
  | [], xs, i => by
    show 0 = 0 * _ + dot [] (xs.set i 0)
    rw [Int.zero_mul]; rfl
  | c :: cs, [], i => by
    show 0 = _ * ((0 : Nat) : Int) + 0
    omega
  | c :: cs, x :: xs, 0 => by
    show c * (x : Int) + dot cs xs = c * (x : Int) + (c * ((0 : Nat) : Int) + dot cs xs)
    omega
  | c :: cs, x :: xs, i + 1 => by
    show c * (x : Int) + dot cs xs = cs.getD i 0 * (xs.getD i 0 : Nat) + (c * (x : Int) + dot cs (xs.set i 0))
    rw [dot_set cs xs i]; omega

/-- The other inputs are the same after the change. -/
theorem others_put : ∀ {Γ : Ctx} (ρ : Env Γ) (i m : Nat), (inputs (put ρ i m)).set i 0 = (inputs ρ).set i 0
  | [], .nil, _, _ => rfl
  | a :: _, .cons _ _, 0, _ => by cases a <;> rfl
  | a :: _, .cons v ρ, i + 1, m => by cases a <;> exact congrArg (List.cons (v.num?.getD 0)) (others_put ρ i m)

/-- Whether input `i` is a number at all. -/
def isNumber (Γ : Ctx) (i : Nat) : Bool := match Γ[i]? with
  | some .nat => true
  | _ => false

theorem input_put : ∀ {Γ : Ctx} (ρ : Env Γ) (i m : Nat), isNumber Γ i = true → (inputs (put ρ i m)).getD i 0 = m
  | [], .nil, _, _, h => nomatch h
  | a :: _, .cons _ ρ, 0, m, h => by
    cases a <;> first | exact absurd h Bool.false_ne_true | skip
    show ((Val.ofNat m).num?.getD 0) = m
    rw [PairSound.num?_ofNat]; rfl
  | a :: _, .cons _ ρ, i + 1, m, h => by cases a <;> exact input_put ρ i m h

variable {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {i : Nat}

/-- **The rows don't depend on today's number of this input.** -/
theorem oneOpen_put (m : Nat) : oneOpen (put ρ i m) e i = oneOpen ρ e i := by
  unfold oneOpen close
  rw [others_put]

theorem dot_tail : ∀ {p : Nat} (cs : List Int) (c : Int) (x : List Nat) (z : Nat), x.length = p → dot (tail p cs c) (x ++ [z]) = dot (cs.take p) x + c * z
  | 0, cs, c, [], z, _ => by
    show c * (z : Int) + 0 = 0 + c * z
    omega
  | p + 1, [], c, x :: xs, z, h => by
    have := dot_tail [] c xs z (Nat.succ.inj h)
    show 0 * (x : Int) + dot (tail p [] c) (xs ++ [z]) = 0 + c * z
    rw [this, List.take_nil, Int.zero_mul]
    show 0 + (dot [] xs + c * z) = 0 + c * z
    rw [show dot [] xs = 0 by cases xs <;> rfl]; omega
  | p + 1, d :: ds, c, x :: xs, z, h => by
    have := dot_tail ds c xs z (Nat.succ.inj h)
    show d * (x : Int) + dot (tail p ds c) (xs ++ [z]) = (d * (x : Int) + dot (ds.take p) xs) + c * z
    rw [this]; omega

theorem close_holds {p : Nat} {x xs : List Nat} {c : Con} (hx : x.length = p) (h : c.holds (x ++ xs) = true) : (close p i xs c).holds (x ++ [xs.getD i 0]) = true := by
  have h := of_decide_eq_true h
  apply decide_eq_true
  rw [dot_append, hx, dot_set (c.cs.drop p) xs i] at h
  show dot (tail p c.cs ((c.cs.drop p).getD i 0)) (x ++ [xs.getD i 0]) + (c.k + dot (c.cs.drop p) (xs.set i 0)) ≤ 0
  rw [dot_tail _ _ _ _ hx]; omega

/-- **A result at the number `m` of this input satisfies the rows**, with some private numbers and `m` behind them. -/
theorem oneOpen_sol (hi : isNumber Γ i = true) {m : Nat} {v : Val .nat} (hv : Total v) (hd : Derives (put ρ i m) e v) :
    ∃ x : List Nat, x.length = privates e ∧ Sol (oneOpen ρ e i).2 (x ++ [m]) := by
  obtain ⟨x, hx, -, hs⟩ := open_sol (as := []) hv hd nofun
  refine ⟨x, hx, ?_⟩
  rw [← oneOpen_put m]
  intro c hc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
  have := close_holds (i := i) hx (hs g (List.mem_append_left _ hg))
  rwa [input_put ρ i m hi] at this

/-! ## One direction -/

/-- `m` is `a` or further in this direction: at least `a`, or at most. -/
def Far (side : Side) (a m : Nat) : Prop := match side with
  | .atLeast => a ≤ m
  | .atMost => m ≤ a

instance {side : Side} {a m : Nat} : Decidable (Far side a m) := by unfold Far; split <;> infer_instance

/-- That the open input is `a` or further. -/
def reach (side : Side) (a : Nat) : Bound := ⟨0, side, a⟩

/-- That it isn't: at most `a - 1`, or at least `a + 1`. -/
def short (side : Side) (a : Nat) : Bound := match side with
  | .atLeast => ⟨0, .atMost, (a : Int) - 1⟩
  | .atMost => ⟨0, .atLeast, (a : Int) + 1⟩

theorem reach_iff {side : Side} {a m : Nat} : (reach side a).Holds [m] ↔ Far side a m := by
  cases side with
  | atLeast =>
    show ((a : Nat) : Int) ≤ (m : Nat) ↔ a ≤ m
    constructor <;> intro _ <;> omega
  | atMost =>
    show ((m : Nat) : Int) ≤ (a : Nat) ↔ m ≤ a
    constructor <;> intro _ <;> omega

theorem short_iff {side : Side} {a m : Nat} : (short side a).Holds [m] ↔ ¬ Far side a m := by
  cases side with
  | atLeast =>
    show ((m : Nat) : Int) ≤ (a : Int) - 1 ↔ ¬ a ≤ m
    constructor <;> intro _ <;> omega
  | atMost =>
    show (a : Int) + 1 ≤ ((m : Nat) : Int) ↔ ¬ m ≤ a
    constructor <;> intro _ <;> omega

/-- The rows for a range of the open input. -/
def ranged (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) (bs : List Bound) : Nat × List Con :=
  let s := oneOpen ρ e i; (s.1, s.2 ++ bs.map (Bound.row s.1 (privates e)))

/-- **Evidence against a whole range**: no number of this input that keeps to the bounds has a result. -/
theorem ranged_none (hi : isNumber Γ i = true) {bs : List Bound} {D : Derivation} (h : check (ranged ρ e i bs).1 (ranged ρ e i bs).2 D = none) {m : Nat}
    (hm : ∀ b ∈ bs, b.Holds [m]) {v : Val .nat} (hv : Total v) : ¬ Derives (put ρ i m) e v := fun hd => by
  obtain ⟨x, hx, hs⟩ := oneOpen_sol hi hv hd
  refine check_sound h (y := x ++ [m]) fun c hc => ?_
  rcases List.mem_append.mp hc with hc | hc
  · exact hs c hc
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have := Bound.row_holds (x := x) (hm b hb)
    rwa [List.length_append, hx] at this

/-! ## The answer -/

/-- **How the chosen input has to change in one direction.** -/
inductive Answer where
  /-- The nearest number with a result. -/
  | exactly (n : Nat)
  /-- Every number with a result is `n` or further. That `n` is enough isn't said. -/
  | atLeast (n : Nat)
  /-- No number in this direction has a result. -/
  | never
  deriving DecidableEq, Repr

/-- `m` is in this direction from today's number, and there is a result at it. -/
def Works (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) (m : Nat) : Prop :=
  Far side ((inputs ρ).getD i 0) m ∧ ∃ v, Total v ∧ Derives (put ρ i m) e v

/-- **What the answer says.** All other inputs are as today. Today's number has no result in any of the three. -/
def Answer.Means (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) : Answer → Prop
  | .exactly n => n ≠ (inputs ρ).getD i 0 ∧ Works ρ e i side n ∧ ∀ m, Works ρ e i side m → Far side n m
  | .atLeast n => n ≠ (inputs ρ).getD i 0 ∧ Far side ((inputs ρ).getD i 0) n ∧ ∀ m, Works ρ e i side m → Far side n m
  | .never => ∀ m, ¬ Works ρ e i side m

/-- What a search proposes. It is trusted in nothing. -/
inductive Found where
  /-- No result up to `n`, by `D`, and perhaps a plan at `n`, with the outermost private number first. -/
  | upTo (n : Nat) (D : Derivation) (plan : Option (List Nat))
  | never (D : Derivation)
  deriving Repr

/-- Why there is no answer. -/
inductive Withheld where
  /-- Input `i` isn't a number, or there is no such input. -/
  | input
  /-- The proposed number is today's, or in the other direction. -/
  | direction
  | refused (r : Refused)
  deriving DecidableEq, Repr

/-- **The answer.** A plan that is wrong or missing only costs the word "exactly". -/
def answer? (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) (f : Found) : Except Withheld Answer :=
  let a := (inputs ρ).getD i 0
  if isNumber Γ i then match f with
    | .never D => match check (ranged ρ e i [reach side a]).1 (ranged ρ e i [reach side a]).2 D with
      | some r => .error (.refused r)
      | none => .ok .never
    | .upTo n D plan =>
      if n ≠ a ∧ Far side a n then match check (ranged ρ e i [reach side a, short side n]).1 (ranged ρ e i [reach side a, short side n]).2 D with
        | some r => .error (.refused r)
        | none => .ok (if plan.any fun us => (numberAt? us (read (put ρ i n)) e).isSome then .exactly n else .atLeast n)
      else .error .direction
  else .error .input

theorem answer_ok {side : Side} {f : Found} {a : Answer} (h : answer? ρ e i side f = .ok a) : a.Means ρ e i side := by
  unfold answer? at h
  dsimp only at h
  split at h
  · rename_i hi
    split at h
    · split at h
      · cases h
      · rename_i hD
        cases h
        exact fun m ⟨hm, v, hv, hd⟩ => ranged_none hi hD (fun b hb => List.mem_singleton.mp hb ▸ reach_iff.mpr hm) hv hd
    · split at h
      · rename_i n D plan hn
        split at h
        · cases h
        · rename_i hD
          have least : ∀ m, Works ρ e i side m → Far side n m := fun m ⟨hm, v, hv, hd⟩ => Decidable.byContradiction fun hf =>
            ranged_none hi hD (fun b hb => by
              cases hb with
              | head => exact reach_iff.mpr hm
              | tail _ hb => exact List.mem_singleton.mp hb ▸ short_iff.mpr hf) hv hd
          cases h
          split
          · rename_i hp
            cases plan with
            | none => cases hp
            | some us => exact ⟨hn.1, ⟨hn.2, M50Numbers.anyResult (reads_read _) hp⟩, least⟩
          · exact ⟨hn.1, hn.2, least⟩
      · cases h
  · cases h

/-- **Today there is no result**, whatever the answer is. -/
theorem Answer.Means.today {side : Side} {a : Answer} (h : a.Means ρ e i side) : ¬ Works ρ e i side ((inputs ρ).getD i 0) := by
  have back : ∀ {n : Nat}, n ≠ (inputs ρ).getD i 0 → Far side ((inputs ρ).getD i 0) n → ¬ Far side n ((inputs ρ).getD i 0) := by
    intro n hn hf hb
    cases side with
    | atLeast =>
      exact hn (Nat.le_antisymm hb hf)
    | atMost =>
      exact hn (Nat.le_antisymm hf hb)
  cases a with
  | exactly n => exact fun hw => back h.1 h.2.1.1 (h.2.2 _ hw)
  | atLeast n => exact fun hw => back h.1 h.2.1 (h.2.2 _ hw)
  | never => exact h _

/-- **The number is the only one**: two exact answers in one direction are the same. -/
theorem exactly_unique {side : Side} {n m : Nat} (h : (Answer.exactly n).Means ρ e i side) (h' : (Answer.exactly m).Means ρ e i side) : n = m := by
  have h1 := h.2.2 m h'.2.1
  have h2 := h'.2.2 n h.2.1
  cases side with
  | atLeast =>
    exact Nat.le_antisymm h1 h2
  | atMost =>
    exact Nat.le_antisymm h2 h1

end Cleap.Bridge.M167Repair
