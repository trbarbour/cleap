import Cleap.Bridge.M46Allow
import Cleap.Bridge.M56Scale

/-!
# Cleap.Bridge.M118Lost: why dividing a row can lose a point (step M118, an experiment)

doc/TASK-LEAN-AFTER-976.md M118 (PR 1017); doc/reports/REPORT-M118.md. Step M56 divides a guard by the common divisor of its coefficients. The solutions stay the same
(`M56Scale.scaled_sol`). The point that the finder reaches need not. Here is that for a family with two parameters, `2a + 2b ≥ 2n - 1` and `b ≥ s · a`:

* `lost`: for all `s, n ≥ 1` where `s + 1` doesn't divide `n`, the finder has the point `(0, n)` from the guards as they are, and **no limits give it a point from the
  divided guards**. Step M56's example `2a + 2b ≥ 9`, `b ≥ 3a` is `s = 3, n = 5`.
* `lost_closed`: it stops because nothing new follows, so more rounds, steps, facts or divisors can't help. `lost_scaled`: the same of step M56's own finder.
* `kept`: where `s + 1` divides `n`, both have the point `(n / (s + 1), s · n / (s + 1))`.
* `order_kept`: **the divided guards in the other order have a point again**, for all `s, n ≥ 1`. So the loss isn't a matter of what the divided rows say. The search for
  a largest value enters the first column by name (Bland's rule). From the guards as they are, the rounded row is a derived line, whose name comes after every guard's.
  In the divided request it has the guard's own name, and comes first.

* `origin_kept`: **if no guard has a constant above 0, dividing keeps the point**, for any number of unknowns and any coefficients. `primitive_kept`: a request without
  common divisors stays as it is.

The tables are followed step by step, with `s` and `n` as variables.
-/

namespace Cleap.Bridge.M118Lost

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound hiding find rounds Limits Work
open Cleap.Bridge.M46Allow
open Cleap.Bridge.AbsCases (lin2)
open Cleap.Bridge.M56Scale (scaled primitive divides common)

/-! ## One step of the simplex method, by its three choices -/

/-- The equation that `settle` repairs next. -/
def worst (t : Tab) : Option Eqn := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
  if 0 ≤ r.const then best else match best with
  | some b => if Src.before r.owner b.owner then some r else best
  | none => some r

/-- The equation that limits the growth of column `q`. -/
def leaves (t : Tab) (q : Nat) : Option Eqn := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
  let x := r.entries.getD q 0
  if x ≤ 0 then best else match best with
  | none => some r
  | some b =>
    let y := b.entries.getD q 0
    if r.const * y < b.const * x || (r.const * y == b.const * x && Src.before r.owner b.owner) then some r else best

theorem settle_step {t u : Tab} {r : Eqn} {q : Nat} (h1 : worst t = some r) (h2 : t.enters r (· < 0) = some q) (h3 : t.pivot r q = u) (f : Nat) :
    t.settle (f + 1) = u.settle f := by
  rw [Tab.settle]
  change (match worst t with | none => _ | some r => _) = _
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]

theorem settle_spent {t : Tab} {r : Eqn} {q : Nat} (h1 : worst t = some r) (h2 : t.enters r (· < 0) = some q) : t.settle 0 = (.spent, 0) := by
  rw [Tab.settle.eq_def]
  change (match worst t with | none => _ | some r => _) = _
  rw [h1]; dsimp only; rw [h2]

theorem settle_reached {t : Tab} (h1 : worst t = none) (f : Nat) : t.settle f = (.reached t, f) := by
  rw [Tab.settle.eq_def]
  change (match worst t with | none => _ | some r => _) = _
  rw [h1]

theorem bound_step {t u : Tab} {j q : Nat} {r p : Eqn} (h1 : t.eqns.find? (·.owner == .unknown j) = some r) (h2 : t.enters r (· < 0) = some q)
    (h3 : leaves t q = some p) (h4 : t.pivot p q = u) (f : Nat) : t.bound j (f + 1) = u.bound j f := by
  rw [Tab.bound.eq_def]
  dsimp only
  rw [h1]; dsimp only; rw [h2]; dsimp only
  change (match leaves t q, f + 1 with | none, _ => _ | some _, 0 => _ | some p, fuel + 1 => _) = _
  rw [h3]; dsimp only; rw [h4]

theorem bound_open {t : Tab} {j q : Nat} {r : Eqn} (h1 : t.eqns.find? (·.owner == .unknown j) = some r) (h2 : t.enters r (· < 0) = some q)
    (h3 : leaves t q = none) (f : Nat) : t.bound j f = (.unbounded t, f) := by
  rw [Tab.bound.eq_def]
  dsimp only
  rw [h1]; dsimp only; rw [h2]; dsimp only
  change (match leaves t q, f with | none, _ => _ | some _, 0 => _ | some p, fuel + 1 => _) = _
  rw [h3]

theorem quot {a b c : Int} (hb : 0 < b) (h : a = b * c) : a / b = c := by subst h; exact Int.mul_ediv_cancel_left _ (by omega)

/-- Works a table's choice or step out, where the facts about signs are given. -/
macro "table" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [worst, leaves, Tab.enters, Src.before, Src.key, Tab.pivot, $ts,*])

/-! ## The tables of the divided guards `a + b ≥ N`, `b ≥ S · a` -/

section Tables

variable (S N : Int)

def D0 : Tab := ⟨1, [.unknown 0, .unknown 1], [⟨.row 0, [-1, -1], -N⟩, ⟨.row 1, [S, -1], 0⟩]⟩
def D1 : Tab := ⟨1, [.row 0, .unknown 1], [⟨.unknown 0, [-1, 1], N⟩, ⟨.row 1, [S, -(S + 1)], -(S * N)⟩]⟩
/-- The corner `a = N / (S + 1)`. Here the unknowns have no largest value, and the first column shows it: no step is made. -/
def D2 : Tab := ⟨S + 1, [.row 0, .row 1], [⟨.unknown 0, [-1, 1], N⟩, ⟨.unknown 1, [-S, -1], S * N⟩]⟩

/-! The same, with the guards in the other order. -/

def E0 : Tab := ⟨1, [.unknown 0, .unknown 1], [⟨.row 0, [S, -1], 0⟩, ⟨.row 1, [-1, -1], -N⟩]⟩
def E1 : Tab := ⟨1, [.row 1, .unknown 1], [⟨.row 0, [S, -(S + 1)], -(S * N)⟩, ⟨.unknown 0, [-1, 1], N⟩]⟩
def E2 : Tab := ⟨S + 1, [.row 1, .row 0], [⟨.unknown 1, [-S, -1], S * N⟩, ⟨.unknown 0, [-1, 1], N⟩]⟩
/-- One step on, to the corner `a = 0`. -/
def E3 : Tab := ⟨1, [.row 1, .unknown 0], [⟨.unknown 1, [-1, 1], N⟩, ⟨.row 0, [-1, S + 1], N⟩]⟩

/-! The guards as they are, in the second round: `2a + 2b ≥ 2N - 1`, `b ≥ S · a`, and the line `a + b ≥ N`. -/

def T0 : Tab := ⟨1, [.unknown 0, .unknown 1], [⟨.row 0, [-2, -2], -(2 * N - 1)⟩, ⟨.row 1, [S, -1], 0⟩, ⟨.line 0, [-1, -1], -N⟩]⟩
def T1 : Tab := ⟨2, [.row 0, .unknown 1], [⟨.unknown 0, [-1, 2], 2 * N - 1⟩, ⟨.row 1, [S, -(2 * (S + 1))], -(S * (2 * N - 1))⟩, ⟨.line 0, [-1, 0], -1⟩]⟩
def T2 : Tab := ⟨2 * (S + 1), [.row 0, .row 1],
  [⟨.unknown 0, [-1, 2], 2 * N - 1⟩, ⟨.unknown 1, [-S, -2], S * (2 * N - 1)⟩, ⟨.line 0, [-(S + 1), 0], -(S + 1)⟩]⟩
/-- The corner of `D2`, but the rounded row is called `line 0` here, and comes after `row 1`. -/
def T3 : Tab := ⟨S + 1, [.line 0, .row 1], [⟨.unknown 0, [-1, 1], N⟩, ⟨.unknown 1, [-S, -1], S * N⟩, ⟨.row 0, [-(2 * (S + 1)), 0], S + 1⟩]⟩
def T4 : Tab := ⟨1, [.line 0, .unknown 0], [⟨.row 1, [-1, S + 1], N⟩, ⟨.unknown 1, [-1, 1], N⟩, ⟨.row 0, [-2, 0], 1⟩]⟩

/-! And in the first round, before there is a line. -/

def U0 : Tab := ⟨1, [.unknown 0, .unknown 1], [⟨.row 0, [-2, -2], -(2 * N - 1)⟩, ⟨.row 1, [S, -1], 0⟩]⟩
def U1 : Tab := ⟨2, [.row 0, .unknown 1], [⟨.unknown 0, [-1, 2], 2 * N - 1⟩, ⟨.row 1, [S, -(2 * (S + 1))], -(S * (2 * N - 1))⟩]⟩
def U2 : Tab := ⟨2 * (S + 1), [.row 0, .row 1], [⟨.unknown 0, [-1, 2], 2 * N - 1⟩, ⟨.unknown 1, [-S, -2], S * (2 * N - 1)⟩]⟩

variable {S N}

theorem worst_D0 (h : 0 < N) : worst (D0 S N) = some ⟨.row 0, [-1, -1], -N⟩ := by table [D0, show ¬ N ≤ 0 by omega]

theorem worst_D1 (h : 0 < N) (hS : 0 < S) : worst (D1 S N) = some ⟨.row 1, [S, -(S + 1)], -(S * N)⟩ := by
  table [D1, show 0 ≤ N by omega, Int.not_le.mpr (Int.mul_pos hS h)]

theorem enters_D1 (hS : 0 < S) : (D1 S N).enters ⟨.row 1, [S, -(S + 1)], -(S * N)⟩ (· < 0) = some 1 := by
  table [D1, show 0 < S + 1 by omega, show 0 ≤ S by omega]

theorem settle_D0 (h : 0 < N) (f : Nat) : (D0 S N).settle (f + 1) = (D1 S N).settle f := by
  refine settle_step (q := 0) (worst_D0 h) (by table [D0]) ?_ f
  table [D0, D1, Int.mul_neg]; omega

theorem settle_D1 (h : 0 < N) (hS : 0 < S) (f : Nat) : (D1 S N).settle (f + 1) = (D2 S N).settle f := by
  refine settle_step (worst_D1 h hS) (enters_D1 hS) ?_ f
  table [D1, D2, show 0 < S + 1 by omega]
  rw [Int.mul_neg, Int.mul_add, Int.mul_comm N S]; exact ⟨by omega, by omega⟩

theorem settle_D2 (h : 0 < N) (hS : 0 < S) (f : Nat) : (D2 S N).settle f = (.reached (D2 S N), f) :=
  settle_reached (by table [D2, show 0 ≤ N by omega, Int.mul_nonneg (show 0 ≤ S by omega) (show 0 ≤ N by omega)]) f

theorem bound_D2 (hS : 0 < S) (f : Nat) : (D2 S N).bound 0 f = (.unbounded (D2 S N), f) ∧ (D2 S N).bound 1 f = (.unbounded (D2 S N), f) := by
  have h1 : ¬ S ≤ 0 := by omega
  have h2 : 0 ≤ S := by omega
  exact ⟨bound_open (r := ⟨.unknown 0, [-1, 1], N⟩) (q := 0) (by table [D2]) (by table [D2]) (by table [D2, h1, h2]) f,
    bound_open (r := ⟨.unknown 1, [-S, -1], S * N⟩) (q := 0) (by table [D2]) (by table [D2, h1]) (by table [D2, h1, h2]) f⟩

theorem settle_E (h : 0 < N) (hS : 0 < S) (f : Nat) : (E0 S N).settle (f + 2) = (.reached (E2 S N), f) := by
  have h1 : ¬ N ≤ 0 := by omega
  have h2 : 0 ≤ N := by omega
  have h3 : ¬ S * N ≤ 0 := Int.not_le.mpr (Int.mul_pos hS h)
  have h4 : 0 ≤ S * N := Int.mul_nonneg (by omega) h2
  have h5 : 0 < S + 1 := by omega
  have h6 : 0 ≤ S := by omega
  rw [settle_step (u := E1 S N) (r := ⟨.row 1, [-1, -1], -N⟩) (q := 0) (by table [E0, h1]) (by table [E0]) (by table [E0, E1, Int.mul_neg]; omega) (f + 1),
    settle_step (u := E2 S N) (r := ⟨.row 0, [S, -(S + 1)], -(S * N)⟩) (q := 1) (by table [E1, h2, h3]) (by table [E1, h5, h6])
      (by table [E1, E2, h5]; rw [Int.mul_neg, Int.mul_add, Int.mul_comm N S]; exact ⟨by omega, by omega⟩) f]
  exact settle_reached (by table [E2, h2, h4]) f

theorem bound_E (hS : 0 < S) (f : Nat) : (E2 S N).bound 0 f = (.unbounded (E2 S N), f) ∧ (E2 S N).bound 1 (f + 1) = (.unbounded (E3 S N), f) := by
  have h1 : ¬ S ≤ 0 := by omega
  have h2 : 0 ≤ S := by omega
  have h5 : 0 < S + 1 := by omega
  refine ⟨bound_open (r := ⟨.unknown 0, [-1, 1], N⟩) (q := 0) (by table [E2]) (by table [E2]) (by table [E2, h2]) f, ?_⟩
  rw [bound_step (u := E3 S N) (r := ⟨.unknown 1, [-S, -1], S * N⟩) (p := ⟨.unknown 0, [-1, 1], N⟩) (q := 1) (by table [E2]) (by table [E2, h1])
    (by table [E2]) (by
      table [E2, E3]
      refine ⟨quot h5 (by omega), quot h5 ?_⟩
      rw [Int.add_mul]; omega) f]
  exact bound_open (r := ⟨.unknown 1, [-1, 1], N⟩) (q := 0) (by table [E3]) (by table [E3]) (by table [E3]) f

theorem step_T1 : (2 * (S + 1) - 2 * S) / 2 = 1 ∧ -(((2 * N - 1) * -(2 * (S + 1)) - 2 * -(S * (2 * N - 1))) / 2) = 2 * N - 1 := by
  have e : (2 * N - 1) * (2 * (S + 1)) = 2 * (S * (2 * N - 1)) + 2 * (2 * N - 1) := by
    rw [Int.mul_left_comm, Int.mul_add, Int.mul_comm _ S]; omega
  refine ⟨by omega, ?_⟩
  rw [Int.mul_neg, e, quot (c := -(2 * N - 1)) (by omega) (by omega)]; omega

theorem settle_T (h : 0 < N) (hS : 0 < S) (f : Nat) : (T0 S N).settle (f + 3) = (.reached (T3 S N), f) := by
  have h0 : ¬ N ≤ 0 := by omega
  have h1 : ¬ 2 * N ≤ 1 := by omega
  have h2 : 1 ≤ 2 * N := by omega
  have h3 : ¬ S * (2 * N - 1) ≤ 0 := Int.not_le.mpr (Int.mul_pos hS (by omega))
  have h4 : 0 ≤ S * (2 * N - 1) := Int.mul_nonneg (by omega) (by omega)
  have h5 : 0 < S + 1 := by omega
  have h6 : 0 ≤ S := by omega
  have h7 : ¬ S + 1 ≤ 0 := by omega
  have h8 : 0 ≤ S + 1 := by omega
  have h9 : 0 ≤ S * N := Int.mul_nonneg h6 (by omega)
  have h10 : 0 ≤ N := by omega
  have h11 : ¬ 2 * N - 1 ≤ 0 := by omega
  have h12 : 0 < 2 * (S + 1) := by omega
  rw [settle_step (u := T1 S N) (r := ⟨.row 0, [-2, -2], -(2 * N - 1)⟩) (q := 0) (by table [T0, h0, h11]) (by table [T0])
      (by table [T0, T1]; simp only [Int.mul_neg, and_true]; exact ⟨by omega, by omega⟩) (f + 2),
    settle_step (u := T2 S N) (r := ⟨.row 1, [S, -(2 * (S + 1))], -(S * (2 * N - 1))⟩) (q := 1) (by table [T1, h2, h3]) (by table [T1, h12, h6])
      (by table [T1, T2, h12]; exact step_T1) (f + 1),
    settle_step (u := T3 S N) (r := ⟨.line 0, [-(S + 1), 0], -(S + 1)⟩) (q := 0) (by table [T2, h2, h4, h7]) (by table [T2, h5]) (by
      have e1 : (2 * N - 1) * (S + 1) + (S + 1) = 2 * (S + 1) * N := by
        rw [show (2 * N - 1) * (S + 1) + (S + 1) = (2 * N - 1) * (S + 1) + 1 * (S + 1) by omega, ← Int.add_mul, show 2 * N - 1 + 1 = 2 * N by omega,
          Int.mul_assoc, Int.mul_assoc, Int.mul_comm N]
      have e2 : S * (2 * N - 1) * (S + 1) + S * (S + 1) = 2 * (S + 1) * (S * N) := by
        rw [Int.mul_assoc, ← Int.mul_add, e1, Int.mul_left_comm]
      table [T2, T3, h5]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [quot (c := -1) h5 (by omega)]; rfl
      · rw [quot (c := -N) (by omega) (by simp only [Int.mul_neg]; omega)]; omega
      · exact quot (by omega) (by omega)
      · rw [quot (c := -(S * N)) (by omega) (by simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]; omega)]; omega) f]
  exact settle_reached (by table [T3, h8, h9, h10]) f

theorem bound_T (hS : 0 < S) (f : Nat) : (T3 S N).bound 0 f = (.unbounded (T3 S N), f) ∧ (T3 S N).bound 1 (f + 1) = (.unbounded (T4 S N), f) := by
  have h2 : 0 ≤ S := by omega
  have h5 : 0 < S + 1 := by omega
  have h1 : ¬ S ≤ 0 := by omega
  have h6 : S + 1 ≠ 0 := by omega
  have h7 : 0 ≤ 2 * (S + 1) := by omega
  refine ⟨bound_open (r := ⟨.unknown 0, [-1, 1], N⟩) (q := 0) (by table [T3]) (by table [T3]) (by table [T3, h2, h7]) f, ?_⟩
  rw [bound_step (u := T4 S N) (r := ⟨.unknown 1, [-S, -1], S * N⟩) (p := ⟨.unknown 0, [-1, 1], N⟩) (q := 1) (by table [T3]) (by table [T3, h1])
    (by table [T3, h7]) (by
      table [T3, T4, h6]
      refine ⟨⟨quot h5 (by omega), quot h5 ?_⟩, quot h5 (by omega)⟩
      rw [Int.add_mul]; omega) f]
  exact bound_open (r := ⟨.unknown 1, [-1, 1], N⟩) (q := 0) (by table [T4]) (by table [T4]) (by table [T4]) f

theorem settle_U (h : 0 < N) (hS : 0 < S) (f : Nat) : (U0 S N).settle (f + 2) = (.reached (U2 S N), f) := by
  have h2 : 1 ≤ 2 * N := by omega
  have h3 : ¬ S * (2 * N - 1) ≤ 0 := Int.not_le.mpr (Int.mul_pos hS (by omega))
  have h4 : 0 ≤ S * (2 * N - 1) := Int.mul_nonneg (by omega) (by omega)
  have h5 : 0 < S + 1 := by omega
  have h6 : 0 ≤ S := by omega
  have h11 : ¬ 2 * N - 1 ≤ 0 := by omega
  have h12 : 0 < 2 * (S + 1) := by omega
  rw [settle_step (u := U1 S N) (r := ⟨.row 0, [-2, -2], -(2 * N - 1)⟩) (q := 0) (by table [U0, h11]) (by table [U0])
      (by table [U0, U1]; simp only [Int.mul_neg, and_true]; omega) (f + 1),
    settle_step (u := U2 S N) (r := ⟨.row 1, [S, -(2 * (S + 1))], -(S * (2 * N - 1))⟩) (q := 1) (by table [U1, h2, h3]) (by table [U1, h12, h6])
      (by table [U1, U2, h12]; exact step_T1) f]
  exact settle_reached (by table [U2, h2, h4]) f

theorem bound_U (hS : 0 < S) (f : Nat) : (U2 S N).bound 0 f = (.unbounded (U2 S N), f) ∧ (U2 S N).bound 1 f = (.unbounded (U2 S N), f) := by
  have h1 : ¬ S ≤ 0 := by omega
  have h2 : 0 ≤ S := by omega
  exact ⟨bound_open (r := ⟨.unknown 0, [-1, 2], 2 * N - 1⟩) (q := 0) (by table [U2]) (by table [U2]) (by table [U2, h2]) f,
    bound_open (r := ⟨.unknown 1, [-S, -2], S * (2 * N - 1)⟩) (q := 0) (by table [U2]) (by table [U2, h1]) (by table [U2, h2]) f⟩

end Tables

/-! ## The cuts of `b ≥ s · a` give nothing new -/

section Slope

variable {gs : List Con} {i g : Nat} {S : Int}

/-- **Divided by any `d ≥ 2`, the row says `⌊S / d⌋ · a ≤ b`**, which the row itself implies. So the facts and lines stay as they are. -/
theorem keep_slope {st : State} {limit d : Nat} (hg : gs[i]? = some ⟨g, [S, -1], 0⟩) (hf : (Src.row i, ([S, -1], 0)) ∈ st.facts) (hS : 0 ≤ S) (hd : 2 ≤ d) :
    keep 2 gs limit st (cut (.row i) ([S, -1], 0) d) = st := by
  have hd0 : (d : Int) ≠ 0 := by omega
  have h1 : (-1 : Int) % (d : Int) = d - 1 := by
    rw [show (-1 : Int) = (d - 1) + d * (-1) by omega, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have h2 : 0 ≤ S % (d : Int) := Int.emod_nonneg _ hd0
  -- The sum, before it is divided.
  have hsum : ∀ look : Src → Except Why Cleap.Bridge.M23Round.Row, look (.row i) = .ok ([S, -1], 0) → look (.unknown 0) = .ok ([-1, 0], 0) →
      look (.unknown 1) = .ok ([0, -1], 0) → total 2 look (cut (.row i) ([S, -1], 0) d).1 = .ok ([S - S % d, -d], 0) := by
    intro look l1 l2 l3
    by_cases h : S % (d : Int) = 0
    · simp [cut, h, h1, total, l1, l3, plus, lin2, show ¬ (d : Int) - 1 < 0 by omega, show ¬ (d : Int) - 1 = 0 by omega]
      omega
    · simp [cut, h, h1, total, l1, l2, l3, plus, lin2, show ¬ (d : Int) - 1 < 0 by omega, show ¬ (d : Int) - 1 = 0 by omega, show ¬ S % (d : Int) < 0 by omega]
      exact ⟨by omega, by omega⟩
  have hp : ∃ p ps, (cut (.row i) ([S, -1], 0) d).1 = (1, .row i) :: p :: ps := by
    by_cases h : S % (d : Int) = 0 <;> simp [cut, h, h1, show ¬ (d : Int) - 1 = 0 by omega]
  have hfact : total 2 (M23Round.find 2 gs st.lines st.lines.length) (cut (.row i) ([S, -1], 0) d).1 = .ok ([S - S % d, -d], 0) :=
    hsum _ (by simp [M23Round.find, hg]) rfl rfl
  have hline : ∀ l : Line, M23Round.find 2 gs (st.lines ++ [l]) (st.lines ++ [l]).length (.line st.lines.length) = .ok l.says := fun l => by
    simp [M23Round.find]
  unfold keep State.add
  obtain ⟨p, ps, hp⟩ := hp
  rw [hp] at hfact ⊢
  have hpush : push 2 gs st.lines (.sum ((1, .row i) :: p :: ps)) =
      some (st.lines ++ [⟨.sum ((1, .row i) :: p :: ps), ([S - S % d, -d], 0)⟩], .line st.lines.length, ([S - S % d, -d], 0)) := by
    unfold push; simp only [derive, hfact]
  have himp : st.facts.any (implied (divide d ([S - S % d, -d], 0)) ·.2) = true := by
    refine List.any_eq_true.mpr ⟨_, hf, ?_⟩
    have h3 : (S - S % (d : Int)) / d ≤ S := by
      rw [quot (c := S / d) (by omega) (by have := Int.mul_ediv_add_emod S d; omega)]
      exact Int.ediv_le_self _ hS
    have h4 : -(d : Int) / d = -1 := by rw [Int.neg_ediv_of_dvd (Int.dvd_refl _), Int.ediv_self hd0]
    simp [implied, divide, ceil, Diff.ceilDiv, h3, h4]
  dsimp only
  rw [hpush, show (cut (.row i) ([S, -1], 0) d).2 = d from rfl]
  simp only [Option.bind_some, show ¬ d ≤ 1 by omega, ite_false]
  generalize hq : push 2 gs _ (.div d _) = q
  cases q with
  | none => rfl
  | some x =>
    obtain ⟨lines, s, r⟩ := x
    have hr : r = divide d ([S - S % d, -d], 0) := by
      unfold push at hq
      simp only [derive, show d ≠ 0 by omega, ite_false, hline] at hq
      cases hl : firstLeft d [S - S % d, -d] 0 with
      | none => rw [hl] at hq; exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hq)).2).2.symm
      | some c => rw [hl] at hq; cases hq
    dsimp only
    rw [hr, himp]; rfl

theorem keep_slopes {st : State} {limit : Nat} (hg : gs[i]? = some ⟨g, [S, -1], 0⟩) (hf : (Src.row i, ([S, -1], 0)) ∈ st.facts) (hS : 0 ≤ S) (todo k : Nat) :
    ((cutsFrom (.row i) ([S, -1], 0) 2 todo).take k).foldl (keep 2 gs limit) st = st := by
  suffices h : ∀ cs : List Cut, (∀ c ∈ cs, ∃ d, 2 ≤ d ∧ c = cut (.row i) ([S, -1], 0) d) → cs.foldl (keep 2 gs limit) st = st from
    h _ fun c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hc)
      exact ⟨d, (List.mem_range'_1.mp hd).1, rfl⟩
  intro cs
  induction cs with
  | nil => exact fun _ => rfl
  | cons c cs ih =>
    intro h
    obtain ⟨d, hd, rfl⟩ := h _ (.head _)
    rw [List.foldl_cons, keep_slope hg hf hS hd]
    exact ih fun c hc => h c (.tail _ hc)

end Slope

/-! ## The requests -/

/-- `2a + 2b ≥ 2n - 1` and `b ≥ s · a`. -/
def guards (s n : Nat) : List Con := [⟨1, [-2, -2], 2 * n - 1⟩, ⟨2, [s, -1], 0⟩]

/-- `a + b ≥ n` and `b ≥ s · a`. -/
def divided (s n : Nat) : List Con := [⟨1, [-1, -1], n⟩, ⟨2, [s, -1], 0⟩]

/-- **These are the guards that step M56 gives the finder.** The second one is primitive and stays as it is. -/
theorem scaled_guards (s n : Nat) : scaled 2 (guards s n) = divided s n := by
  have h1 : common [(s : Int), -1] = 1 := M56Scale.common_of_unit (c := -1) (by simp) rfl
  have h2 : primitive 2 ⟨2, [(s : Int), -1], 0⟩ = ⟨2, [s, -1], 0⟩ := ite_eq_right (by simp [divides, h1])
  have h3 : primitive 2 ⟨1, [-2, -2], 2 * (n : Int) - 1⟩ = ⟨1, [-1, -1], n⟩ := by
    refine (ite_eq_left (by simp [divides, common])).trans ?_
    simp [divide, common, ceil, Diff.ceilDiv]; omega
  show [_, _] = _
  rw [h2, h3]; rfl

/-- **No solution is lost**, for all `s` and `n`. -/
theorem same_solutions (s n : Nat) (y : List Nat) : Sol (divided s n) y ↔ Sol (guards s n) y := scaled_guards s n ▸ M56Scale.scaled_sol 2 (guards s n) y

/-- The points of the guards. -/
theorem sol_iff (s n a b : Nat) : Sol (guards s n) [a, b] ↔ n ≤ a + b ∧ s * a ≤ b := by
  rw [← same_solutions]
  have h : ∀ x : Nat, ((s : Int) * a + (-1 * x + 0) + 0 ≤ 0 ↔ s * a ≤ x) := fun x => by rw [← Int.natCast_mul]; exact ⟨fun h => by omega, fun h => by omega⟩
  simp only [Sol, divided, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Con.holds, dot, decide_eq_true_eq, h]
  exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

section Runs

variable {s n : Nat}

/-- The point of a reply. -/
def point? {n : Nat} {gs : List Con} : Reply n gs → Option (List Nat)
  | .point y .. => some y
  | _ => none

def foundPoint? {n : Nat} {gs : List Con} : Found n gs → Option (List Nat)
  | .replied r => point? r
  | .short .. => none

theorem tryPoint_some {n : Nat} {gs : List Con} {y : List Nat} (hl : y.length = n) (h : Sol gs y) : ∃ r, tryPoint n gs y = some r ∧ point? r = some y :=
  ⟨.point y hl h, dite_eq_left ⟨hl, List.all_eq_true.mpr h⟩, rfl⟩

theorem mod_ne (h : ¬ s + 1 ∣ n) : ¬ (n : Int) % ((s : Int) + 1) = 0 := fun e => h (Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero e))

theorem corner_none {t : Tab} (r : Eqn) (h1 : t.eqns.find? (·.owner == .unknown 0) = some r) (h2 : ¬ r.const % t.den = 0) : t.corner 2 = none := by
  simp [Tab.corner, List.range, List.range.loop, h1, h2]

theorem corner_some {t : Tab} {a b : Nat} (r r' : Eqn) (h1 : t.eqns.find? (·.owner == .unknown 0) = some r) (h2 : t.eqns.find? (·.owner == .unknown 1) = some r')
    (hd : 0 < t.den) (h3 : r.const = t.den * a) (h4 : r'.const = t.den * b) : t.corner 2 = some [a, b] := by
  simp [Tab.corner, List.range, List.range.loop, h1, h2, h3, h4, Int.mul_emod_right, Int.mul_ediv_cancel_left _ (show t.den ≠ 0 by omega)]

/-- Below two steps the search is spent. -/
theorem before_spent (hn : 0 < n) (hs : 0 < s) (limit : Nat) {f : Nat} (hf : f < 2) :
    before 2 (divided s n) limit f (initial (divided s n)) = .done (.stopped .pivots) 0 := by
  have h0 : start 2 (initial (divided s n)).facts = D0 s n := rfl
  have hN : (0 : Int) < n := by omega
  have hS : (0 : Int) < s := by omega
  unfold before
  rw [h0]
  match f, hf with
  | 0, _ => rw [settle_spent (q := 0) (worst_D0 hN) (by table [D0])]
  | 1, _ => rw [settle_D0 hN, settle_spent (worst_D1 hN hS) (enters_D1 hS)]

/-- **One round on the divided guards**: the corner isn't whole, no bound is found, and no step is made for one. -/
theorem before_divided (hn : 0 < n) (hs : 0 < s) (h : ¬ s + 1 ∣ n) (limit f : Nat) :
    before 2 (divided s n) limit (f + 2) (initial (divided s n)) = .go (initial (divided s n)) f := by
  have h0 : start 2 (initial (divided s n)).facts = D0 s n := rfl
  have hN : (0 : Int) < n := by omega
  have hS : (0 : Int) < s := by omega
  have hc : (D2 s n).corner 2 = none := corner_none ⟨.unknown 0, [-1, 1], n⟩ (by table [D2]) (mod_ne h)
  unfold before
  rw [h0, settle_D0 hN, settle_D1 hN hS, settle_D2 hN hS]
  dsimp only
  rw [hc]
  simp only [Option.bind_none, show List.range 2 = [0, 1] from rfl, M30Bound.bounds, (bound_D2 hS f).1, (bound_D2 hS f).2, hc]

/-- The cuts change nothing: the first guard has none, and those of the second one are implied. -/
theorem walk_divided (limit allow : Nat) :
    (walk (keep 2 (divided s n) limit) (initial (divided s n)).facts allow (initial (divided s n))).1 = initial (divided s n) := by
  rw [walk_eq]
  have h : cuts (initial (divided s n)).facts = cutsFrom (.row 1) ([(s : Int), -1], 0) 2 (largest ([(s : Int), -1], 0) - 1) := by
    show cuts [(.row 0, ([-1, -1], (n : Int))), (.row 1, ([(s : Int), -1], 0))] = _
    rw [cuts_cons, cuts_cons]
    exact List.append_nil _
  rw [h]
  exact keep_slopes (g := 2) rfl (.tail _ (.head _)) (by omega) _ _

/-- The rounds end after the first, with "closed", if there are two steps for it. -/
theorem rounds_divided (hn : 0 < n) (hs : 0 < s) (h : ¬ s + 1 ∣ n) (limit k f allow : Nat) (missed : Option Missed) :
    (rounds 2 (divided s n) limit k f allow missed (initial (divided s n))).reply = .stopped (if k = 0 then .rounds else if f < 2 then .pivots else .closed) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [rounds]
    match f with
    | 0 => rw [before_spent hn hs limit (by omega)]; rfl
    | 1 => rw [before_spent hn hs limit (by omega)]; rfl
    | f + 2 =>
      rw [before_divided hn hs h]
      dsimp only
      rw [walk_divided]
      simp [initial]

/-- Where `s + 1` divides `n`, the corner is whole. -/
theorem before_kept {m : Nat} (hm : 0 < m) (hs : 0 < s) (limit f : Nat) :
    ∃ r, before 2 (divided s ((s + 1) * m)) limit (f + 2) (initial (divided s ((s + 1) * m))) = .done r f ∧ point? r = some [m, s * m] := by
  have hn : 0 < (s + 1) * m := Nat.mul_pos (Nat.succ_pos s) hm
  have h0 : start 2 (initial (divided s ((s + 1) * m))).facts = D0 s ((s + 1) * m : Nat) := rfl
  have hN : (0 : Int) < ((s + 1) * m : Nat) := by omega
  have hS : (0 : Int) < s := by omega
  have hc : (D2 s ((s + 1) * m : Nat)).corner 2 = some [m, s * m] :=
    corner_some ⟨.unknown 0, [-1, 1], ((s + 1) * m : Nat)⟩ ⟨.unknown 1, [-s, -1], s * ((s + 1) * m : Nat)⟩ (by table [D2]) (by table [D2])
      (by show (0 : Int) < s + 1; omega) (by simp [D2]) (by simp [D2, Int.mul_left_comm])
  obtain ⟨r, hr, hp⟩ := tryPoint_some (n := 2) (y := [m, s * m]) rfl ((same_solutions s ((s + 1) * m) _).mpr ((sol_iff ..).mpr ⟨by rw [Nat.add_mul]; omega, Nat.le_refl _⟩))
  refine ⟨r, ?_, hp⟩
  unfold before
  rw [h0, settle_D0 hN, settle_D1 hN hS, settle_D2 hN hS]
  dsimp only
  rw [hc]
  simp only [Option.bind_some, hr]

/-! ### The guards as they are -/

/-- After the first round: the rounded row is the line 0. -/
def second (s n : Nat) : State :=
  ⟨[⟨.div 2 (.row 0), ([-1, -1], n)⟩], [(.row 0, ([-2, -2], 2 * n - 1)), (.row 1, ([s, -1], 0)), (.line 0, ([-1, -1], n))], false⟩

/-- **The first round** finds nothing: twice the corner's denominator is even, and `2n - 1` is odd. -/
theorem before_first (hn : 0 < n) (hs : 0 < s) (limit f : Nat) :
    before 2 (guards s n) limit (f + 2) (initial (guards s n)) = .go (initial (guards s n)) f := by
  have h0 : start 2 (initial (guards s n)).facts = U0 s n := rfl
  have hN : (0 : Int) < n := by omega
  have hS : (0 : Int) < s := by omega
  have hc : (U2 s n).corner 2 = none := corner_none ⟨.unknown 0, [-1, 2], 2 * n - 1⟩ (by table [U2]) fun h => by
    have := Int.dvd_trans ⟨_, rfl⟩ (Int.dvd_of_emod_eq_zero h : 2 * ((s : Int) + 1) ∣ 2 * (n : Int) - 1)
    omega
  unfold before
  rw [h0, settle_U hN hS]
  dsimp only
  rw [hc]
  simp only [Option.bind_none, show List.range 2 = [0, 1] from rfl, M30Bound.bounds, (bound_U hS f).1, (bound_U hS f).2, hc]

/-- **One divisor is enough**: 2, for the first guard. The cuts of the second guard change nothing. -/
theorem walk_first (hn : 0 < n) {limit : Nat} (hl : 3 ≤ limit) (allow : Nat) :
    (walk (keep 2 (guards s n) limit) (initial (guards s n)).facts (allow + 1) (initial (guards s n))).1 = second s n := by
  rw [walk_eq]
  have h : cuts (initial (guards s n)).facts =
      cut (.row 0) ([-2, -2], 2 * (n : Int) - 1) 2 :: cutsFrom (.row 1) ([(s : Int), -1], 0) 2 (largest ([(s : Int), -1], 0) - 1) := by
    show cuts [(.row 0, ([-2, -2], 2 * (n : Int) - 1)), (.row 1, ([(s : Int), -1], 0))] = _
    rw [cuts_cons, cuts_cons]
    show _ :: (_ ++ []) = _
    rw [List.append_nil]
  have hk : keep 2 (guards s n) limit (initial (guards s n)) (cut (.row 0) ([-2, -2], 2 * (n : Int) - 1) 2) = second s n := by
    have hc : ceil (2 * (n : Int) - 1) 2 = n := by unfold ceil Diff.ceilDiv; omega
    have h1 : ¬ (n : Int) ≤ 0 := by omega
    simp [-Int.natCast_nonpos_iff, keep, State.add, cut, initial, guards, M23Round.find, push, derive, firstLeft, divide, hc, implied, h1, show ¬ limit ≤ 2 by omega, second]
  rw [h, List.take_succ_cons, List.foldl_cons, hk]
  exact keep_slopes (g := 2) rfl (.tail _ (.head _)) (by omega) _ _

/-- **The second round** always has a point. It takes three steps, and one more where the first corner isn't whole. -/
theorem before_second (hn : 0 < n) (hs : 0 < s) (limit f : Nat) :
    ∃ r f', before 2 (guards s n) limit (f + 4) (second s n) = .done r f' ∧ point? r = some (if s + 1 ∣ n then [n / (s + 1), s * (n / (s + 1))] else [0, n]) := by
  have h0 : start 2 (second s n).facts = T0 s n := rfl
  have hN : (0 : Int) < n := by omega
  have hS : (0 : Int) < s := by omega
  unfold before
  rw [h0, settle_T hN hS]
  dsimp only
  by_cases h : s + 1 ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hc : (T3 s ((s + 1) * m : Nat)).corner 2 = some [m, s * m] :=
      corner_some ⟨.unknown 0, [-1, 1], ((s + 1) * m : Nat)⟩ ⟨.unknown 1, [-s, -1], s * ((s + 1) * m : Nat)⟩ (by table [T3]) (by table [T3])
        (by show (0 : Int) < s + 1; omega) (by simp [T3]) (by simp [T3, Int.mul_left_comm])
    obtain ⟨r, hr, hp⟩ := tryPoint_some (n := 2) (y := [m, s * m]) rfl ((sol_iff s ((s + 1) * m) m (s * m)).mpr ⟨by rw [Nat.add_mul]; omega, Nat.le_refl _⟩)
    refine ⟨r, f + 1, ?_, ?_⟩
    · rw [hc]; simp only [Option.bind_some, hr]
    · rw [hp, ite_eq_left (Nat.dvd_mul_right ..), Nat.mul_div_cancel_left _ (Nat.succ_pos s)]
  · have hc : (T3 s n).corner 2 = none := corner_none ⟨.unknown 0, [-1, 1], n⟩ (by table [T3]) (mod_ne h)
    have hc' : (T4 s n).corner 2 = some [0, n] := by simp [Tab.corner, List.range, List.range.loop, T4]
    obtain ⟨r, hr, hp⟩ := tryPoint_some (n := 2) (y := [0, n]) rfl ((sol_iff s n 0 n).mpr ⟨by omega, Nat.zero_le _⟩)
    refine ⟨r, f, ?_, by rw [hp, ite_eq_right h]⟩
    rw [hc]
    simp only [Option.bind_none, show List.range 2 = [0, 1] from rfl, M30Bound.bounds, (bound_T hS (f + 1)).1, (bound_T hS f).2, hc, hc', Option.bind_some, hr]

/-! ## The finders -/

theorem conclude_point {n : Nat} {gs : List Con} {r : Reply n gs} {y : List Nat} (m : Option Missed) (h : point? r = some y) : foundPoint? (conclude r m) = some y := by
  cases r with
  | point => cases m <;> exact h
  | excluded | stopped => cases h

/-- What the finder has from the guards as they are: the corner if it is whole, and `(0, n)` if not. -/
theorem find_guards (hn : 0 < n) (hs : 0 < s) {lim : Limits} (h1 : 2 ≤ lim.rounds) (h2 : 6 ≤ lim.pivots) (h3 : 3 ≤ lim.facts) (h4 : 1 ≤ lim.divisors) :
    foundPoint? (find lim 2 (guards s n)).1 = some (if s + 1 ∣ n then [n / (s + 1), s * (n / (s + 1))] else [0, n]) := by
  obtain ⟨k, p, l, d⟩ := lim
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' h2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h4
  unfold M46Allow.find
  refine conclude_point _ ?_
  dsimp only at h3 ⊢
  obtain ⟨r, f, hr, hp⟩ := before_second hn hs l p
  have hw := walk_first (s := s) hn h3 d
  rw [rounds, before_first hn hs l (p + 4)]
  dsimp only
  rw [hw, ite_eq_right (by simp [second, initial, guards]), rounds, hr]
  exact hp

/-- **A point is lost by dividing.** For all `s, n ≥ 1` where `s + 1` doesn't divide `n`: the finder has the point `(0, n)` from the guards as they are, with two rounds,
six steps, three facts and one divisor or more. It has none from the divided guards, whatever its limits are. The two requests have the same solutions. -/
theorem lost (hn : 0 < n) (hs : 0 < s) (h : ¬ s + 1 ∣ n) :
    (∀ y, Sol (scaled 2 (guards s n)) y ↔ Sol (guards s n) y) ∧
    (∀ lim : Limits, 2 ≤ lim.rounds → 6 ≤ lim.pivots → 3 ≤ lim.facts → 1 ≤ lim.divisors → foundPoint? (find lim 2 (guards s n)).1 = some [0, n]) ∧
    ∀ lim : Limits, foundPoint? (find lim 2 (scaled 2 (guards s n))).1 = none := by
  refine ⟨M56Scale.scaled_sol 2 _, fun lim h1 h2 h3 h4 => ?_, fun lim => ?_⟩
  · have := find_guards hn hs h1 h2 h3 h4
    rwa [ite_eq_right h] at this
  · rw [scaled_guards]
    have hr := rounds_divided hn hs h lim.facts lim.rounds lim.pivots lim.divisors none
    unfold M46Allow.find
    dsimp only
    show foundPoint? (conclude (rounds 2 (divided s n) lim.facts lim.rounds lim.pivots lim.divisors none (initial (divided s n))).reply _) = none
    rw [hr]
    generalize (rounds 2 (divided s n) lim.facts lim.rounds lim.pivots lim.divisors none (initial (divided s n))).missed = m
    cases m <;> rfl

/-- Why it stops: nothing new to derive. That needs one round and two steps. So no larger limit helps. -/
theorem lost_closed (hn : 0 < n) (hs : 0 < s) (h : ¬ s + 1 ∣ n) (lim : M30Bound.Limits) (h1 : 1 ≤ lim.rounds) (h2 : 2 ≤ lim.pivots) :
    (M30Bound.find lim 2 (scaled 2 (guards s n))).1 = .stopped .closed := by
  rw [scaled_guards]
  have e := rounds_enough (n := 2) (gs := divided s n) lim.facts lim.rounds lim.pivots _ (initial (divided s n)) (Nat.le_refl _)
  have hr := rounds_divided hn hs h lim.facts lim.rounds lim.pivots (needRounds 2 (divided s n) lim.facts lim.rounds lim.pivots (initial (divided s n))) none
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hr
  exact (congrArg Prod.fst e.1).symm.trans hr

/-- Step M56's own finder, whose replies are about the guards as they are. -/
theorem lost_scaled (hn : 0 < n) (hs : 0 < s) (h : ¬ s + 1 ∣ n) (lim : M30Bound.Limits) : (M56Scale.findScaled lim 2 (guards s n)).1.solves = false := by
  rw [(M56Scale.findScaled_same ..).2, scaled_guards]
  have e := rounds_enough (n := 2) (gs := divided s n) lim.facts lim.rounds lim.pivots _ (initial (divided s n)) (Nat.le_refl _)
  have hr := rounds_divided hn hs h lim.facts lim.rounds lim.pivots (needRounds 2 (divided s n) lim.facts lim.rounds lim.pivots (initial (divided s n))) none
  rw [show (M30Bound.find lim 2 (divided s n)).1 = _ from (congrArg Prod.fst e.1).symm.trans hr]
  rfl

/-- **Where `s + 1` divides `n` nothing is lost**: both have the same point. -/
theorem kept (hn : 0 < n) (hs : 0 < s) (h : s + 1 ∣ n) {lim : Limits} (h1 : 2 ≤ lim.rounds) (h2 : 6 ≤ lim.pivots) (h3 : 3 ≤ lim.facts) (h4 : 1 ≤ lim.divisors) :
    foundPoint? (find lim 2 (guards s n)).1 = some [n / (s + 1), s * (n / (s + 1))] ∧
    foundPoint? (find lim 2 (scaled 2 (guards s n))).1 = some [n / (s + 1), s * (n / (s + 1))] := by
  refine ⟨by have := find_guards hn hs h1 h2 h3 h4; rwa [ite_eq_left h] at this, ?_⟩
  rw [scaled_guards]
  obtain ⟨m, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos s)]
  obtain ⟨k, p, l, d⟩ := lim
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' h2
  obtain ⟨r, hr, hp⟩ := before_kept (Nat.pos_of_mul_pos_left hn) hs l (p + 4)
  unfold M46Allow.find
  refine conclude_point _ ?_
  dsimp only
  rw [rounds, hr]
  exact hp

/-- **The order of the guards decides.** The divided guards in the other order have a point, for all `s, n ≥ 1`, in one round and three steps. -/
theorem order_kept (hn : 0 < n) (hs : 0 < s) {lim : Limits} (h1 : 1 ≤ lim.rounds) (h2 : 3 ≤ lim.pivots) :
    foundPoint? (find lim 2 (scaled 2 (guards s n).reverse)).1 = some (if s + 1 ∣ n then [n / (s + 1), s * (n / (s + 1))] else [0, n]) := by
  have hrev : scaled 2 (guards s n).reverse = (divided s n).reverse := by rw [← scaled_guards]; exact List.map_reverse
  have hsol : ∀ a b : Nat, n ≤ a + b → s * a ≤ b → Sol (divided s n).reverse [a, b] := fun a b g1 g2 c hc =>
    (same_solutions s n _).mpr ((sol_iff s n a b).mpr ⟨g1, g2⟩) c (List.mem_reverse.mp hc)
  rw [hrev]
  obtain ⟨k, p, l, d⟩ := lim
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' h2
  have h0 : start 2 (initial (divided s n).reverse).facts = E0 s n := rfl
  have hN : (0 : Int) < n := by omega
  have hS : (0 : Int) < s := by omega
  suffices h : ∃ r f, before 2 (divided s n).reverse l (p + 3) (initial (divided s n).reverse) = .done r f ∧
      point? r = some (if s + 1 ∣ n then [n / (s + 1), s * (n / (s + 1))] else [0, n]) by
    obtain ⟨r, f, hr, hp⟩ := h
    unfold M46Allow.find
    refine conclude_point _ ?_
    dsimp only
    rw [rounds, hr]
    exact hp
  unfold before
  rw [h0, settle_E hN hS (p + 1)]
  dsimp only
  by_cases h : s + 1 ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hc : (E2 s ((s + 1) * m : Nat)).corner 2 = some [m, s * m] :=
      corner_some ⟨.unknown 0, [-1, 1], ((s + 1) * m : Nat)⟩ ⟨.unknown 1, [-s, -1], s * ((s + 1) * m : Nat)⟩ (by table [E2]) (by table [E2])
        (by show (0 : Int) < s + 1; omega) (by simp [E2]) (by simp [E2, Int.mul_left_comm])
    obtain ⟨r, hr, hp⟩ := tryPoint_some (n := 2) (y := [m, s * m]) rfl (hsol m (s * m) (by rw [Nat.add_mul]; omega) (Nat.le_refl _))
    refine ⟨r, p + 1, ?_, ?_⟩
    · rw [hc]; simp only [Option.bind_some, hr]
    · rw [hp, ite_eq_left (Nat.dvd_mul_right ..), Nat.mul_div_cancel_left _ (Nat.succ_pos s)]
  · have hc : (E2 s n).corner 2 = none := corner_none ⟨.unknown 0, [-1, 1], n⟩ (by table [E2]) (mod_ne h)
    have hc' : (E3 s n).corner 2 = some [0, n] := by simp [Tab.corner, List.range, List.range.loop, E3]
    obtain ⟨r, hr, hp⟩ := tryPoint_some (n := 2) (y := [0, n]) rfl (hsol 0 n (by omega) (Nat.zero_le _))
    refine ⟨r, p, ?_, by rw [hp, ite_eq_right h]⟩
    rw [hc]
    simp only [Option.bind_none, show List.range 2 = [0, 1] from rfl, M30Bound.bounds, (bound_E hS (p + 1)).1, (bound_E hS p).2, hc, hc', Option.bind_some, hr]

end Runs

/-! ## Where the candidate is never lost -/

section Origin

variable {n : Nat} {gs : List Con}

theorem dot_zeros_right : ∀ (cs : List Int) (n : Nat), dot cs (List.replicate n 0) = 0
  | [], _ => by cases ‹Nat› <;> rfl
  | _ :: _, 0 => rfl
  | c :: cs, n + 1 => by
    show c * ((0 : Nat) : Int) + dot cs (List.replicate n 0) = 0
    rw [dot_zeros_right cs n]; simp

/-- Dividing keeps a constant of 0 or less so. -/
theorem primitive_nonpos {c : Con} (h : c.k ≤ 0) : (primitive n c).k ≤ 0 := by
  unfold primitive
  split
  · have := Int.ediv_nonneg (show 0 ≤ -c.k by omega) (Int.natCast_nonneg (common c.cs))
    show -(-c.k / (common c.cs : Int)) ≤ 0
    omega
  · exact h

theorem worst_none {t : Tab} (h : ∀ r ∈ t.eqns, 0 ≤ r.const) : worst t = none := by
  obtain ⟨d, cs, es⟩ := t
  induction es with
  | nil => rfl
  | cons r es ih =>
    unfold worst
    rw [List.foldl_cons, ite_eq_left (h r (.head _))]
    exact ih fun r hr => h r (.tail _ hr)

theorem mapM_zero : ∀ (l : List Nat) (f : Nat → Option Nat), (∀ j, f j = some 0) → l.mapM f = some (List.replicate l.length 0)
  | [], _, _ => rfl
  | j :: l, f, h => by rw [List.mapM_cons, h j, mapM_zero l f h]; rfl

/-- **If no constant is above 0, the finder's point is 0**, at once. -/
theorem find_origin (h : ∀ c ∈ gs, c.k ≤ 0) {lim : Limits} (h1 : 1 ≤ lim.rounds) : foundPoint? (find lim n gs).1 = some (List.replicate n 0) := by
  obtain ⟨k, p, l, d⟩ := lim
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have hf : ∀ x ∈ (initial gs).facts, x.2.2 ≤ 0 ∧ ∀ j, (x.1 == Src.unknown j) = false := fun x hx => by
    obtain ⟨⟨c, i⟩, hc, rfl⟩ := List.mem_map.mp hx
    exact ⟨h c (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hc)), fun _ => rfl⟩
  have hs : (start n (initial gs).facts).settle p = (.reached (start n (initial gs).facts), p) := settle_reached (worst_none fun r hr => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have := (hf x hx).1
    show 0 ≤ -x.2.2
    omega) p
  have hc : (start n (initial gs).facts).corner n = some (List.replicate n 0) := by
    refine (mapM_zero _ _ fun j => ?_).trans (by rw [List.length_range])
    have : (start n (initial gs).facts).eqns.find? (·.owner == .unknown j) = none := List.find?_eq_none.mpr fun r hr => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      have := (hf x hx).2 j
      show ¬ (x.1 == Src.unknown j) = true
      rw [this]; exact Bool.false_ne_true
    rw [this]
  obtain ⟨r, hr, hp⟩ := tryPoint_some (n := n) (gs := gs) (y := List.replicate n 0) List.length_replicate fun c hc =>
    decide_eq_true (by rw [dot_zeros_right]; have := h c hc; omega)
  have hb : before n gs l p (initial gs) = .done r p := by
    unfold before
    rw [hs]
    dsimp only
    rw [hc]
    simp only [Option.bind_some, hr]
  unfold M46Allow.find
  refine conclude_point _ ?_
  dsimp only
  rw [rounds, hb]
  exact hp

/-- **Dividing keeps the finder's point where the origin is a solution**, whatever the coefficients, their signs and the number of unknowns are. -/
theorem origin_kept (h : ∀ c ∈ gs, c.k ≤ 0) {lim : Limits} (h1 : 1 ≤ lim.rounds) :
    foundPoint? (find lim n (scaled n gs)).1 = foundPoint? (find lim n gs).1 := by
  rw [find_origin h h1, find_origin (fun c hc => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact primitive_nonpos (h b hb)) h1]

/-- **And where no guard has a common divisor**: the request stays as it is. -/
theorem primitive_kept (h : ∀ c ∈ gs, divides n c = false) : scaled n gs = gs :=
  (List.map_congr_left fun c hc => ite_eq_right (by rw [h c hc]; exact Bool.false_ne_true)).trans (List.map_id gs)

end Origin

end Cleap.Bridge.M118Lost
