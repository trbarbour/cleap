import Cleap.Bridge.M189Retry

/-!
# Cleap.Bridge.M199Tighten: guards divided before the first search for a change of an input (steps M199 and M199A)

doc/TASK-LEAN-AFTER-1508.md M199; doc/reports/REPORT-M199.md. `#logic_neg_find (changing := x)` searches the guards as written, with `x` as one more unknown. Here each guard is first divided by the common divisor of its coefficients (`M174Divide.tight`), as
for the plain reply. `x` has a coefficient too, so the divisor may be another one once a number is put in for `x`.

* `fixed`: the row with a number for the open input. `fixed_holds`: it is the same row there. `fixed_tight`: **dividing before or after the number is put in, the same whole numbers satisfy it.**
* `tight_fixed`: **and if it is divided after, it doesn't matter whether it was divided before**, whatever the new divisor is. This needs an unknown that is left. Without one the two constants differ (`M199Tests.zero_differs`), and only their sign is the same.
* `asked_sol`: a question about a range has the same solutions, with its bounds. `whole_plain`, `one_plain`: **where no guard has a common divisor, the search for a change is the same one, question by question.**
* `fits`: two checked answers never contradict each other, whichever search proposed them. Each is checked on the written query, so the term, the number and its minimality don't depend on the division.

`M189Retry.whole` is the search with the division, and the command's since step M199A (`M189Retry.one_whole`). `M189Retry.retry` is the one before. The command doesn't read this module.
-/

namespace Cleap.Bridge.M199Tighten

open Cleap.Source (Ctx Ty Tm Env)
open Cleap.Bridge.LeastPoint (Con Sol dot)
open Cleap.Bridge.M20Linear (gcds)
open Cleap.Bridge.M23Round (ceil)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M148Short (Bound)
open Cleap.Bridge.AbsCases (unit)
open Cleap.Bridge.M167Repair (Answer Far Withheld answer? answer_ok exactly_unique reach)
open Cleap.Bridge.M167Seek (Question)
open Cleap.Bridge.M174Divide (tight tight_eq sol_tight holds_tight gcds_each gcds_scale)
open Cleap.Bridge.M189Retry (Finder askBy narrow one retry whole)

/-! ## A number for the open input -/

/-- The row with the number `m` for the unknown at position `p`, the last one. -/
def fixed (p m : Nat) (c : Con) : Con := { c with cs := c.cs.take p, k := c.k + c.cs.getD p 0 * m }

theorem dot_last (cs : List Int) (p m : Nat) : dot (cs.drop p) [m] = cs.getD p 0 * m := by
  have e : cs.getD p 0 = (cs.drop p).getD 0 0 := by simp [List.getD_eq_getElem?_getD]
  rw [e]
  cases cs.drop p with
  | nil => exact (Int.zero_mul _).symm
  | cons d ds =>
    show d * (m : Int) + dot ds [] = d * m
    rw [show dot ds [] = 0 by cases ds <;> rfl, Int.add_zero]

/-- **It is the row at that number.** -/
theorem fixed_holds {p : Nat} {x : List Nat} (hx : x.length = p) (m : Nat) (c : Con) : (fixed p m c).holds x = c.holds (x ++ [m]) := by
  unfold LeastPoint.Con.holds
  rw [M148Short.dot_append, hx, dot_last, decide_eq_decide]
  show dot (c.cs.take p) x + (c.k + c.cs.getD p 0 * m) ≤ 0 ↔ _
  constructor <;> intro _ <;> omega

theorem fixed_sol {p : Nat} {x : List Nat} (hx : x.length = p) (m : Nat) {gs : List Con} : Sol (gs.map (fixed p m)) x ↔ Sol gs (x ++ [m]) := by
  simp only [Sol, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, fixed_holds hx]

/-- **Before or after.** The rows may differ, and the same whole numbers satisfy them. -/
theorem fixed_tight {p : Nat} {x : List Nat} (hx : x.length = p) (m : Nat) (c : Con) :
    (fixed p m (tight c)).holds x = c.holds (x ++ [m]) ∧ (tight (fixed p m c)).holds x = c.holds (x ++ [m]) :=
  ⟨(fixed_holds hx m _).trans (holds_tight c _), (holds_tight _ x).trans (fixed_holds hx m c)⟩

/-- All guards at once: divided first, and with the number put in then. -/
theorem fixed_tight_sol {p : Nat} {x : List Nat} (hx : x.length = p) (m : Nat) {gs : List Con} : Sol ((gs.map tight).map (fixed p m)) x ↔ Sol (gs.map (fixed p m)) x := by
  rw [fixed_sol hx, sol_tight, fixed_sol hx]

/-! ## The new common divisor -/

theorem gcds_map {g : Nat} {cs : List Int} (h : ∀ c ∈ cs, (g : Int) ∣ c) : gcds cs = g * gcds (cs.map (· / (g : Int))) := by
  rw [← gcds_scale, List.map_map]
  exact congrArg gcds ((List.map_id' cs).symm.trans (List.map_congr_left fun c hc => (Int.mul_ediv_cancel' (h c hc)).symm))

/-- Lean's own `Int.ediv_ediv_of_nonneg` uses the axiom of choice. -/
theorem div_div {g h : Nat} (hg : g ≠ 0) (hh : h ≠ 0) (x : Int) : x / (g : Int) / (h : Int) = x / ((g * h : Nat) : Int) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.div_div_eq_div_mul ..)
  | negSucc n => exact congrArg Int.negSucc (Nat.div_div_eq_div_mul ..)

/-- Rounding up twice is rounding up once. The open input's part `a * m` may come in between, since `g` divides `a`. -/
theorem ceil_twice {g h : Nat} (hg : g ≠ 0) (hh : h ≠ 0) (k a m : Int) : ceil (ceil k g + a * m) h = ceil (k + g * a * m) (g * h : Nat) := by
  show -(-(-(-k / (g : Int)) + a * m) / (h : Int)) = -(-(k + g * a * m) / ((g * h : Nat) : Int))
  have e : -(k + g * a * m) = -k + (g : Int) * -(a * m) := by rw [Int.mul_neg, ← Int.mul_assoc]; omega
  have e' : -(-(-k / (g : Int)) + a * m) = -k / (g : Int) + -(a * m) := by omega
  rw [e, ← div_div hg hh, Int.add_mul_ediv_left _ _ (by omega : (g : Int) ≠ 0), e']

/-- **Dividing first changes nothing, if the row is divided again** after the number is put in, and an unknown is left. The divisor may have grown. -/
theorem tight_fixed {p m : Nat} {c : Con} (h : gcds (c.cs.take p) ≠ 0) : tight (fixed p m (tight c)) = tight (fixed p m c) := by
  have each : ∀ d ∈ c.cs.take p, (gcds c.cs : Int) ∣ d := fun d hd => gcds_each d (List.mem_of_mem_take hd)
  have hg : gcds c.cs ≠ 0 := fun h0 => h (by
    rw [h0] at each
    clear h
    generalize c.cs.take p = cs at each
    induction cs with
    | nil => rfl
    | cons d ds ih =>
      show Nat.gcd d.natAbs (gcds ds) = 0
      rw [ih fun x hx => each x (List.mem_cons_of_mem _ hx), Int.zero_dvd.mp (each d (List.mem_cons_self ..))]
      rfl)
  have e := gcds_map each
  have hh : gcds ((c.cs.take p).map (· / (gcds c.cs : Int))) ≠ 0 := fun h0 => h (by rw [e, h0, Nat.mul_zero])
  have at_ : (c.cs.map (· / (gcds c.cs : Int))).getD p 0 = c.cs.getD p 0 / (gcds c.cs : Int) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases c.cs[p]? <;> simp
  have last : (gcds c.cs : Int) * (c.cs.getD p 0 / (gcds c.cs : Int)) = c.cs.getD p 0 := Int.mul_ediv_cancel' (by
    rw [List.getD_eq_getElem?_getD]
    cases hc : c.cs[p]? with
    | none => exact Int.dvd_zero _
    | some d => exact gcds_each d (List.mem_of_getElem? hc))
  rw [tight_eq (c := fixed p m c) h, tight_eq hg]
  have left : fixed p m { c with cs := c.cs.map (· / (gcds c.cs : Int)), k := ceil c.k (gcds c.cs) } =
      { c with cs := (c.cs.take p).map (· / (gcds c.cs : Int)), k := ceil c.k (gcds c.cs) + c.cs.getD p 0 / (gcds c.cs : Int) * m } := by
    simp only [fixed, List.map_take, at_]
  rw [left, tight_eq hh]
  simp only [fixed, Con.mk.injEq, true_and]
  constructor
  · rw [List.map_map]
    refine List.map_congr_left fun d _ => ?_
    show d / (gcds c.cs : Int) / _ = d / _
    rw [div_div hg hh, ← e]
  · rw [ceil_twice hg hh, last, ← e]

/-! ## The questions of the command -/

/-- The rows of one question: the guards, and the range of the open input. -/
def asked (q : Question) (range : Option Nat) : List Con := q.rows ++ (reach q.side q.today :: (range.map q.within).toList).map (Bound.row q.n (q.n - 1))

/-- **A question has the same solutions with its guards divided.** So a plan of one is a plan of the other, and one excludes a range exactly where the other does. -/
theorem asked_sol {q : Question} {range : Option Nat} {y : List Nat} : Sol ((asked q range).map tight) y ↔ Sol (asked q range) y := sol_tight

theorem gcds_unit : ∀ (n j : Nat) {l : Int}, l.natAbs = 1 → gcds (unit n j l) ≤ 1
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, 0, l, h => by
    show Nat.gcd l.natAbs _ ≤ 1
    rw [h, Nat.gcd_one_left]
    exact Nat.le_refl _
  | n + 1, j + 1, l, h => by
    show Nat.gcd 0 (gcds (unit n j l)) ≤ 1
    rw [Nat.gcd_zero_left]
    exact gcds_unit n j h

/-- A bound of an input has no common divisor. -/
theorem gcds_bound (n p : Nat) (b : Bound) : gcds (b.row n p).cs ≤ 1 := by
  unfold Bound.row
  split
  · exact gcds_unit _ _ rfl
  · exact gcds_unit _ _ rfl

/-- **Where no row has a common divisor, both finders are the same**: neither the answer nor the evidence can change. -/
theorem whole_same {n : Nat} {gs : List Con} {lim : Limits} (h : ∀ c ∈ gs, gcds c.cs ≤ 1) : whole n gs lim = retry n gs lim := by
  show (M182Retry.look n gs lim ()).1 = M182Retry.find n gs lim
  unfold M182Retry.look M182Retry.find
  rw [M174Divide.look_plain h]
  generalize M144Stops.look n gs lim () = r
  obtain ⟨f, bs⟩ := r
  cases f with
  | stopped why =>
    dsimp only
    split
    · cases M182Retry.again n gs lim <;> rfl
    · rfl
  | _ => rfl

theorem whole_plain {q : Question} (h : ∀ c ∈ q.rows, gcds c.cs ≤ 1) (lim : Limits) (range : Option Nat) : askBy whole q lim range = askBy retry q lim range :=
  whole_same fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
      exact gcds_bound ..

theorem narrow_same {f g : Finder} {q : Question} {lim : Limits} (h : ∀ range, askBy f q lim range = askBy g q lim range) (first : NegFind.End) :
    ∀ (fuel lo : Nat) (hi : Option Nat) (width : Nat) (D : Option M23Round.Derivation) (plan : Option M167Seek.Plan) (n : Nat), narrow f q lim first fuel lo hi width D plan n = narrow g q lim first fuel lo hi width D plan n
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, lo, hi, width, D, plan, n => by
    unfold narrow
    simp only [h, narrow_same h first fuel]

/-- **So is the search in one direction of one alternative**, with all its questions: step M199A changed nothing there. -/
theorem one_plain {q : Question} (h : ∀ c ∈ q.rows, gcds c.cs ≤ 1) (lim : Limits) (hi : Option Nat) : one whole q lim hi = one retry q lim hi := by
  unfold one
  simp only [whole_plain h, narrow_same (whole_plain h lim)]

/-! ## The answers -/

/-- What two answers about the same input and direction have in common. -/
def Fits (side : Side) : Answer → Answer → Prop
  | .exactly n, .exactly m => n = m
  | .exactly n, .atLeast m | .atLeast m, .exactly n => Far side m n
  | .exactly _, .never | .never, .exactly _ => False
  | _, _ => True

/-- **Two checked answers never contradict each other**, whichever searches proposed them. `answer?` checks the evidence on the written guards, and an exact number on the query itself. -/
theorem fits {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {i : Nat} {side : Side} {f g : M167Repair.Found} {a b : Answer} (hf : answer? ρ e i side f = .ok a) (hg : answer? ρ e i side g = .ok b) :
    Fits side a b := by
  have ha := answer_ok hf
  have hb := answer_ok hg
  cases a with
  | exactly n => cases b with
    | exactly m => exact exactly_unique ha hb
    | atLeast m => exact hb.2.2 n ha.2.1
    | never => exact hb n ha.2.1
  | atLeast n => cases b with
    | exactly m => exact ha.2.2 m hb.2.1
    | _ => exact trivial
  | never => cases b with
    | exactly m => exact ha m hb.2.1
    | _ => exact trivial

end Cleap.Bridge.M199Tighten
