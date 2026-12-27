import Cleap.Bridge.REP69Stop
import Cleap.Bridge.REP76Text

/-!
# Cleap.Bridge.REP104Upper: upper bounds for a source before its search has ended (step REP104, an experiment)

doc/TASK-LEAN-AFTER-1017.md, "REP104"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP104.md. A search that was cut has
counted some assignments with `true` and some with `false`. Both numbers are lower bounds for the source. The waiting paths don't
give an upper one, since a match that was cut for want of fuel waits nowhere. The size of the world does: an assignment that
gives `true` doesn't give `false`.

* `Accounts mass text lost`: the books of a source. Each assignment gives `true`, `false` or nothing. `accounts_term` has them for
  a term in a typed world, `accounts_text` for the text of a query (with `mass_text`, the size of its typed world).
* `Lower text low`: both numbers are lower bounds. This is the premise. `lower_run` gets it from a run of step REP69's client.
* **`upper`**: a source gives `v` for at most `mass - low (!v)` assignments.
* **`gap`**: what is too much is the number of assignments that give nothing, and what the other lower bound misses.
  `upper_meets`: so the bound is met exactly if both are 0.
* **`upper_best`**: nothing better follows from the same premises.
* `closed`: if the lower bounds make up the world, they are the counts.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP104

open KicsLean Cleap.REP24 Cleap.REP51 Cleap.REP59 Cleap.REP69
open Cleap.REP31 (nobody)
open Cleap.REP35 (Raw)
open Cleap.REP37 (val widen)

/-! ## The books of a source -/

/-- **Each assignment is counted once**: `text v` of them give `v`, and `lost` give nothing. -/
def Accounts (mass : Nat) (text : Bool → Nat) (lost : Nat) : Prop := text true + text false + lost = mass

/-- **The premise**: neither number is too much for the source. -/
def Lower (text low : Bool → Nat) : Prop := ∀ v, low v ≤ text v

instance (mass : Nat) (text : Bool → Nat) (lost : Nat) : Decidable (Accounts mass text lost) :=
  inferInstanceAs (Decidable (_ = _))
instance (text low : Bool → Nat) : Decidable (Lower text low) := inferInstanceAs (Decidable (∀ _, _))

/-- **The upper bound**: what the other value leaves of the world. -/
def top (mass : Nat) (low : Bool → Nat) (v : Bool) : Nat := mass - low (!v)

section Books

variable {mass lost : Nat} {text low : Bool → Nat} (hA : Accounts mass text lost)
include hA

theorem Accounts.at (v : Bool) : text v + text (!v) + lost = mass := by
  cases v
  · exact (congrArg (· + lost) (Nat.add_comm _ _)).trans hA
  · exact hA

/-- **What is too much**: the assignments that give nothing, and those of the other value that weren't counted. -/
theorem gap (h : Lower text low) (v : Bool) : top mass low v = text v + (lost + (text (!v) - low (!v))) := by
  have := hA.at v
  have := h (!v)
  unfold top; omega

/-- **The upper bound of a source**, whatever was cut. It needs the other lower bound only. -/
theorem upper {v : Bool} (h : low (!v) ≤ text (!v)) : text v ≤ top mass low v := by
  have := hA.at v
  unfold top; omega

/-- **It is met exactly if no assignment gives nothing and the other value is counted to the end.** -/
theorem upper_meets (h : Lower text low) (v : Bool) : top mass low v = text v ↔ lost = 0 ∧ low (!v) = text (!v) := by
  have := gap hA h v
  have := h (!v)
  constructor
  · intro e; constructor <;> omega
  · rintro ⟨e, e'⟩; omega

/-- Lower bounds that make up the world are the counts, and nothing is lost. -/
theorem closed (h : Lower text low) (hf : low true + low false = mass) : lost = 0 ∧ ∀ v, low v = text v := by
  have h₀ : text true + text false + lost = mass := hA
  have h₁ := h true
  have h₂ := h false
  refine ⟨by omega, fun v => ?_⟩
  cases v <;> omega

/-- Without assignments there is nothing to count. -/
theorem empty (h : mass = 0) (v : Bool) : text v = 0 := by
  have := hA.at v
  omega

omit hA in
/-- Better lower bounds give better upper ones. -/
theorem top_mono {low' : Bool → Nat} (h : ∀ v, low v ≤ low' v) (v : Bool) : top mass low' v ≤ top mass low v :=
  Nat.sub_le_sub_left (h (!v)) mass

end Books

/-- **Nothing better follows from the premises**: for any two numbers that fit into the world there is a source with these lower
bounds that meets the upper bound of `v`. -/
theorem upper_best {mass : Nat} {low : Bool → Nat} (h : low true + low false ≤ mass) (v : Bool) :
    ∃ text, Accounts mass text 0 ∧ Lower text low ∧ text v = top mass low v := by
  refine ⟨fun w => if w = v then top mass low v else low w, ?_, fun w => ?_, ite_eq_left rfl⟩
  · unfold Accounts top; cases v <;> simp <;> omega
  · unfold top; cases v <;> cases w <;> simp <;> omega

/-! ## A list of results -/

/-- Each result is `true`, `false` or nothing. -/
theorem accounts_list {δ : Type} (f : δ → Option Bool) (xs : List δ) :
    Accounts xs.length (fun v => xs.countP fun x => decide (f x = some v)) (xs.countP fun x => decide (f x = none)) := by
  unfold Accounts
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only at ih
    simp only [List.countP_cons, List.length_cons]
    cases f x with
    | none => simp; omega
    | some b => cases b <;> simp <;> omega

/-! ## A term in a typed world -/

/-- **The size of a world**: the weight of the empty path. -/
theorem size_world (W : REP51.World) : REP51.size W [] = (REP41.all (record W)).length := by
  rw [REP41.all_length]
  have one : ∀ (t : REP41.Ty .type) (i : ID), leavesAt [] t i = [(i, t)] := fun t i => by cases t; rfl
  induction W with
  | nil => rfl
  | cons e W ih =>
    show sizes (types (leavesAt [] e.2 (.prog e.1) ++ leaves [] W)) = _
    rw [one]
    exact congrArg (e.2.size * ·) ih

/-- What a term means under an assignment, as a result. -/
def result : Sem Bool → Option Bool
  | .value b => some b
  | _ => none

/-- The assignments under which a term has no value. It fails there, or it was cut. -/
def nothing (W : REP51.World) (t : KicsLean.Bool.L) : Nat :=
  (REP41.all (record W)).countP fun x => decide (result (Semantics.sem (val (assign x)) t) = none)

theorem accounts_term (W : REP51.World) (t : KicsLean.Bool.L) : Accounts (REP51.size W []) (REP51.valued W t) (nothing W t) := by
  rw [size_world]
  refine Eq.trans ?_ (accounts_list (fun x => result (Semantics.sem (val (assign x)) t)) (REP41.all (record W)))
  have e : ∀ v, REP51.valued W t v = (REP41.all (record W)).countP fun x =>
      decide (result (Semantics.sem (val (assign x)) t) = some v) := fun v => by
    unfold REP51.valued
    refine List.countP_congr fun x _ => ?_
    simp only [decide_eq_true_eq]
    cases Semantics.sem (val (assign x)) t <;> simp [result]
  rw [e, e]; rfl

/-! ## The text of a query -/

/-- The draws of a text as unknowns with types: each has as many values as alternatives. -/
def draws (r : Raw 0) : List (Supply × Nat) := r.label.draws.map fun d => ([d.1], d.2)

/-- **The typed world of a query's text.** Every draw is in it, also one that nothing reads. -/
def worldOf (o : Option (Raw 0)) : REP51.World := o.elim [] fun r => nest (widen (draws r))

/-- The ways of a text that give nothing. -/
def lost (o : Option (Raw 0)) : Nat := o.elim 1 fun r => (r.outcomes nobody).countP fun x => decide (x = none)

theorem mass_text (r : Raw 0) : REP51.size (worldOf (some r)) [] = (r.outcomes nobody).length := by
  rw [size_world, REP41.all_length, r.outcomes_length, ← r.draws_alloc 0]
  show (record (nest (widen ((r.alloc 0).1.draws.map fun d => ([d.1], d.2))))).size = _
  induction (r.alloc 0).1.draws with
  | nil => rfl
  | cons d l ih =>
    show (choiceTy (List.replicate d.2 0)).size * _ = d.2 * _
    rw [size_choiceTy, REP37.size_flat]
    exact congrArg (d.2 * ·) ih

/-- **The books of the text of a query**, in its typed world. A query without a text has no assignment that gives a value. -/
theorem accounts_text (o : Option (Raw 0)) : Accounts (REP51.size (worldOf o) []) (REP76.ways o) (lost o) := by
  cases o with
  | none => rfl
  | some r => rw [mass_text]; exact accounts_list id (r.outcomes nobody)

/-! ## The premise from a run -/

/-- **What a run counted is never too much** for a source that gives at least the values of the searched term. The third premise
says that no value is lost with more fuel. It isn't about waiting paths. -/
theorem lower_run {W : REP51.World} {g : Answer KicsLean.Bool.L → Bool} {P : Program KicsLean.Bool.L} {n budget : Nat}
    {text : Bool → Nat} (hT : Typed W (P n Supply.root)) (hg : ∀ b, Reads g (round (P n Supply.root) b).1.answers)
    (h : ∀ v, REP51.valued W (P n Supply.root) v ≤ text v) : Lower text (count W g P n budget).low := fun v => by
  have := (valued_between hT (count W g P n budget).reply.nodes (hg _) v).1
  rw [count_between] at this
  exact Nat.le_trans this (h v)

/-- **The bounds of a source after a run**, for any fuel and budget: what was counted, and what the other value leaves. The
waiting assignments aren't in them. -/
def bounds (W : REP51.World) (c : Count) (v : Bool) : REP50.Between := ⟨c.low v, top (REP51.size W []) c.low v⟩

theorem bounds_text {o : Option (Raw 0)} {c : Count} (h : Lower (REP76.ways o) c.low) (v : Bool) :
    (bounds (worldOf o) c v).low ≤ REP76.ways o v ∧ REP76.ways o v ≤ (bounds (worldOf o) c v).high :=
  ⟨h v, upper (accounts_text o) (h (!v))⟩

end Cleap.REP104
