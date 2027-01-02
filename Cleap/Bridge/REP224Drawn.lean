import Cleap.Bridge.REP201Paths
import Cleap.Bridge.REP211Read

/-!
# Cleap.Bridge.REP224Drawn: counting paths over a pair that is drawn whole (step REP224)

doc/TASK-LEAN-AFTER-1702.md, "REP224"; doc/DESIGN.md D3, D12, D23, D24, Q22; doc/reports/REPORT-REP224.md. Step REP211 has the text of a
recursive definition that draws a pair and gives it to other definitions. Steps REP201 and REP210 count paths, but only for draws of one bit. An
unknown pair is opened by one decision, and its components are unknowns of their own, at `arg 0` and `arg 1` of it.

* **The path rules**: `draw_rule`: a draw of a pair decides nothing. **`split_first`**, **`split_again`**: the first match on the pair asks for
  it, and each later one finds the decision there and goes on with the same components.
* **`Frame`**: what the counts need to know of a program, and no more: the decisions that all assignments share, the unknowns that are bits, and
  what the program means for each choice of these bits. **`Reads w t`** says that the term `t` is such a program.
  **`answers_between`**, **`failed_between`**, **`answers_exact`**: the counts.
* `leaves a i`: the bits in an unknown `i` of the type `a`, and `nodes a i` the pairs in it, which every assignment opens.
* `places`: the draws of a text, each with its type. **`open_along`**: what the recursion asks for, with any fuels.
* **`Ask`**: a call with an unknown number. `Ask.frame d` is its frame for the number `d`, and **`reads`** and `cut_none` are the theorems on it.

**No command, rule or table reads this module, and the generator is unchanged.** A match on a pair in the recursive definition itself has no text.
-/

namespace Cleap.REP224

open KicsLean Cleap.REP76 Cleap.REP211
open Cleap.REP157 (Bit Says)
open Cleap.REP178 (Shape Var Env onBit onPair after)
open Cleap.REP190 (Along Stands along_probe path_asks on_one part number number_decode countP_swap sum_le countP_sum sum_add)
open Cleap.REP201 (says fails cuts opens kinds mem_says mem_fails mem_opens kept_along)
open Cleap.REP24 (round everywhere round_nodes round_honest)
open Cleap.REP31 (Settled)
open Cleap.REP37 (val val_coherent)

/-! ## The path rules -/

section Rules

variable {rec : Bool} {m : Nat} {Γ : List Shape}

/-- **Drawing decides nothing**: the body goes on with the unknown itself, and only the label is used. -/
theorem draw_rule (self : Calls m Own) (a : Shape) (b : REP211.Text rec m (a :: Γ)) (n o : Nat) (s : Supply) (env : Env Γ) (k : Nat) :
    (REP211.Text.draw a b).run self n o s env k = b.run self n o s (.cons (a.hole (Supply.idAt k s)) env) (k + 1) := rfl

variable {A B : Type} {q : A → B → Own} {h : ID → Own} {i : ID} {D : DecisionMap}

/-- **The first match on an unknown pair asks for it.** -/
theorem split_first (hA : D.hasAlias = false) (hl : D.lookup i = none) :
    KicsLean.Bool.L.probe D (onPair q h (.hole i)).toRef = .need i [2] := by
  show KicsLean.Bool.L.probe D (.choice i [2] _) = _
  have hc : D.canon i = i := by unfold DecisionMap.canon; rw [hA]; rfl
  simp only [KicsLean.Bool.L.probe, hc, hl]

/-- **A later match asks for nothing** and goes on with the components `arg 0 i` and `arg 1 i`, as the first one did. So the pair is shared. -/
theorem split_again (hA : D.hasAlias = false) (hl : D.lookup i = some (.ctor 0 2)) :
    KicsLean.Bool.L.probe D (onPair q h (.hole i)).toRef = KicsLean.Bool.L.probe D (h i).toRef := by
  show KicsLean.Bool.L.probe D (.choice i [2] _) = _
  have hc : D.canon i = i := by unfold DecisionMap.canon; rw [hA]; rfl
  simp only [KicsLean.Bool.L.probe, hc, hl]; rfl

end Rules

/-! ## All choices of some bits -/

def put (i : ID) (b : Bool) (g : ID → Bool) : ID → Bool := fun j => if j = i then b else g j

/-- **Each choice of a bit for the unknowns of a list**, once. Other unknowns have `false`. -/
def choices : List ID → List (ID → Bool)
  | [] => [fun _ => false]
  | i :: l => (choices l).map (put i false) ++ (choices l).map (put i true)

/-- The choice has the bits that `f` shows. -/
def agrees (f : ID → Option Bool) (l : List ID) (g : ID → Bool) : Bool := l.all fun i => match f i with
  | some b => g i == b
  | none => true

/-- **As many choices have the shown bits as there are ways to fill the others.** -/
theorem agrees_count (f : ID → Option Bool) : ∀ {l : List ID}, l.Nodup →
    (choices l).countP (agrees f l) = 2 ^ l.countP fun i => (f i).isNone
  | [], _ => rfl
  | i :: l, hn => by
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    have ih := agrees_count f hn
    have half : ∀ b : Bool, ((choices l).map (put i b)).countP (agrees f (i :: l)) =
        if (match f i with | some c => b == c | none => true) = true then 2 ^ l.countP (fun i => (f i).isNone) else 0 := fun b => by
      rw [List.countP_map]
      refine (congrArg (List.countP · _) (funext fun g => ?_)).trans ((REP190.countP_and _ (agrees f l) _).trans (by rw [ih]))
      show agrees f (i :: l) (put i b g) = _
      unfold agrees
      rw [List.all_cons, show put i b g i = b from ite_eq_left rfl]
      refine congrArg (_ && ·) ?_
      refine Bool.eq_iff_iff.mpr ?_
      rw [List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      have e : put i b g j = g j := ite_eq_right fun (e : j = i) => hi (e ▸ hj)
      rw [e]
    show ((choices l).map _ ++ (choices l).map _).countP _ = _
    rw [List.countP_append, half, half, List.countP_cons]
    cases f i with
    | none => show _ + _ = 2 ^ (_ + 1); rw [Nat.pow_succ, Nat.mul_two]; rfl
    | some b => cases b with
      | false => exact Nat.add_zero _
      | true => exact Nat.zero_add _

/-! ## A frame for the counts -/

/-- **What the counts need to know.** `fixed` has the decisions that every assignment makes, such as those of a known number or an opened pair, with
the number of the constructor and of its fields. `bits` has the unknowns that are bits. -/
structure Frame where
  fixed : List (ID × Nat × Nat)
  bits : List ID
  under : (ID → Bool) → Valuation
  mean : (ID → Bool) → Option Bool

namespace Frame

variable (w : Frame)

/-- All assignments. -/
def all : List (ID → Bool) := choices w.bits
def ways (v : Bool) : Nat := w.all.countP fun g => decide (w.mean g = some v)
def dead : Nat := w.all.countP fun g => decide (w.mean g = none)

/-- **The frame is right about its assignments.** -/
structure Fine : Prop where
  nodup : w.bits.Nodup
  fixed : ∀ g, ∀ e ∈ w.fixed, (w.under g e.1).ctorIs e.2.1 e.2.2 = true
  bits : ∀ g, ∀ i ∈ w.bits, w.under g i = .app (g i).toNat []

/-- What a path may decide. -/
def May (i : ID) : Prop := (∃ c, (i, c) ∈ w.fixed) ∨ i ∈ w.bits

/-- A decision that some assignments make: a fixed one, or a bit. -/
def fitsOne (e : ID × Decision) : Bool := match e.2 with
  | .ctor k a => w.fixed.contains (e.1, k, a) || (w.bits.contains e.1 && decide (a = 0) && decide (k < 2))
  | .alias _ => false
def fits (D : DecisionMap) : Bool := D.all w.fitsOne

/-- The bit that a path has for an unknown. -/
def bitOf (D : DecisionMap) (i : ID) : Option Bool := match D.lookup i with
  | some (.ctor k _) => some (k == 1)
  | _ => none

/-- **The tag of a path**: its bits. `none` is a bit that the path didn't use. -/
def seen (D : DecisionMap) : List (Option Bool) := w.bits.map (bitOf D)
/-- **How many assignments are on the path.** -/
def weight (D : DecisionMap) : Nat := if w.fits D then 2 ^ (w.seen D).countP (·.isNone) else 0
def mass (Ds : List DecisionMap) : Nat := (Ds.map w.weight).sum

/-- **All that the counts need of a term.** -/
structure Reads (t : Bit) : Prop where
  settled : Settled t
  along : ∀ g, Along (w.under g) w.May t
  says : ∀ g, KicsLean.Bool.L.sem (w.under g) t = .ofOption (w.mean g) ∨ KicsLean.Bool.L.sem (w.under g) t = .cut

variable {w} {t : Bit} {budget : Nat}

theorem ctor_holds {g : GTerm} {k a : Nat} : g.ctorIs k a = true ↔ ∃ as, g = .app k as ∧ as.length = a := by
  have := Decision.holds_ctor_iff (σ := fun _ => g) (i := .prog []) (k := k) (a := a)
  exact this

theorem ctor_inj {g : GTerm} {k a k' a' : Nat} (h : g.ctorIs k a = true) (h' : g.ctorIs k' a' = true) : k = k' ∧ a = a' := by
  obtain ⟨as, rfl, rfl⟩ := ctor_holds.mp h
  obtain ⟨_, e, rfl⟩ := ctor_holds.mp h'
  cases e; exact ⟨rfl, rfl⟩

/-- **An assignment is on a path exactly if the path fits and shows its bits.** -/
theorem sat_iff (h : w.Fine) (ht : w.Reads t) (g : ID → Bool) {l : Nat} {D : DecisionMap} (hD : D ∈ levels t l) :
    satB (w.under g) D = (w.fits D && agrees (bitOf D) w.bits g) := by
  have hn := levels_nodup _ _ D hD
  refine Bool.eq_iff_iff.mpr ((satB_iff _ _).trans (Iff.trans ?_ Bool.and_eq_true_iff.symm))
  constructor
  · intro hs
    have hA := path_asks (ht.along g) l D hD hs
    refine ⟨List.all_eq_true.mpr fun e he => ?_, List.all_eq_true.mpr fun i hi => ?_⟩
    · obtain ⟨hm, k, a, hk⟩ := hA.only e he
      have hh : (w.under g e.1).ctorIs k a = true := by have := hs e he; rw [hk] at this; exact this
      unfold fitsOne; rw [hk]
      rcases hm with ⟨⟨k', a'⟩, hm⟩ | hm
      · obtain ⟨rfl, rfl⟩ := ctor_inj hh (h.fixed g _ hm)
        exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hm))
      · rw [h.bits g _ hm] at hh
        have : k = (g e.1).toNat ∧ a = 0 := by
          obtain ⟨as, e', rfl⟩ := ctor_holds.mp hh
          cases e'; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := this
        refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr hm, rfl⟩, ?_⟩))
        cases g e.1 <;> rfl
    · unfold bitOf
      cases hl : D.lookup i with
      | none => rfl
      | some dec =>
        cases dec with
        | alias => rfl
        | ctor k b =>
          obtain ⟨as, e, _⟩ := Decision.holds_ctor_iff.mp (hs _ (DecisionMap.lookup_mem hl))
          rw [h.bits g i hi] at e
          show (g i == (k == 1)) = true
          cases hb : g i <;> rw [hb] at e <;> cases e <;> rfl
  · intro ⟨hf, hb⟩ e he
    obtain ⟨i, dec⟩ := e
    have h' := List.all_eq_true.mp hf _ he
    unfold fitsOne at h'
    cases dec with
    | alias => cases h'
    | ctor k a =>
      rcases Bool.or_eq_true_iff.mp h' with h' | h'
      · exact h.fixed g _ (List.contains_iff_mem.mp h')
      · obtain ⟨h', hk⟩ := Bool.and_eq_true_iff.mp h'
        obtain ⟨hi, ha⟩ := Bool.and_eq_true_iff.mp h'
        have hm : i ∈ w.bits := List.contains_iff_mem.mp hi
        obtain rfl : a = 0 := of_decide_eq_true ha
        have hk : k < 2 := of_decide_eq_true hk
        have hb := List.all_eq_true.mp hb i hm
        unfold bitOf at hb
        rw [DecisionMap.lookup_of_mem hn he] at hb
        refine Decision.holds_ctor_iff.mpr ⟨[], ?_, rfl⟩
        rw [h.bits g i hm, show g i = (k == 1) from beq_iff_eq.mp hb]
        match k, hk with
        | 0, _ | 1, _ => rfl

/-- **`2 ^ k` assignments are on a path that fits and left `k` bits open**, and none on another. -/
theorem weight_count (h : w.Fine) (ht : w.Reads t) {l : Nat} {D : DecisionMap} (hD : D ∈ levels t l) :
    w.all.countP (fun g => satB (w.under g) D) = w.weight D := by
  refine (congrArg (List.countP · _) (funext fun g => sat_iff h ht g hD)).trans ((REP190.countP_and _ _ _).trans ?_)
  unfold weight seen all
  rw [agrees_count _ h.nodup, List.countP_map]; rfl

theorem mass_count (h : w.Fine) (ht : w.Reads t) {Ds : List DecisionMap} (hD : ∀ D ∈ Ds, D ∈ everywhere (round t budget)) :
    w.mass Ds = (w.all.map fun g => Ds.countP (satB (w.under g))).sum := by
  refine Eq.trans ?_ (countP_swap (fun g D => satB (w.under g) D) _ Ds)
  refine congrArg List.sum (List.map_congr_left fun D hm => ?_)
  obtain ⟨l, hl⟩ := round_nodes _ budget D (hD D hm)
  exact (weight_count h ht hl).symm

section One

variable (ht : w.Reads t) (g : ID → Bool)
include ht

theorem path_stands {D : DecisionMap} (hD : D ∈ everywhere (round t budget)) (hs : satB (w.under g) D = true) :
    Stands (w.under g) w.May t (KicsLean.Bool.L.probe D t) := by
  have hs := (satB_iff _ _).mp hs
  obtain ⟨l, hl⟩ := round_nodes _ budget D hD
  exact along_probe (path_asks (ht.along g) l D hl hs).ctor hs (ht.along g)

/-- **On the path of an answer the program means that answer.** -/
theorem says_right {v : Bool} (hp : 0 < (says t budget v).countP (satB (w.under g))) : w.mean g = some v := by
  obtain ⟨D, hD, hs⟩ := List.countP_pos_iff.mp hp
  have hst := path_stands ht g (mem_says D hD) hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hD
  obtain ⟨hb, hv⟩ := List.mem_filter.mp hb
  have hpr : KicsLean.Bool.L.probe b.map t = .value b.value := (round_honest _ budget).answers b hb
  rw [hpr] at hst
  cases hst with
  | value e =>
    have hw : KicsLean.Bool.L.sem (w.under g) b.value = .value v := by
      have hv := beq_iff_eq.mp hv
      unfold REP31.bit at hv
      rcases REP31.probe_settled ht.settled hpr with e | e <;> rw [e] at hv ⊢ <;> cases hv <;> rfl
    rcases ht.says g with e' | e'
    · have := e'.symm.trans (e.trans hw)
      cases hx : w.mean g with
      | none => rw [hx] at this; cases this
      | some _ => rw [hx] at this; cases this; rfl
    · exact nomatch e'.symm.trans (e.trans hw)

/-- **On a path that fails it means nothing.** A path that is cut is never one of these. -/
theorem fails_right (hp : 0 < (fails t budget).countP (satB (w.under g))) : w.mean g = none := by
  obtain ⟨D, hD, hs⟩ := List.countP_pos_iff.mp hp
  have hst := path_stands ht g (mem_fails D hD) hs
  have hpr : KicsLean.Bool.L.probe D t = .fail := (round_honest _ budget).failed D hD
  rw [hpr] at hst
  cases hst with
  | fail e =>
    rcases ht.says g with e' | e'
    · have := e'.symm.trans e
      cases hx : w.mean g with
      | none => rfl
      | some _ => rw [hx] at this; cases this
    · exact nomatch e'.symm.trans e

theorem one_bounds (v : Bool) :
    ((says t budget v).countP (satB (w.under g)) ≤ (decide (w.mean g = some v)).toNat ∧
      (decide (w.mean g = some v)).toNat ≤ (says t budget v).countP (satB (w.under g)) + (opens t budget).countP (satB (w.under g))) ∧
    (fails t budget).countP (satB (w.under g)) ≤ (decide (w.mean g = none)).toNat ∧
      (decide (w.mean g = none)).toNat ≤ (fails t budget).countP (satB (w.under g)) + (opens t budget).countP (satB (w.under g)) := by
  have h₁ := (kinds (satB (w.under g))).symm.trans (on_one (ht.along g) budget)
  have ht' := says_right ht g (budget := budget) (v := true)
  have hf := says_right ht g (budget := budget) (v := false)
  have hn := fails_right ht g (budget := budget)
  generalize w.mean g = u at *
  match u with
  | none =>
    have t0 := Nat.eq_zero_of_not_pos fun h => nomatch ht' h
    have f0 := Nat.eq_zero_of_not_pos fun h => nomatch hf h
    rw [t0, f0] at h₁
    cases v
    · rw [f0]; exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
    · rw [t0]; exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
  | some true =>
    have n0 := Nat.eq_zero_of_not_pos fun h => nomatch hn h
    have f0 := Nat.eq_zero_of_not_pos fun h => nomatch hf h
    rw [n0, f0] at h₁
    rw [n0]
    refine ⟨?_, Nat.zero_le _, Nat.zero_le _⟩
    cases v
    · rw [f0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
  | some false =>
    have n0 := Nat.eq_zero_of_not_pos fun h => nomatch hn h
    have t0 := Nat.eq_zero_of_not_pos fun h => nomatch ht' h
    rw [n0, t0] at h₁
    rw [n0]
    refine ⟨?_, Nat.zero_le _, Nat.zero_le _⟩
    cases v
    · exact ⟨by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
    · rw [t0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

end One

/-- **The answers of a round**, each with its weight, are never more than there are, and what is missing is on an open path. -/
theorem answers_between (h : w.Fine) (ht : w.Reads t) (v : Bool) :
    w.mass (says t budget v) ≤ w.ways v ∧ w.ways v ≤ w.mass (says t budget v) + w.mass (opens t budget) := by
  unfold ways
  rw [mass_count h ht mem_says, mass_count h ht mem_opens, countP_sum, ← sum_add]
  exact ⟨sum_le fun g _ => (one_bounds ht g v).1.1, sum_le fun g _ => (one_bounds ht g v).1.2⟩

/-- **The same for the failures.** So a cut is never counted as one. -/
theorem failed_between (h : w.Fine) (ht : w.Reads t) :
    w.mass (fails t budget) ≤ w.dead ∧ w.dead ≤ w.mass (fails t budget) + w.mass (opens t budget) := by
  unfold dead
  rw [mass_count h ht mem_fails, mass_count h ht mem_opens, countP_sum, ← sum_add]
  exact ⟨sum_le fun g _ => (one_bounds ht g true).2.1, sum_le fun g _ => (one_bounds ht g true).2.2⟩

/-- **The counts are exact as soon as no open path fits.** -/
theorem answers_exact (h : w.Fine) (ht : w.Reads t) (ho : w.mass (opens t budget) = 0) :
    (∀ v, w.mass (says t budget v) = w.ways v) ∧ w.mass (fails t budget) = w.dead := by
  refine ⟨fun v => ?_, ?_⟩
  · have := answers_between (budget := budget) h ht v; omega
  · have := failed_between (budget := budget) h ht; omega

/-- **If a term is never cut, no path that fits is.** -/
theorem uncut (h : w.Fine) (ht : w.Reads t) (hc : ∀ g, KicsLean.Bool.L.sem (w.under g) t ≠ .cut) : w.mass (cuts t budget) = 0 := by
  have hm : ∀ D ∈ cuts t budget, D ∈ everywhere (round t budget) := fun D hD => mem_opens D (List.mem_append_left _ hD)
  rw [mass_count h ht hm]
  suffices ∀ l : List (ID → Bool), (l.map fun g => (cuts t budget).countP (satB (w.under g))).sum = 0 from this _
  intro l
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.map_cons, List.sum_cons, ih, REP24.countP_zero fun D hD hs => ?_]
    have hst := path_stands ht g (hm D hD) hs
    have hpr : KicsLean.Bool.L.probe D t = .cut := (round_honest _ budget).cut D hD
    rw [hpr] at hst
    cases hst with
    | cut e => exact hc g e

end Frame

/-! ## An unknown of a type -/

section Shapes

/-- **The bits in the unknown `i`**, and the pairs in it. -/
def leaves : Shape → ID → List ID
  | .bit, i => [i]
  | .pair a b, i => leaves a (.arg 0 i) ++ leaves b (.arg 1 i)
def nodes : Shape → ID → List ID
  | .bit, _ => []
  | .pair a b, i => i :: (nodes a (.arg 0 i) ++ nodes b (.arg 1 i))

/-- What the unknown is for a choice of its bits. -/
def tree (g : ID → Bool) : Shape → ID → GTerm
  | .bit, i => .app (g i).toNat []
  | .pair a b, i => .app 0 [tree g a (.arg 0 i), tree g b (.arg 1 i)]

theorem tree_val {g : ID → Bool} {ρ : REP37.Assign} : ∀ (a : Shape) {i : ID}, val ρ i = tree g a i →
    (∀ j ∈ leaves a i, val ρ j = .app (g j).toNat []) ∧ ∀ j ∈ nodes a i, (val ρ j).ctorIs 0 2 = true
  | .bit, _, h => ⟨fun _ hj => List.mem_singleton.mp hj ▸ h, fun _ hj => nomatch hj⟩
  | .pair a b, i, h => by
    have h₀ := tree_val (ρ := ρ) a (i := .arg 0 i) (by show (nth (val ρ i).args 0).getD _ = _; rw [h]; rfl)
    have h₁ := tree_val (ρ := ρ) b (i := .arg 1 i) (by show (nth (val ρ i).args 1).getD _ = _; rw [h]; rfl)
    refine ⟨fun j hj => (List.mem_append.mp hj).elim (h₀.1 j) (h₁.1 j), fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [h]; rfl
    · exact (List.mem_append.mp hj).elim (h₀.2 j) (h₁.2 j)

/-! ### Each bit once -/

def root : ID → Supply
  | .prog p => p
  | .arg _ i => root i
def depth : ID → Nat
  | .prog _ => 0
  | .arg _ i => depth i + 1

/-- The unknown `j` is `i` or a part of it. -/
inductive Part (i : ID) : ID → Prop
  | self : Part i i
  | arg {t : Nat} {j : ID} : Part i j → Part i (.arg t j)

theorem Part.depth {i j : ID} (h : Part i j) : REP224.depth i ≤ REP224.depth j := by
  induction h with
  | self => exact Nat.le_refl _
  | arg _ ih => exact Nat.le_succ_of_le ih

theorem Part.root {i j : ID} (h : Part i j) : REP224.root j = REP224.root i := by
  induction h with
  | self => rfl
  | arg _ ih => exact ih

theorem Part.same {i i' j : ID} (h : Part i j) (h' : Part i' j) (e : REP224.depth i = REP224.depth i') : i = i' := by
  induction h with
  | self => cases h' with
    | self => rfl
    | arg h' => have := h'.depth; change REP224.depth _ + 1 = _ at e; omega
  | arg h ih => cases h' with
    | self => have := h.depth; change _ = REP224.depth _ + 1 at e; omega
    | arg h' => exact ih h'

theorem Part.field {i j : ID} {t : Nat} (h : Part (.arg t i) j) : Part i j := by
  induction h with
  | self => exact .arg .self
  | arg _ ih => exact .arg ih

theorem leaves_part : ∀ (a : Shape) (i : ID), ∀ j ∈ leaves a i, Part i j
  | .bit, _, _, h => List.mem_singleton.mp h ▸ .self
  | .pair a b, _, j, h => (List.mem_append.mp h).elim (fun h => (leaves_part a _ j h).field) fun h => (leaves_part b _ j h).field

theorem leaves_nodup : ∀ (a : Shape) (i : ID), (leaves a i).Nodup
  | .bit, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  | .pair a b, i => List.nodup_append.mpr ⟨leaves_nodup a _, leaves_nodup b _, fun p hp q hq e => by
      subst e
      have := (leaves_part a _ _ hp).same (leaves_part b _ _ hq) rfl
      cases this⟩

/-! ### What a program may ask of it -/

/-- **The unknown `i` may be asked for**, and so may all that is in it. Each pair in it has its constructor. -/
def Ok (σ : Valuation) (L : ID → Prop) : Shape → ID → Prop
  | .bit, i => L i ∧ ∃ k, choose σ i [0, 0] = some k
  | .pair a b, i => (L i ∧ choose σ i [2] = some 0) ∧ Ok σ L a (.arg 0 i) ∧ Ok σ L b (.arg 1 i)

theorem ok_tree {σ : Valuation} {L : ID → Prop} : ∀ (a : Shape) (i : ID), (∀ j ∈ leaves a i, L j ∧ ∃ b : Bool, σ j = .app b.toNat []) →
    (∀ j ∈ nodes a i, L j ∧ (σ j).ctorIs 0 2 = true) → Ok σ L a i
  | .bit, i, h, _ => by
    obtain ⟨h, b, e⟩ := h i List.mem_cons_self
    exact ⟨h, b.toNat, choose_eq_some_iff.mpr (by rw [e]; cases b <;> exact ⟨rfl, rfl⟩)⟩
  | .pair a b, i, h, h' => by
    obtain ⟨hi, e⟩ := h' i List.mem_cons_self
    obtain ⟨as, e, hl⟩ := Frame.ctor_holds.mp e
    refine ⟨⟨hi, choose_eq_some_iff.mpr (by rw [e]; exact ⟨rfl, congrArg some hl.symm⟩)⟩,
      ok_tree a _ (fun j hj => h j (List.mem_append_left _ hj)) fun j hj => h' j (List.mem_cons_of_mem _ (List.mem_append_left _ hj)),
      ok_tree b _ (fun j hj => h j (List.mem_append_right _ hj)) fun j hj => h' j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))⟩

end Shapes

/-! ## The draws of a text -/

section Places

variable {rec : Bool} {m : Nat}

/-- **The draws of a body**, each with its type, in the order of their labels. -/
def _root_.Cleap.REP211.Text.places (self : Supply → List (Supply × Shape)) : {Γ : List Shape} → REP211.Text rec m Γ → Supply → Nat →
    List (Supply × Shape)
  | _, .lit _, _, _ => []
  | _, .var _, _, _ => []
  | _, .free, s, k => [(Supply.site k s, .bit)]
  | _, .test e t f, s, k => e.places self s k ++ (f.places self s (e.next k) ++ t.places self s (f.next (e.next k)))
  | _, .split _ q, s, k => q.places self s k
  | _, .bind a b, s, k => a.places self s k ++ b.places self s (a.next k)
  | _, .draw a b, s, k => (Supply.site k s, a) :: b.places self s (k + 1)
  | _, .post a b, s, k => a.places self s k ++ b.places self s (a.next k)
  | _, .inside a, s, k => a.places self (Supply.site k s) 0
  | _, .self _ _, s, k => self (Supply.site k s)
  | _, .enter q, s, k => q.places self s k
  | _, .leave q, s, k => q.places self s k

/-- The draws of the recursion for the number `d`. -/
def _root_.Cleap.REP211.Rec.places (r : REP211.Rec m) : Nat → Supply → List (Supply × Shape)
  | 0, s => r.base.places (fun _ => []) s 0
  | d + 1, s => r.step.places (r.places d) s (r.base.next 0)

open REP168 (Below Among)

theorem next_le : ∀ {Γ : List Shape} (a : REP211.Text rec m Γ) (k : Nat), k ≤ a.next k
  | _, .lit _, _ | _, .var _, _ => Nat.le_refl _
  | _, .free, _ | _, .self _ _, _ => Nat.le_succ _
  | _, .inside _, _ => Nat.le_add_right _ _
  | _, .test e t f, k => Nat.le_trans (next_le e k) (Nat.le_trans (next_le f _) (next_le t _))
  | _, .bind a b, k | _, .post a b, k => Nat.le_trans (next_le a k) (next_le b _)
  | _, .draw _ b, k => Nat.le_trans (Nat.le_succ k) (next_le b _)
  | _, .split _ q, k | _, .enter q, k | _, .leave q, k => next_le q k

theorem places_among {self : Supply → List (Supply × Shape)} (hs : ∀ s, ∀ p ∈ self s, Below s p.1) : ∀ {Γ : List Shape}
    (a : REP211.Text rec m Γ) (s : Supply) (k : Nat), ∀ p ∈ a.places self s k, Among s k (a.next k) p.1
  | _, .lit _, _, _ | _, .var _, _, _ => fun _ h => (List.not_mem_nil h).elim
  | _, .free, s, k => fun p h => ⟨k, ⟨[], congrArg Prod.fst (List.mem_singleton.mp h)⟩, Nat.le_refl _, Nat.lt_succ_self _⟩
  | _, .self _ _, s, k => fun p h => ⟨k, hs _ p h, Nat.le_refl _, Nat.lt_succ_self _⟩
  | _, .inside a, s, k => fun p h => by
    obtain ⟨j, ⟨q, e⟩, _, hj⟩ := places_among hs a _ _ p h
    refine ⟨k, ⟨q ++ [j], e.trans (by rw [List.append_assoc]; rfl)⟩, Nat.le_refl _, ?_⟩
    show k < k + min 1 (a.next 0)
    omega
  | _, .draw _ b, s, k => fun p h => (List.mem_cons.mp h).elim
      (fun h => ⟨k, ⟨[], congrArg Prod.fst h⟩, Nat.le_refl _, next_le b (k + 1)⟩)
      fun h => (places_among hs b s _ p h).mono (Nat.le_succ k) (Nat.le_refl _)
  | _, .bind a b, s, k => fun p h => (List.mem_append.mp h).elim
      (fun h => (places_among hs a s k p h).mono (Nat.le_refl _) (next_le b _))
      fun h => (places_among hs b s _ p h).mono (next_le a k) (Nat.le_refl _)
  | _, .post a b, s, k => fun p h => (List.mem_append.mp h).elim
      (fun h => (places_among hs a s k p h).mono (Nat.le_refl _) (next_le b _))
      fun h => (places_among hs b s _ p h).mono (next_le a k) (Nat.le_refl _)
  | _, .test e t f, s, k => fun p h => (List.mem_append.mp h).elim
      (fun h => (places_among hs e s k p h).mono (Nat.le_refl _) (Nat.le_trans (next_le f _) (next_le t _)))
      fun h => (List.mem_append.mp h).elim
        (fun h => (places_among hs f s _ p h).mono (next_le e k) (next_le t _))
        fun h => (places_among hs t s _ p h).mono (Nat.le_trans (next_le e k) (next_le f _)) (Nat.le_refl _)
  | _, .split _ q, s, k | _, .enter q, s, k | _, .leave q, s, k => places_among hs q s k

/-- **No two draws have the same place.** -/
theorem places_nodup {self : Supply → List (Supply × Shape)} (hs : ∀ s, ∀ p ∈ self s, Below s p.1) (hn : ∀ s, ((self s).map Prod.fst).Nodup) :
    ∀ {Γ : List Shape} (a : REP211.Text rec m Γ) (s : Supply) (k : Nat), ((a.places self s k).map Prod.fst).Nodup := by
  have join : ∀ {s : Supply} {k k' k'' : Nat} {l l' : List (Supply × Shape)}, (l.map Prod.fst).Nodup → (l'.map Prod.fst).Nodup →
      (∀ p ∈ l, Among s k k' p.1) → (∀ p ∈ l', Among s k' k'' p.1) → ((l ++ l').map Prod.fst).Nodup := fun h h' ha hb => by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨h, h', fun p hp q hq e => ?_⟩
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact (ha p' hp').apart (e ▸ hb q' hq')
  intro Γ a
  induction a with
  | lit | var => exact fun _ _ => .nil
  | free => exact fun _ _ => List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  | self _ _ => exact fun _ _ => hn _
  | inside a ih => exact fun _ _ => ih _ _
  | split _ _ ih | enter _ ih | leave _ ih => exact ih
  | draw a b ih =>
    intro s k
    refine List.nodup_cons.mpr ⟨fun h => ?_, ih s _⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.mp h
    obtain ⟨j, ⟨q, e'⟩, hj, _⟩ := places_among hs b s _ p hp
    have := (List.cons.inj (List.append_inj_right' (s₁ := []) (e.symm.trans e') rfl)).1
    omega
  | bind a b iha ihb | post a b iha ihb =>
    exact fun s k => join (iha s k) (ihb s _) (places_among hs a s k) (places_among hs b s _)
  | test e t f ihe iht ihf =>
    intro s k
    refine join (ihe s k) (join (ihf s _) (iht s _) (places_among hs f s _) (places_among hs t s _)) (places_among hs e s k)
      (k'' := t.next (f.next (e.next k))) fun p h => (List.mem_append.mp h).elim ?_ ?_
    · exact fun h => (places_among hs f s _ p h).mono (Nat.le_refl _) (next_le t _)
    · exact fun h => (places_among hs t s _ p h).mono (next_le f _) (Nat.le_refl _)

theorem rec_below (r : REP211.Rec m) : ∀ (d : Nat) (s : Supply), ∀ p ∈ r.places d s, Below s p.1 := by
  have up : ∀ {s : Supply} {k k' : Nat} {p : Supply}, Among s k k' p → Below s p := fun ⟨j, ⟨q, e⟩, _⟩ =>
    ⟨q ++ [j], e.trans (by rw [List.append_assoc]; rfl)⟩
  intro d
  induction d with
  | zero => exact fun s p h => up (places_among (fun _ _ h => (List.not_mem_nil h).elim) _ s _ p h)
  | succ d ih => exact fun s p h => up (places_among ih _ s _ p h)

theorem rec_nodup (r : REP211.Rec m) : ∀ (d : Nat) (s : Supply), ((r.places d s).map Prod.fst).Nodup
  | 0, s => places_nodup (fun _ _ h => (List.not_mem_nil h).elim) (fun _ => .nil) _ s _
  | d + 1, s => places_nodup (rec_below r d) (rec_nodup r d) _ s _

end Places

/-! ## What a run asks for -/

section Asks

variable {σ : Valuation} {L : ID → Prop}

/-- A variable is a bit that asks for what it may, or an unknown pair that may be asked for. -/
def Clear (σ : Valuation) (L : ID → Prop) : (a : Shape) → a.Val → Prop
  | .bit, t => Along σ L (_root_.Bool.L.toRef t)
  | .pair a b, t => ∃ i, t = .hole i ∧ Ok σ L (.pair a b) i

theorem clear_hole : ∀ {a : Shape} {i : ID}, Ok σ L a i → Clear σ L a (a.hole i)
  | .bit, _, h => h.2.elim fun _ hk => .hole h.1 hk
  | .pair _ _, i, h => ⟨i, rfl, h⟩

def AllClear (σ : Valuation) (L : ID → Prop) {Γ : List Shape} (e : Env Γ) : Prop := ∀ a (x : Var Γ a), Clear σ L a (e.get x)

theorem AllClear.cons {Γ : List Shape} {a : Shape} {t : a.Val} {e : Env Γ} (h : Clear σ L a t) (h' : AllClear σ L e) :
    AllClear σ L (.cons t e)
  | _, .z => h
  | _, .s x => h' _ x

theorem clear_bits : ∀ {m : Nat} {e : Fin m → Own}, (∀ i, Along σ L (e i).toRef) → AllClear σ L (trees m e)
  | 0, _, _ => fun _ x => nomatch x
  | _ + 1, _, h => .cons (a := .bit) (h 0) (clear_bits fun i => h i.succ)

theorem after_along {f : Nat → Own} (h : ∀ n, Along σ L (f n).toRef) : ∀ n, Along σ L (after f n).toRef
  | 0 => .cut
  | n + 1 => h n

/-- **A body asks only for its draws**, with any fuels. -/
theorem text_along {rec : Bool} {m : Nat} {self : Calls m Own} {self' : Supply → List (Supply × Shape)}
    (hs : ∀ s e, (∀ p ∈ self' s, Ok σ L p.2 (.prog p.1)) → (∀ i, Along σ L (e i).toRef) → Along σ L (self s e).toRef) :
    ∀ {Γ : List Shape} (a : REP211.Text rec m Γ) (n o : Nat) (s : Supply) (env : Env Γ) (k : Nat),
      (∀ p ∈ a.places self' s k, Ok σ L p.2 (.prog p.1)) → AllClear σ L env → Along σ L (a.run self n o s env k).toRef
  | _, .lit b, _, _, _, _, _, _, _ => by cases b <;> constructor
  | _, .var x, _, _, _, _, _, _, he => he _ x
  | _, .free, _, _, _, _, _, hp, _ => clear_hole (hp _ List.mem_cons_self)
  | _, .test e t f, n, o, s, env, k, hp, he => by
    have ht := fun n => text_along hs t n o s env _ (fun p hm => hp p (List.mem_append_right _ (List.mem_append_right _ hm))) he
    have hf := fun n => text_along hs f n o s env _ (fun p hm => hp p (List.mem_append_right _ (List.mem_append_left _ hm))) he
    show Along σ L (onBit _ _ _ _ _).toRef
    rw [onBit_ref (k := fun b => match b with
      | .true => (after (t.run self · o s env (f.next (e.next k))) n).toRef
      | _ => (after (f.run self · o s env (e.next k)) n).toRef) rfl rfl]
    exact REP201.test_along (text_along hs e n o s env k (fun p hm => hp p (List.mem_append_left _ hm)) he) (ht n) (hf n)
      (after_along hf n) (after_along ht n)
  | _, .split x q, n, o, s, env, k, hp, he => by
    obtain ⟨i, e, ⟨hi, hc⟩, h₀, h₁⟩ := he _ x
    show Along σ L (onPair _ _ (env.get x)).toRef
    rw [e]
    exact .choice hi hc (after_along (fun n => text_along hs q n o s _ k hp (.cons (clear_hole h₀) (.cons (clear_hole h₁) he))) n)
  | _, .bind a b, n, o, s, env, k, hp, he =>
    text_along hs b n o s _ _ (fun p hm => hp p (List.mem_append_right _ hm))
      (.cons (a := .bit) (text_along hs a n o s env k (fun p hm => hp p (List.mem_append_left _ hm)) he) he)
  | _, .draw _ b, n, o, s, _, _, hp, he =>
    text_along hs b n o s _ _ (fun p hm => hp p (List.mem_cons_of_mem _ hm)) (.cons (clear_hole (hp _ List.mem_cons_self)) he)
  | _, .post a b, n, o, s, env, k, hp, he => by
    show Along σ L (_root_.Bool.L.toRef (KicsLean.ensure.L n _ _))
    rw [ensure_ref, REP31.ensure_eq]
    exact kept_along.one n (text_along hs a n o s env k (fun p hm => hp p (List.mem_append_left _ hm)) he)
      (text_along hs b n o s env _ (fun p hm => hp p (List.mem_append_right _ hm)) he) .fail
  | _, .inside a, n, _, _, env, _, hp, he => text_along hs a n n _ env 0 hp he
  | _, .self _ f, _, _, _, _, _, hp, he => hs _ _ hp fun i => he _ (f i)
  | _, .enter q, n, _, s, env, k, hp, he => text_along hs q n n s env k hp he
  | _, .leave q, _, o, s, env, k, hp, he => text_along hs q o o s env k hp he

variable {m : Nat} {r : REP211.Rec m} {F : Nat → Nat × Nat}

theorem open_zero (l : Nat) (s : Supply) (e : Fin m → Own) :
    r.open' F l .zero s e = r.base.run (fun _ _ => .fail) (F l).1 (F l).2 s (trees m e) 0 := by cases l <;> rfl
theorem open_succ (l : Nat) (x : Cleap.Std.N.L) (s : Supply) (e : Fin m → Own) :
    r.open' F l (.succ x) s e = r.step.run (r.open' F l x) (F l).1 (F l).2 s (trees m e) (r.base.next 0) := by cases l <;> rfl

/-- **The recursion asks for the number, down to `zero`, and for the draws**, with any fuels. -/
theorem open_along (hσ : Coherent σ) : ∀ (l d : Nat) (i : ID) (s : Supply) (e : Fin m → Own),
    KicsLean.N.L.decode (σ i) = some d → (∀ j, j ≤ d → L (part i j)) → (∀ p ∈ r.places d s, Ok σ L p.2 (.prog p.1)) →
    (∀ x, Along σ L (e x).toRef) → Along σ L (r.open' F l (.hole i) s e).toRef := by
  intro l
  induction l with
  | zero =>
    intro d i s e hd hL _ _
    obtain ⟨j, hj, h2⟩ := REP157.known_choice hd
    exact .choice (hL 0 (Nat.zero_le _)) hj (match j, h2 with | 0, _ => .cut | 1, _ => .cut)
  | succ l ih =>
    intro d i s e hd hL hp he
    cases d with
    | zero =>
      refine .choice (hL 0 (Nat.le_refl _)) (REP157.known_zero hd) ?_
      show Along σ L (r.open' F l .zero s e).toRef
      rw [open_zero]
      exact text_along (self' := fun _ => []) (fun _ _ _ _ => .fail) _ _ _ s _ _ hp (clear_bits he)
    | succ d =>
      obtain ⟨hc, ha⟩ := REP157.known_succ hσ hd
      refine .choice (hL 0 (Nat.zero_le _)) hc ?_
      show Along σ L (r.open' F l (.succ (.hole (.arg 0 i))) s e).toRef
      rw [open_succ]
      refine text_along (self' := r.places d) (fun s e hp he => ih d _ s e ha (fun j hj => ?_) hp he) _ _ _ s _ _ hp (clear_bits he)
      rw [REP190.part_arg]; exact hL _ (Nat.succ_le_succ hj)

end Asks

/-! ## The meaning reads only the draws -/

section Mean

variable {ρ ρ' : REP37.Assign}

theorem drawn_same : ∀ (a : Shape) {i : ID}, val ρ i = val ρ' i → drawnAs (val ρ) a i = drawnAs (val ρ') a i
  | .bit, i, h => by show REP157.drawn _ i = REP157.drawn _ i; unfold REP157.drawn; rw [h]
  | .pair a b, i, h => by
    have part : ∀ t, val ρ (.arg t i) = val ρ' (.arg t i) := fun t => by
      show (nth (val ρ i).args t).getD _ = (nth (val ρ' i).args t).getD _; rw [h]
    have hc : choose (val ρ) i [2] = choose (val ρ') i [2] := by unfold choose; rw [h]
    unfold drawnAs
    rw [hc, drawn_same a (part 0), drawn_same b (part 1)]

theorem text_mean {rec : Bool} {m : Nat} {self self' : Calls m (Option Bool)} {below : Supply → List (Supply × Shape)}
    (hs : ∀ s e, (∀ p ∈ below s, ρ p.1 = ρ' p.1) → self s e = self' s e) : ∀ {Γ : List Shape} (a : REP211.Text rec m Γ)
      (s : Supply) (v : Outs Γ) (k : Nat), (∀ p ∈ a.places below s k, ρ p.1 = ρ' p.1) →
      a.mean (val ρ) self s v k = a.mean (val ρ') self' s v k
  | _, .lit _, _, _, _, _ | _, .var _, _, _, _, _ => rfl
  | _, .free, _, _, _, h => drawn_same .bit (h _ List.mem_cons_self)
  | _, .test e t f, s, v, k, h => by
    show (e.mean (val ρ) self s v k).bind _ = (e.mean (val ρ') self' s v k).bind _
    rw [text_mean hs e s v k fun p hp => h p (List.mem_append_left _ hp)]
    refine congrArg _ (funext fun b => ?_)
    rw [text_mean hs f s v _ fun p hp => h p (List.mem_append_right _ (List.mem_append_left _ hp)),
      text_mean hs t s v _ fun p hp => h p (List.mem_append_right _ (List.mem_append_right _ hp))]
  | _, .split x q, s, v, k, h => congrArg (Option.bind (v _ x)) (funext fun p => text_mean hs q s _ k h)
  | _, .bind a b, s, v, k, h => by
    show b.mean (val ρ) self s (.cons (a := .bit) (a.mean (val ρ) self s v k) v) _ = _
    rw [text_mean hs a s v k fun p hp => h p (List.mem_append_left _ hp),
      text_mean hs b s _ _ fun p hp => h p (List.mem_append_right _ hp)]; rfl
  | _, .draw a b, s, v, k, h => by
    show b.mean (val ρ) self s (.cons (drawnAs (val ρ) a (Supply.idAt k s)) v) _ = _
    rw [drawn_same a (i := Supply.idAt k s) (h _ List.mem_cons_self), text_mean hs b s _ _ fun p hp => h p (List.mem_cons_of_mem _ hp)]; rfl
  | _, .post a b, s, v, k, h => by
    show (a.mean (val ρ) self s v k).bind _ = (a.mean (val ρ') self' s v k).bind _
    rw [text_mean hs a s v k fun p hp => h p (List.mem_append_left _ hp),
      text_mean hs b s v _ fun p hp => h p (List.mem_append_right _ hp)]
  | _, .inside a, _, v, _, h => text_mean hs a _ v 0 h
  | _, .self _ _, _, _, _, h => hs _ _ h
  | _, .enter q, s, v, k, h | _, .leave q, s, v, k, h => text_mean hs q s v k h

theorem rec_mean {m : Nat} (r : REP211.Rec m) : ∀ (d : Nat) (s : Supply) (e : Fin m → Option Bool),
    (∀ p ∈ r.places d s, ρ p.1 = ρ' p.1) → r.mean (val ρ) d s e = r.mean (val ρ') d s e
  | 0, s, _, h => text_mean (fun _ _ _ => rfl) r.base s _ 0 h
  | d + 1, s, _, h => text_mean (below := r.places d) (rec_mean r d) r.step s _ _ h

end Mean

/-! ## A call with an unknown number -/

/-- The unknown at a label of the caller. -/
abbrev at₀ (l : Nat) : Supply := Supply.site l Supply.root

/-- **A call of a recursive definition that draws pairs**: on the unknown number at the label `num`, at the label `label`. `bits` has the labels of
the caller's bits. -/
structure Ask (m : Nat) where
  text : REP211.Rec m
  num : Nat
  bits : List Nat
  label : Nat
  args : Fin m → Bool ⊕ Nat

namespace Ask

variable {m : Nat} (a : Ask m)

def arg (i : Fin m) : Own := match a.args i with
  | .inl b => bif b then .true else .false
  | .inr l => .hole (.prog (at₀ l))

/-- **The program**, with its fuels apart: `l` constructors of the number can be opened, `F` has the fuels of the matches, and `c` is for the match
on the answer. -/
def run (F : Nat → Nat × Nat) (l c : Nat) : Bit :=
  REP31.test .true .false c (a.text.open' F l (.hole (.prog (at₀ a.num))) (at₀ a.label) a.arg).toRef

/-- **All draws for the number `d`**, each with its type. -/
def draws (d : Nat) : List (Supply × Shape) := a.bits.map (at₀ ·, .bit) ++ a.text.places d (at₀ a.label)

/-- The type of the draw at a place. -/
def typeAt (p : Supply) : List (Supply × Shape) → Option Shape
  | [] => none
  | e :: ds => if p = e.1 then some e.2 else typeAt p ds

/-- The draws for a choice of their bits, and the number with them. -/
def given (d : Nat) (g : ID → Bool) : REP37.Assign := fun p => match typeAt p (a.draws d) with
  | some s => tree g s (.prog p)
  | none => .app 0 []
def whole (d : Nat) (g : ID → Bool) : REP37.Assign := fun p => if p = at₀ a.num then number d else a.given d g p

/-- The bits that the arguments have. -/
def argOf (σ : Valuation) (i : Fin m) : Option Bool := match a.args i with
  | .inl b => some b
  | .inr l => REP157.drawn σ (.prog (at₀ l))

/-- The decisions that find the number `d`. -/
def numberOf (d : Nat) : List (ID × Nat × Nat) :=
  (List.range (d + 1)).map fun j => (part (.prog (at₀ a.num)) j, if j = d then (0, 0) else (1, 1))

/-- **The frame for the number `d`**: its constructors and all pairs are fixed, and the bits are those of the caller and in the pairs. What the
call means is read without the number. -/
def frame (d : Nat) : Frame where
  fixed := a.numberOf d ++ (a.draws d).flatMap fun p => (nodes p.2 (.prog p.1)).map (·, 0, 2)
  bits := (a.draws d).flatMap fun p => leaves p.2 (.prog p.1)
  under g := val (a.whole d g)
  mean g := a.text.mean (val (a.given d g)) d (at₀ a.label) (a.argOf (val (a.given d g)))

/-- **The labels of the caller are apart**, and the call gets its bits. This is computed. -/
def apart : Bool := decide (a.num :: a.label :: a.bits).Nodup && (List.finRange m).all fun i => match a.args i with
  | .inl _ => true
  | .inr l => a.bits.contains l

structure Apart : Prop where
  nodup : (a.num :: a.label :: a.bits).Nodup
  given : ∀ i l, a.args i = .inr l → l ∈ a.bits

variable {a}

theorem apart_sound (h : a.apart = true) : Apart a := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true h₁, fun i l e => ?_⟩
  have := List.all_eq_true.mp h₂ i (List.mem_finRange i)
  rw [e] at this; exact List.contains_iff_mem.mp this

section Frame

variable (h : Apart a) {d : Nat}
include h

omit h in
theorem draws_below {p : Supply × Shape} (hp : p ∈ a.draws d) : ∃ l, (l = a.label ∨ l ∈ a.bits) ∧ REP168.Below (at₀ l) p.1 := by
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    exact ⟨l, .inr hl, [], rfl⟩
  · exact ⟨_, .inl rfl, rec_below _ _ _ p hp⟩

/-- **No number stands at the place of a draw.** -/
theorem free {p : Supply × Shape} (hp : p ∈ a.draws d) : p.1 ≠ at₀ a.num := fun e => by
  obtain ⟨l, hl, q, e'⟩ := draws_below hp
  have := (List.cons.inj (List.append_inj_right' (s₁ := []) (e.symm.trans e') rfl)).1
  obtain ⟨h₁, _⟩ := List.nodup_cons.mp h.nodup
  exact h₁ (this ▸ hl.elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _))

theorem draws_nodup : ((a.draws d).map Prod.fst).Nodup := by
  obtain ⟨_, h₂⟩ := List.nodup_cons.mp h.nodup
  obtain ⟨hl, hb⟩ := List.nodup_cons.mp h₂
  unfold draws
  rw [List.map_append, List.map_map]
  refine List.nodup_append.mpr ⟨List.pairwise_map.mpr (hb.imp fun h e => h (List.cons.inj e).1), rec_nodup _ _ _, fun p hp q hq e => ?_⟩
  obtain ⟨l, hm, rfl⟩ := List.mem_map.mp hp
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  obtain ⟨u, hu⟩ := rec_below _ _ _ q' hq'
  have : l = a.label := (List.cons.inj (List.append_inj_right' (s₁ := []) (e.trans hu) rfl)).1
  exact hl (this ▸ hm)

omit h in
theorem type_draw : ∀ {ds : List (Supply × Shape)}, (ds.map Prod.fst).Nodup → ∀ {e : Supply × Shape}, e ∈ ds → typeAt e.1 ds = some e.2
  | u :: ds, hn, e, hm => by
    obtain ⟨hu, hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ite_eq_left rfl
    · exact (ite_eq_right fun (h : e.1 = u.1) => hu (h ▸ List.mem_map_of_mem (f := Prod.fst) hm)).trans (type_draw hn hm)

theorem given_draw {p : Supply × Shape} (hp : p ∈ a.draws d) (g : ID → Bool) : a.given d g p.1 = tree g p.2 (.prog p.1) := by
  unfold given; rw [type_draw (draws_nodup h) hp]

theorem whole_draw {p : Supply × Shape} (hp : p ∈ a.draws d) (g : ID → Bool) : a.whole d g p.1 = a.given d g p.1 := ite_eq_right (free h hp)

omit h in
theorem number_part (g : ID → Bool) : ∀ {j : Nat}, j ≤ d → val (a.whole d g) (part (.prog (at₀ a.num)) j) = number (d - j)
  | 0, _ => ite_eq_left rfl
  | j + 1, hj => by
    show (nth (val (a.whole d g) (part (.prog (at₀ a.num)) j)).args 0).getD _ = _
    rw [number_part g (Nat.le_of_succ_le hj), show d - j = (d - (j + 1)) + 1 by omega]; rfl

/-- **The frame is right**, for every number. -/
theorem fine (d : Nat) : (a.frame d).Fine where
  nodup := by
    have hn := draws_nodup h (d := d)
    show ((a.draws d).flatMap _).Nodup
    generalize a.draws d = ds at hn
    induction ds with
    | nil => exact .nil
    | cons p ds ih =>
      obtain ⟨hp, hn⟩ := List.nodup_cons.mp hn
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨leaves_nodup _ _, ih hn, fun i hi j hj e => hp ?_⟩
      obtain ⟨q, hq, hj⟩ := List.mem_flatMap.mp hj
      have h₁ := (leaves_part _ _ _ hi).root
      have h₂ := (leaves_part _ _ _ hj).root
      exact List.mem_map.mpr ⟨q, hq, h₂.symm.trans (e ▸ h₁)⟩
  fixed g e he := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      have hj := Nat.le_of_lt_succ (List.mem_range.mp hj)
      show (val (a.whole d g) (part _ j)).ctorIs _ _ = true
      rw [number_part g hj]
      by_cases e : j = d
      · rw [ite_eq_left e, e, Nat.sub_self]; rfl
      · rw [ite_eq_right e, show d - j = (d - j - 1) + 1 by omega]; rfl
    · obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      exact (tree_val (ρ := a.whole d g) (i := .prog p.1) p.2 ((whole_draw h hp g).trans (given_draw h hp g))).2 i hi
  bits g i hi := by
    obtain ⟨p, hp, hi⟩ := List.mem_flatMap.mp hi
    exact (tree_val (ρ := a.whole d g) (i := .prog p.1) p.2 ((whole_draw h hp g).trans (given_draw h hp g))).1 i hi

theorem ok {p : Supply × Shape} (hp : p ∈ a.draws d) (g : ID → Bool) : Ok ((a.frame d).under g) (a.frame d).May p.2 (.prog p.1) := by
  refine ok_tree _ _ (fun j hj => ?_) fun j hj => ?_
  · have hj : j ∈ (a.frame d).bits := List.mem_flatMap.mpr ⟨p, hp, hj⟩
    exact ⟨.inr hj, g j, (fine h d).bits g j hj⟩
  · have hj : (j, 0, 2) ∈ (a.frame d).fixed :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_map_of_mem (f := (·, 0, 2)) hj⟩)
    exact ⟨.inl ⟨_, hj⟩, (fine h d).fixed g _ hj⟩

theorem bit_draw {i : Fin m} {l : Nat} (e : a.args i = .inr l) : (at₀ l, Shape.bit) ∈ a.draws d :=
  List.mem_append_left _ (List.mem_map_of_mem (f := fun l => (at₀ l, Shape.bit)) (h.given i l e))

/-- **The call means the same with the number there.** Here the premise on labels is used. -/
theorem mean_with (g : ID → Bool) : a.text.mean (val (a.whole d g)) d (at₀ a.label) (a.argOf (val (a.whole d g))) = (a.frame d).mean g := by
  have he : a.argOf (val (a.whole d g)) = a.argOf (val (a.given d g)) := funext fun i => by
    unfold argOf
    split
    · rfl
    · next l e =>
      unfold REP157.drawn
      rw [show val (a.whole d g) (.prog (at₀ l)) = val (a.given d g) (.prog (at₀ l)) from whole_draw h (bit_draw h e) g]
  rw [he]
  exact rec_mean _ _ _ _ fun p hp => whole_draw h (List.mem_append_right _ hp) g

theorem says_frame (F : Nat → Nat × Nat) (l c : Nat) (g : ID → Bool) :
    Says (Opens a.text F l d ∧ 0 < c) (KicsLean.Bool.L.sem ((a.frame d).under g) (a.run F l c)) ((a.frame d).mean g) := by
  have hd : KicsLean.N.L.decode (val (a.whole d g) (.prog (at₀ a.num))) = some d := by
    rw [show val (a.whole d g) (.prog (at₀ a.num)) = number d from ite_eq_left rfl]; exact number_decode d
  have h₁ := Rec.open_says (r := a.text) (F := F) (live := Opens a.text F l d ∧ 0 < c) (val_coherent (a.whole d g)) l
    (.hole (.prog (at₀ a.num))) d (by show KicsLean.N.L.sem _ (.hole _) = _; simp only [KicsLean.N.L.sem, hd]; rfl)
    (fun l => by simp only [Enough, hd]; exact l.1) (at₀ a.label) a.arg (a.argOf (val (a.whole d g))) fun i => by
      unfold arg argOf
      split
      · next b _ => exact .inl (by cases b <;> rfl)
      · exact .inl rfl
  have h₂ := Says.test (t := .true) (f := .false) (n := c) (·.2) h₁
    (.inl rfl : Says _ _ (some true)) (.inl rfl : Says _ _ (some false))
  have same : ∀ v : Option Bool, (v.bind fun v => bif v then some true else some false) = v
    | none | some false | some true => rfl
  rw [same, mean_with h g] at h₂
  exact h₂

/-- **With any fuels the program is one of its frame**, for every number. So the bounds hold, whichever fuel is short. -/
theorem reads (d : Nat) (F : Nat → Nat × Nat) (l c : Nat) : (a.frame d).Reads (a.run F l c) where
  settled := REP31.test_settled .true .false _ _
  says g := (says_frame h F l c g).imp_right (·.2)
  along g := by
    refine kept_along.one _ (open_along (val_coherent _) _ d _ _ _ ?_ (fun j hj => .inl ⟨_, List.mem_append_left _
      (List.mem_map_of_mem (f := fun j => (part (.prog (at₀ a.num)) j, if j = d then (0, 0) else (1, 1)))
        (List.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩) (fun p hp => ok h (List.mem_append_right _ hp) g) fun i => ?_) .true .false
    · exact (congrArg _ (show val (a.whole d g) (.prog (at₀ a.num)) = number d from ite_eq_left rfl)).trans (number_decode d)
    · unfold arg
      split
      · next b _ => cases b <;> constructor
      · next l e => exact clear_hole (ok h (bit_draw h e) g)

/-- **With enough fuel of each kind no path for `d` is cut.** -/
theorem cut_none {F : Nat → Nat × Nat} {l c : Nat} (hl : Opens a.text F l d) (hc : 0 < c) (budget : Nat) :
    (a.frame d).mass (cuts (a.run F l c) budget) = 0 :=
  Frame.uncut (fine h d) (reads h d F l c) fun g e => by
    have := e.symm.trans ((says_frame h F l c g).resolve_right fun h => h.1 ⟨hl, hc⟩)
    generalize (a.frame d).mean g = u at this
    cases u <;> cases this

end Frame

/-- **A query that matches on a call** of a program that follows a text is this program, with one fuel for all. -/
theorem query_ask {q : REP157.Gen m} {r : REP211.Rec m} (hq : Follows q r) {M : Match} (hM : IsTest M) (num label : Nat) (bits : List Nat)
    (args : Fin m → Bool ⊕ Nat) {e : Fin m → Own} (he : ∀ i, e i = (⟨r, num, bits, label, args⟩ : Ask m).arg i) (n : Nat) :
    (M n (fun _ => .false) (fun _ => .true) (q n (at₀ label) (.hole (.prog (at₀ num))) e)).toRef =
      (⟨r, num, bits, label, args⟩ : Ask m).run (fun j => (j, j)) n n := by
  rw [hM, hq, show e = _ from funext he]; rfl

end Ask
end Cleap.REP224
