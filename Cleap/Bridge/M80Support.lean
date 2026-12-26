import Cleap.Bridge.M51Retire
import Cleap.Bridge.M54Combine

/-!
# Cleap.Bridge.M80Support: a fact retires because several others stand for it, and its proof stays (step M80, an experiment)

doc/TASK-LEAN-AFTER-754.md M80; doc/reports/REPORT-M80.md. In step M51 a new fact pushes out the facts that follow from it alone. Step M54 leaves a row out where several others
imply it. Here a fact of step M51's search may retire for such a reason, and the reason may name facts that have retired before. **No rule, table or command reads this module.**

Two things can get lost when a fact retires, and each has its own evidence:

* **Why the fact holds.** Its line in the archive says so (`Store.saved`).
* **Why it isn't needed.** The facts that are still active imply it. A `Cert` says how, with multipliers.

The discipline for the second is the shape of `Trail`: **a certificate names only facts that were active after its fact had retired.** So each one leads to later facts, and at the end
to active ones. A circle can't be written down.

* `Trail.expand`: every fact that was ever active has a certificate that names active facts only. `Trail.same`: so the active facts have the same solutions as all of them.
* `Store.retire`: takes a certificate from outside, which may name any fact, and replaces the retired ones by what stands for them. If the fact itself turns up at least as often as it is
  proved, the reason is circular. The other refusals are for a name without a line, a name whose line says something else, and a line that was never a fact.
* `Store.rebuild`: two lines of step M23 that prove a retired fact again from its certificate, without its own line.
* `Store.compact`: the lines that nothing active needs are dropped, and the others get new numbers.
-/

namespace Cleap.Bridge.M80Support

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.AbsCases (lin2 unit)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (implied push)
open Cleap.Bridge.M51Retire (Checked find_grown push_checked implied_holds)

/-- A fact under its name in the archive. The row is a part of the name, so that a number alone can't stand for another fact. -/
abbrev Named := Src × Row

/-- A sum of facts with multipliers. They are natural numbers, so no inequality can be turned round. -/
abbrev Parts := List (Nat × Named)

/-! ## Sums of facts -/

/-- A number of a row: the constant, or the coefficient of an unknown. -/
def part : Option Nat → Row → Int
  | none, r => r.2
  | some j, r => r.1.getD j 0

/-- The sum of these numbers, each with its multiplier. -/
def weigh (f : Row → Int) : Parts → Int
  | [] => 0
  | (m, a) :: ps => (m : Int) * f a.2 + weigh f ps

/-- The facts added up. -/
def combine (n : Nat) : Parts → Row
  | [] => (List.replicate n 0, 0)
  | (m, a) :: ps => plus m a.2 (combine n ps)

def Wide (n : Nat) (a : Named) : Prop := a.2.1.length = n

instance (n : Nat) (a : Named) : Decidable (Wide n a) := inferInstanceAs (Decidable (_ = _))

theorem lin2_getD (l m : Int) : ∀ {a b : List Int} (j : Nat), a.length = b.length → (lin2 l a m b).getD j 0 = l * a.getD j 0 + m * b.getD j 0
  | [], [], j, _ => by show (0 : Int) = l * 0 + m * 0; omega
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: as, _ :: bs, j + 1, h => lin2_getD l m (a := as) (b := bs) j (Nat.succ.inj h)

theorem part_plus (o : Option Nat) {m : Int} {r t : Row} (h : r.1.length = t.1.length) : part o (plus m r t) = m * part o r + part o t := match o with
  | none => rfl
  | some j => by
    show (lin2 m r.1 1 t.1).getD j 0 = _
    rw [lin2_getD m 1 j h, Int.one_mul]; rfl

theorem combine_length {n : Nat} : ∀ {ps : Parts}, (∀ p ∈ ps, Wide n p.2) → (combine n ps).1.length = n
  | [], _ => List.length_replicate
  | p :: _, h => plus_length (h p (.head _)) (combine_length fun q hq => h q (.tail _ hq))

theorem part_combine (o : Option Nat) {n : Nat} : ∀ {ps : Parts}, (∀ p ∈ ps, Wide n p.2) → part o (combine n ps) = weigh (part o) ps
  | [], _ => match o with
    | none => rfl
    | some j => by
      show (List.replicate n (0 : Int)).getD j 0 = 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
  | (m, a) :: ps, h => by
    have ht : ∀ p ∈ ps, Wide n p.2 := fun q hq => h q (.tail _ hq)
    show part o (plus m a.2 (combine n ps)) = _
    rw [part_plus o ((h _ (.head _)).trans (combine_length ht).symm), part_combine o ht]; rfl

theorem combine_holds {n : Nat} {y : List Nat} : ∀ {ps : Parts}, (∀ p ∈ ps, Holds n y p.2.2) → Holds n y (combine n ps)
  | [], _ => ⟨List.length_replicate, by show dot (List.replicate n 0) y + 0 ≤ 0; rw [dot_zeros]; exact Int.le_refl _⟩
  | p :: _, h => plus_holds (Int.natCast_nonneg _) (h p (.head _)) (combine_holds fun q hq => h q (.tail _ hq))

theorem zip_all_iff : ∀ {a b : List Int}, a.length = b.length → (((a.zip b).all fun (x, y) => x ≤ y) = true ↔ ∀ j : Nat, a.getD j 0 ≤ b.getD j 0)
  | [], [], _ => ⟨fun _ _ => Int.le_refl _, fun _ => rfl⟩
  | x :: as, y :: bs, h => by
    show ((decide (x ≤ y) && (as.zip bs).all fun (x, y) => x ≤ y) = true) ↔ _
    rw [Bool.and_eq_true_iff, zip_all_iff (Nat.succ.inj h), decide_eq_true_iff]
    exact ⟨fun h j => match j with | 0 => h.1 | j + 1 => h.2 j, fun h => ⟨h 0, fun j => h (j + 1)⟩⟩

/-- Step M30's test between two rows, number by number. -/
theorem implied_iff {r t : Row} (h : r.1.length = t.1.length) : implied r t = true ↔ ∀ o, part o r ≤ part o t := by
  unfold implied
  rw [Bool.and_eq_true_iff, zip_all_iff h, decide_eq_true_iff]
  exact ⟨fun h o => match o with | none => h.1 | some j => h.2 j, fun h => ⟨h none, fun j => h (some j)⟩⟩

/-! ## The check of a certificate -/

/-- A multiple of a row. -/
def scaled (m : Nat) (r : Row) : Row := (r.1.map ((m : Int) * ·), (m : Int) * r.2)

theorem part_scaled (o : Option Nat) (m : Nat) (r : Row) : part o (scaled m r) = (m : Int) * part o r := match o with
  | none => rfl
  | some j => by
    show (r.1.map ((m : Int) * ·)).getD j 0 = (m : Int) * r.1.getD j 0
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases r.1[j]? with
    | none => exact (Int.mul_zero _).symm
    | some c => rfl

/-- **The check**: number by number, the multiple of the row is at most the sum. What is missing in a coefficient is a multiple of `0 ≤ y`. -/
def covers (n times : Nat) (r : Row) (ps : Parts) : Bool :=
  decide (r.1.length = n) && ps.all (fun p => decide (Wide n p.2)) && implied (scaled times r) (combine n ps)

theorem covers_iff {n times : Nat} {r : Row} {ps : Parts} : covers n times r ps = true ↔
    r.1.length = n ∧ (∀ p ∈ ps, Wide n p.2) ∧ ∀ o, (times : Int) * part o r ≤ weigh (part o) ps := by
  unfold covers
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_iff, List.all_eq_true, and_assoc]
  refine and_congr_right fun hr => ?_
  constructor
  · rintro ⟨hw, h⟩
    have hw : ∀ p ∈ ps, Wide n p.2 := fun p hp => of_decide_eq_true (hw p hp)
    refine ⟨hw, fun o => ?_⟩
    rw [← part_scaled, ← part_combine o hw]
    exact (implied_iff (by rw [combine_length hw]; exact (List.length_map ..).trans hr)).mp h o
  · rintro ⟨hw, h⟩
    refine ⟨fun p hp => decide_eq_true (hw p hp), (implied_iff (by rw [combine_length hw]; exact (List.length_map ..).trans hr)).mpr fun o => ?_⟩
    rw [part_scaled, part_combine o hw]; exact h o

/-- **Why a fact isn't needed**: a positive multiple of it follows from facts in `act`. -/
structure Cert (n : Nat) (f : Named) (act : List Named) where
  times : Nat
  parts : Parts
  pos : 0 < times
  live : ∀ p ∈ parts, p.2 ∈ act
  ok : covers n times f.2 parts = true

section Certificates

variable {n : Nat} {f : Named} {act next : List Named}

/-- **What satisfies the facts that are named satisfies this one.** -/
theorem Cert.holds (c : Cert n f act) {y : List Nat} (h : ∀ a ∈ act, Holds n y a.2) : Holds n y f.2 := by
  have hc := combine_holds (n := n) (y := y) (ps := c.parts) fun p hp => h _ (c.live p hp)
  have ok := Bool.and_eq_true_iff.mp c.ok
  have hw : f.2.1.length = n := (covers_iff.mp c.ok).1
  have hs := implied_holds ok.2 ((List.length_map ..).trans hw) hc
  refine ⟨hw, ?_⟩
  have h2 : dot (f.2.1.map ((c.times : Int) * ·)) y + (c.times : Int) * f.2.2 ≤ 0 := hs.2
  rw [M54Combine.dot_times, ← Int.mul_add] at h2
  exact Int.not_lt.mp fun h => Int.not_lt.mpr h2 (Int.mul_pos (Int.natCast_pos.mpr c.pos) h)

/-- An active fact stands for itself. -/
def Cert.self (hw : Wide n f) (h : f ∈ act) : Cert n f act where
  times := 1
  parts := [(1, f)]
  pos := Nat.one_pos
  live p hp := by cases List.mem_singleton.mp hp; exact h
  ok := covers_iff.mpr ⟨hw, fun p hp => by cases List.mem_singleton.mp hp; exact hw, fun o => by
    show (1 : Int) * _ ≤ (1 : Int) * _ + 0; omega⟩

/-- **Step M51's dominance is the special case** of one other fact with the multiplier 1. -/
def Cert.single {g : Named} (h : implied f.2 g.2 = true) (hf : Wide n f) (hw : Wide n g) (hg : g ∈ act) : Cert n f act where
  times := 1
  parts := [(1, g)]
  pos := Nat.one_pos
  live p hp := by cases List.mem_singleton.mp hp; exact hg
  ok := covers_iff.mpr ⟨hf, fun p hp => by cases List.mem_singleton.mp hp; exact hw, fun o => by
    have := (implied_iff (hf.trans hw.symm)).mp h o
    show (1 : Int) * _ ≤ (1 : Int) * _ + 0; omega⟩

/-- A certificate from outside, if it is one. -/
def Cert.make? (n : Nat) (f : Named) (act : List Named) (times : Nat) (parts : Parts) : Option (Cert n f act) :=
  if h : 0 < times ∧ (∀ p ∈ parts, p.2 ∈ act) ∧ covers n times f.2 parts = true then some ⟨times, parts, h.1, h.2.1, h.2.2⟩ else none

/-! ## Putting certificates into one another -/

def scale (m : Nat) (ps : Parts) : Parts := ps.map fun p => (m * p.1, p.2)

theorem weigh_scale (φ : Row → Int) (m : Nat) : ∀ ps : Parts, weigh φ (scale m ps) = (m : Int) * weigh φ ps
  | [] => (Int.mul_zero _).symm
  | (k, a) :: ps => by
    show ((m * k : Nat) : Int) * φ a.2 + weigh φ (scale m ps) = (m : Int) * ((k : Int) * φ a.2 + weigh φ ps)
    rw [weigh_scale φ m ps, Int.mul_add, Int.natCast_mul, Int.mul_assoc]

/-- One more part. **A fact that is there already gets the sum of the two multipliers**, so a list never names a fact twice, however many ways lead to it. -/
def put (m : Nat) (a : Named) : Parts → Parts
  | [] => [(m, a)]
  | (k, b) :: ps => if a = b then (m + k, b) :: ps else (k, b) :: put m a ps

theorem weigh_put (φ : Row → Int) (m : Nat) (a : Named) : ∀ ps : Parts, weigh φ (put m a ps) = (m : Int) * φ a.2 + weigh φ ps
  | [] => rfl
  | (k, b) :: ps => by
    unfold put
    split
    · rename_i h; subst h
      show ((m + k : Nat) : Int) * φ a.2 + weigh φ ps = (m : Int) * φ a.2 + ((k : Int) * φ a.2 + weigh φ ps)
      rw [Int.natCast_add, Int.add_mul, Int.add_assoc]
    · show (k : Int) * φ b.2 + weigh φ (put m a ps) = (m : Int) * φ a.2 + ((k : Int) * φ b.2 + weigh φ ps)
      rw [weigh_put φ m a ps]; omega

theorem mem_put {m : Nat} {a : Named} : ∀ {ps : Parts}, ∀ p ∈ put m a ps, p.2 = a ∨ ∃ q ∈ ps, q.2 = p.2
  | [], _, h => by cases List.mem_singleton.mp h; exact .inl rfl
  | (k, b) :: ps, p, h => by
    unfold put at h
    split at h
    · rename_i e
      cases h with
      | head => exact .inl e.symm
      | tail _ h => exact .inr ⟨p, .tail _ h, rfl⟩
    · cases h with
      | head => exact .inr ⟨_, .head _, rfl⟩
      | tail _ h => exact (mem_put p h).elim .inl fun ⟨q, hq, e⟩ => .inr ⟨q, .tail _ hq, e⟩

def merge (ps qs : Parts) : Parts := ps.foldr (fun p qs => put p.1 p.2 qs) qs

theorem weigh_merge (φ : Row → Int) (qs : Parts) : ∀ ps : Parts, weigh φ (merge ps qs) = weigh φ ps + weigh φ qs
  | [] => (Int.zero_add _).symm
  | (m, a) :: ps => by
    show weigh φ (put m a (merge ps qs)) = (m : Int) * φ a.2 + weigh φ ps + weigh φ qs
    rw [weigh_put, weigh_merge φ qs ps, Int.add_assoc]

theorem mem_merge {qs : Parts} {P : Named → Prop} (hq : ∀ q ∈ qs, P q.2) : ∀ {ps : Parts}, (∀ p ∈ ps, P p.2) → ∀ p ∈ merge ps qs, P p.2
  | [], _, p, h => hq p h
  | q :: _, hp, p, h => (mem_put p h).elim (fun e => e ▸ hp q (.head _))
    fun ⟨r, hr, e⟩ => e ▸ mem_merge hq (fun p hp' => hp p (.tail _ hp')) r hr

/-- A sum of facts that all have a certificate, over what these name. **The first number says how often the sum is there.** -/
def gather (h : ∀ a, a ∈ act → Cert n a next) : (ps : Parts) → (∀ p ∈ ps, p.2 ∈ act) → Nat × Parts
  | [], _ => (1, [])
  | (m, a) :: ps, hp =>
    let c := h a (hp _ (.head _))
    let r := gather h ps fun q hq => hp q (.tail _ hq)
    (r.1 * c.times, merge (scale (m * r.1) c.parts) (scale c.times r.2))

theorem gather_spec (h : ∀ a, a ∈ act → Cert n a next) : ∀ (ps : Parts) (hp : ∀ p ∈ ps, p.2 ∈ act),
    0 < (gather h ps hp).1 ∧ (∀ p ∈ (gather h ps hp).2, p.2 ∈ next ∧ Wide n p.2) ∧
      ∀ o, ((gather h ps hp).1 : Int) * weigh (part o) ps ≤ weigh (part o) (gather h ps hp).2
  | [], _ => ⟨Nat.one_pos, nofun, fun _ => Int.le_refl _⟩
  | (m, a) :: ps, hp => by
    obtain ⟨h1, h2, h3⟩ := gather_spec h ps fun q hq => hp q (.tail _ hq)
    have hc := covers_iff.mp (h a (hp _ (.head _))).ok
    refine ⟨Nat.mul_pos h1 (h a _).pos, ?_, fun o => ?_⟩
    · refine mem_merge (P := fun a => a ∈ next ∧ Wide n a) (fun q hq => ?_) (fun q hq => ?_)
      · obtain ⟨r, hr, e⟩ := List.mem_map.mp hq; cases e; exact h2 r hr
      · obtain ⟨r, hr, e⟩ := List.mem_map.mp hq; cases e; exact ⟨(h a _).live r hr, hc.2.1 r hr⟩
    · show _ ≤ weigh (part o) (merge (scale (m * _) _) (scale _ _))
      rw [weigh_merge, weigh_scale, weigh_scale]
      have e1 := Int.mul_le_mul_of_nonneg_left (hc.2.2 o) (Int.natCast_nonneg (m * (gather h ps fun q hq => hp q (.tail _ hq)).1))
      have e2 := Int.mul_le_mul_of_nonneg_left (h3 o) (Int.natCast_nonneg (h a (hp _ (.head _))).times)
      refine Int.le_trans (Int.le_of_eq ?_) (Int.add_le_add e1 e2)
      show ((_ * _ : Nat) : Int) * ((m : Int) * part o a.2 + weigh (part o) ps) = _
      simp only [Int.natCast_mul, Int.mul_add]
      generalize (((gather h ps _).1 : Nat) : Int) = x
      generalize (((h a _).times : Nat) : Int) = z
      generalize part o a.2 = u
      generalize weigh (part o) ps = w
      ac_rfl

/-- The numbers of a certificate without their common divisor, if the check agrees. -/
def Cert.reduce (c : Cert n f act) : Cert n f act :=
  let g := c.parts.foldl (fun g p => g.gcd p.1) c.times
  if h : 0 < c.times / g ∧ covers n (c.times / g) f.2 (c.parts.map fun p => (p.1 / g, p.2)) = true then
    ⟨c.times / g, c.parts.map fun p => (p.1 / g, p.2), h.1, fun p hp => by obtain ⟨q, hq, e⟩ := List.mem_map.mp hp; cases e; exact c.live q hq, h.2⟩
  else c

/-- **A certificate whose facts have certificates of their own**, over what those name. -/
def Cert.through (c : Cert n f act) (h : ∀ a, a ∈ act → Cert n a next) : Cert n f next :=
  let r := gather h c.parts c.live
  Cert.reduce ⟨r.1 * c.times, r.2, Nat.mul_pos (gather_spec h c.parts c.live).1 c.pos, fun p hp => ((gather_spec h c.parts c.live).2.1 p hp).1, by
    obtain ⟨-, h2, h3⟩ := gather_spec h c.parts c.live
    obtain ⟨w1, w2, w3⟩ := covers_iff.mp c.ok
    refine covers_iff.mpr ⟨w1, fun p hp => (h2 p hp).2, fun o => ?_⟩
    rw [Int.natCast_mul, Int.mul_assoc]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (w3 o) (Int.natCast_nonneg _)) (h3 o)⟩

end Certificates

/-! ## The trail of the facts that retired -/

/-- A fact that retires, and why the facts that stay stand for it. -/
structure Gone (n : Nat) (next : List Named) where
  fact : Named
  why : Cert n fact next

/-- **How the active facts came to be these.** In a step, any facts come, and some go. Each that goes has a certificate that names only facts that are active after the step. A fact can
also come and go within one step.
**That is the whole discipline**: there is no way to write a certificate that names its own fact, or two facts that retire because of each other. -/
inductive Trail (n : Nat) : List Named → Type where
  | start (act : List Named) (wide : ∀ a ∈ act, Wide n a) : Trail n act
  | step {act next : List Named} (t : Trail n act) (wide : ∀ a ∈ next, Wide n a) (gone : List (Gone n next))
      (all : ∀ a ∈ act, a ∈ next ∨ a ∈ gone.map (·.fact)) : Trail n next

section Trails

variable {n : Nat} {act next : List Named}

/-- Every fact that was active at some time. -/
def Trail.ever : {act : List Named} → Trail n act → List Named
  | _, .start act _ => act
  | next, .step t _ gone _ => next ++ ((gone.map (·.fact)).filter (· ∉ next) ++ t.ever.filter fun a => a ∉ next ∧ a ∉ gone.map (·.fact))

theorem Trail.wide : {act : List Named} → (t : Trail n act) → ∀ a ∈ act, Wide n a
  | _, .start _ w => w
  | _, .step _ w _ _ => w

theorem Trail.active_ever : {act : List Named} → (t : Trail n act) → ∀ a ∈ act, a ∈ t.ever
  | _, .start _ _, _, h => h
  | _, .step _ _ _ _, _, h => List.mem_append_left _ h

theorem Trail.mem_step {t : Trail n act} {w : ∀ a ∈ next, Wide n a} {gone : List (Gone n next)} {all} {a : Named} :
    a ∈ (Trail.step t w gone all).ever ↔ a ∈ next ∨ a ∈ gone.map (·.fact) ∨ a ∈ t.ever := by
  show a ∈ next ++ ((gone.map (·.fact)).filter (· ∉ next) ++ t.ever.filter fun a => a ∉ next ∧ a ∉ gone.map (·.fact)) ↔ _
  rw [List.mem_append, List.mem_append, List.mem_filter, List.mem_filter, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · exact fun h => h.imp id fun h => h.imp And.left And.left
  · intro h
    by_cases hn : a ∈ next
    · exact .inl hn
    · by_cases hg : a ∈ gone.map (·.fact)
      · exact .inr (.inl ⟨hg, hn⟩)
      · exact .inr (.inr ⟨(h.resolve_left hn).resolve_left hg, hn, hg⟩)

/-- The certificate on record. -/
def recorded (a : Named) : (gone : List (Gone n next)) → a ∈ gone.map (·.fact) → Cert n a next
  | [], h => absurd h List.not_mem_nil
  | g :: gone, h => if e : g.fact = a then e ▸ g.why else recorded a gone ((List.mem_cons.mp h).resolve_left fun h => e h.symm)

/-- **Every fact that was ever active follows from the facts that are active now**, with a certificate that names no other. The recursion is over the trail, and it is the
order in which the facts retired that makes it end. -/
def Trail.expand : {act : List Named} → (t : Trail n act) → (f : Named) → f ∈ t.ever → Cert n f act
  | _, .start _ w, f, h => .self (w f h) h
  | next, .step t w gone all, f, h =>
    if hn : f ∈ next then .self (w f hn) hn else
    if hg : f ∈ gone.map (·.fact) then recorded f gone hg else
    (t.expand f (((mem_step.mp h).resolve_left hn).resolve_left hg)).through fun a ha =>
      if hn : a ∈ next then .self (w a hn) hn else recorded a gone ((all a ha).resolve_left hn)

/-- **Nothing is lost**: the active facts have the same solutions as all the facts that there ever were. -/
theorem Trail.same (t : Trail n act) (y : List Nat) : (∀ a ∈ act, Holds n y a.2) ↔ ∀ a ∈ t.ever, Holds n y a.2 :=
  ⟨fun h a ha => (t.expand a ha).holds h, fun h a ha => h a (t.active_ever a ha)⟩

end Trails

/-! ## The archive and the trail together -/

section Saved

variable {n : Nat} {gs : List Con}

/-- The archive has a line that says this fact, under this name. -/
def Saved (n : Nat) (gs : List Con) (lines : List Line) (a : Named) : Prop := M23Round.find n gs lines lines.length a.1 = .ok a.2

theorem total_wide {look : Src → Except Why Row} (h : ∀ s r, look s = .ok r → r.1.length = n) : ∀ {ps : List (Int × Src)} {r : Row},
    total n look ps = .ok r → r.1.length = n
  | [], _, e => by cases e; exact List.length_replicate
  | (m, s) :: ps, r, e => by
    dsimp only [total] at e
    split at e
    · cases e
    · split at e
      · rename_i hr ht; cases e; exact plus_length (h _ _ hr) (total_wide h ht)
      · cases e
      · cases e

theorem derive_wide {look : Src → Except Why Row} (h : ∀ s r, look s = .ok r → r.1.length = n) : ∀ {R : Rule} {r : Row}, derive n look R = .ok r → r.1.length = n
  | .sum _, _, e => total_wide h e
  | .div d s, r, e => by
    dsimp only [derive] at e
    split at e
    · cases e
    · split at e
      · cases e
      · rename_i hr
        split at e
        · cases e
        · cases e; exact (List.length_map ..).trans (h _ _ hr)

theorem find_wide {ls : List Line} {before : Nat} (h : ∀ (i : Nat) (l : Line), i < before → ls[i]? = some l → l.says.1.length = n) (s : Src) (r : Row)
    (e : M23Round.find n gs ls before s = .ok r) : r.1.length = n := by
  cases s with
  | row i =>
    dsimp only [M23Round.find] at e
    split at e
    · split at e
      · rename_i hl; cases e; exact hl
      · cases e
    · cases e
  | line i =>
    dsimp only [M23Round.find] at e
    split at e
    · rename_i l hl
      split at e
      · rename_i hi; cases e; exact h i l hi hl
      · cases e
    · cases e
  | unknown j =>
    dsimp only [M23Round.find] at e
    split at e
    · cases e; exact unit_length ..
    · cases e

theorem lines_wide {ls : List Line} (h : Checked n gs ls) : ∀ (b i : Nat) (l : Line), i < b → ls[i]? = some l → l.says.1.length = n
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | b + 1, i, l, hi, e => by
    have hl := wrong_none (firstWrong_none h i l e)
    rw [Nat.zero_add] at hl
    exact derive_wide (find_wide fun j l' hj e' => lines_wide h b j l' (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)) e') hl

theorem Saved.wide {ls : List Line} {a : Named} (h : Checked n gs ls) (s : Saved n gs ls a) : Wide n a := find_wide (lines_wide h ls.length) _ _ s

/-- **A saved fact holds at every solution of the original rows.** -/
theorem Saved.holds {ls : List Line} {a : Named} (h : Checked n gs ls) (s : Saved n gs ls a) {y : List Nat} (hy : Sol gs y) : Holds n y a.2 :=
  find_sound hy (lines_sound hy h ls.length) _ _ s

end Saved

/-- **An archive that step M23's check accepts, and the trail of its facts.** Each fact that was ever active has its line there, so none can retire before it is saved. -/
structure Store (n : Nat) (gs : List Con) where
  lines : List Line
  checked : Checked n gs lines
  active : List Named
  trail : Trail n active
  saved : ∀ a ∈ trail.ever, Saved n gs lines a

/-- A request to retire a fact: `times` of it follow from the parts, which may name any facts. -/
structure Request where
  fact : Named
  times : Nat
  parts : Parts
  deriving DecidableEq, Repr

inductive Refusal where
  /-- The fact isn't active. -/
  | inactive
  /-- The archive has no line under this name: the evidence isn't saved, or the archive was compacted. -/
  | unsaved (name : Src)
  /-- **The line under this name says another row.** So the name comes from another state of the archive. -/
  | stale (name : Src) (says : Row)
  /-- There is such a line, but it was never an active fact, and so nothing says what stands for it. -/
  | never (name : Src)
  /-- The multiplier of the fact is 0. -/
  | zero
  /-- The multiple of the row isn't covered by the sum. -/
  | short (row sum : Row)
  /-- **With the retired facts replaced by what stands for them, `own` of the fact are needed for `times` of it.** -/
  | circular (times own : Nat)
  deriving DecidableEq, Repr

namespace Store

variable {n : Nat} {gs : List Con}

/-- The guards are active, and there is no line yet. -/
def initial (gs : List Con) (wide : ∀ c ∈ gs, c.cs.length = n) : Store n gs :=
  let act : List Named := gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k))
  have saved : ∀ a ∈ act, Saved n gs [] a := fun a ha => by
    obtain ⟨⟨c, i⟩, hc, e⟩ := List.mem_map.mp ha
    cases e
    have hc := List.mk_mem_zipIdx_iff_getElem?.mp hc
    unfold Saved
    dsimp only [M23Round.find]
    rw [hc]
    dsimp only
    rw [ite_eq_left (wide c (List.mem_of_getElem? hc))]
  { lines := [], checked := rfl, active := act, trail := .start act fun a ha => Saved.wide (gs := gs) (ls := []) rfl (saved a ha), saved }

/-- One more line, and its row as an active fact. -/
def learn (s : Store n gs) (how : Rule) : Option (Store n gs) :=
  match h : push n gs s.lines how with
  | none => none
  | some (lines, src, r) =>
    have hp := push_checked s.checked h
    have old : ∀ a ∈ s.trail.ever, Saved n gs lines a := fun a ha => by
      obtain ⟨more, e⟩ := hp.2.2.1
      show M23Round.find n gs lines lines.length a.1 = _
      rw [e]; exact find_grown (by rw [List.length_append]; exact Nat.le_add_right _ _) (s.saved a ha)
    have new : ∀ a ∈ s.active ++ [(src, r)], Saved n gs lines a := fun a ha => (List.mem_append.mp ha).elim (fun h => old a (s.trail.active_ever a h))
      fun h => by cases List.mem_singleton.mp h; exact hp.2.1
    some { lines, checked := hp.1, active := s.active ++ [(src, r)]
           trail := .step s.trail (fun a ha => (new a ha).wide hp.1) [] fun _ ha => .inl (List.mem_append_left _ ha)
           saved := fun a ha => (Trail.mem_step.mp ha).elim (new a) fun ha => ha.elim (nomatch ·) (old a) }

/-- What is wrong with a name, or that it names a fact that was active at some time. -/
def cited (s : Store n gs) (a : Named) : Except Refusal (PLift (a ∈ s.trail.ever)) :=
  match M23Round.find n gs s.lines s.lines.length a.1 with
  | .error _ => .error (.unsaved a.1)
  | .ok r => if r ≠ a.2 then .error (.stale a.1 r) else if h : a ∈ s.trail.ever then .ok ⟨h⟩ else .error (.never a.1)

def citedAll (s : Store n gs) : (ps : Parts) → Except Refusal (PLift (∀ p ∈ ps, p.2 ∈ s.trail.ever))
  | [] => .ok ⟨nofun⟩
  | p :: ps => match s.cited p.2 with
    | .error w => .error w
    | .ok ⟨h⟩ => match s.citedAll ps with
      | .error w => .error w
      | .ok ⟨hs⟩ => .ok ⟨List.forall_mem_cons.mpr ⟨h, hs⟩⟩

/-- How often a sum names a fact, and the sum without it. -/
def own (f : Named) : Parts → Nat
  | [] => 0
  | (m, a) :: ps => if a = f then m + own f ps else own f ps

theorem weigh_own (φ : Row → Int) (f : Named) : ∀ ps : Parts, weigh φ ps = (own f ps : Int) * φ f.2 + weigh φ (ps.filter (·.2 ≠ f))
  | [] => by show (0 : Int) = 0 * _ + 0; omega
  | (m, a) :: ps => by
    have ih := weigh_own φ f ps
    unfold own
    by_cases h : a = f
    · rw [ite_eq_left h, List.filter_cons_of_neg (p := fun x => decide (x.2 ≠ f)) (a := (m, a)) (fun hn => (show a ≠ f from of_decide_eq_true hn) h)]
      subst h
      show (m : Int) * φ a.2 + weigh φ ps = _
      rw [ih, Int.natCast_add, Int.add_mul]; omega
    · rw [ite_eq_right h, List.filter_cons_of_pos (p := fun x => decide (x.2 ≠ f)) (a := (m, a)) (decide_eq_true h)]
      show (m : Int) * φ a.2 + weigh φ ps = _ + ((m : Int) * φ a.2 + _)
      rw [ih]; omega

/-- **The reason in full**, over active facts other than the one that is to go. -/
def reason (s : Store n gs) (q : Request) : Except Refusal (Cert n q.fact (s.active.filter (· ≠ q.fact))) :=
  match s.citedAll q.parts with
  | .error w => .error w
  | .ok ⟨h⟩ =>
    if q.times = 0 then .error .zero else
    if hc : covers n q.times q.fact.2 q.parts = true then
      let r := gather s.trail.expand q.parts h
      let times := r.1 * q.times
      if ho : own q.fact r.2 < times then
        .ok (Cert.reduce ⟨times - own q.fact r.2, r.2.filter (·.2 ≠ q.fact), Nat.sub_pos_of_lt ho,
          fun p hp => by
            have hp := List.mem_filter.mp hp
            exact List.mem_filter.mpr ⟨((gather_spec _ _ h).2.1 p hp.1).1, hp.2⟩,
          by
            obtain ⟨-, h2, h3⟩ := gather_spec s.trail.expand q.parts h
            obtain ⟨w1, -, w3⟩ := covers_iff.mp hc
            refine covers_iff.mpr ⟨w1, fun p hp => (h2 p (List.mem_filter.mp hp).1).2, fun o => ?_⟩
            have e1 := Int.le_trans (Int.mul_le_mul_of_nonneg_left (w3 o) (Int.natCast_nonneg r.1)) (h3 o)
            rw [weigh_own (part o) q.fact r.2, ← Int.mul_assoc, ← Int.natCast_mul] at e1
            rw [Int.natCast_sub (Nat.le_of_lt ho), Int.sub_mul]
            exact Int.sub_left_le_of_le_add e1⟩)
      else .error (.circular times (own q.fact r.2))
    else .error (.short (scaled q.times q.fact.2) (combine n q.parts))

/-- **Retires a fact**, or says why not. The archive stays as it is. -/
def retire (s : Store n gs) (q : Request) : Except Refusal (Store n gs) :=
  if hq : q.fact ∈ s.active then match s.reason q with
    | .error w => .error w
    | .ok c =>
      let next := s.active.filter (· ≠ q.fact)
      have sub : ∀ a ∈ next, a ∈ s.active := fun _ h => (List.mem_filter.mp h).1
      .ok { lines := s.lines, checked := s.checked, active := next
            trail := .step s.trail (fun a h => s.trail.wide a (sub a h)) [⟨q.fact, c⟩] fun a h =>
              if e : a = q.fact then .inr (e ▸ .head _) else .inl (List.mem_filter.mpr ⟨h, decide_eq_true e⟩)
            saved := fun a h => (Trail.mem_step.mp h).elim (fun h => s.saved a (s.trail.active_ever a (sub a h))) fun h =>
              h.elim (fun h => by cases List.mem_singleton.mp h; exact s.saved _ (s.trail.active_ever _ hq)) (s.saved a) }
  else .error .inactive

/-- What a request does that is accepted. -/
theorem retire_ok {s s' : Store n gs} {q : Request} (h : s.retire q = .ok s') :
    q.fact ∈ s.active ∧ s'.active = s.active.filter (· ≠ q.fact) ∧ s'.lines = s.lines ∧ ∀ a, a ∈ s'.trail.ever ↔ a ∈ s.trail.ever := by
  unfold retire at h
  split at h
  · rename_i hq
    split at h
    · cases h
    · cases h
      exact ⟨hq, rfl, rfl, fun a => ⟨fun h => (Trail.mem_step.mp h).elim (fun h => s.trail.active_ever a (List.mem_filter.mp h).1) fun h =>
        h.elim (fun h => by cases List.mem_singleton.mp h; exact s.trail.active_ever _ hq) id, fun h => Trail.mem_step.mpr (.inr (.inr h))⟩⟩
  · cases h

/-- **A retirement loses nothing**: the facts that stay have the same solutions. -/
theorem retire_same {s s' : Store n gs} {q : Request} (h : s.retire q = .ok s') (y : List Nat) :
    (∀ a ∈ s'.active, Holds n y a.2) ↔ ∀ a ∈ s.active, Holds n y a.2 := by
  rw [s'.trail.same, s.trail.same]
  exact ⟨fun h' a ha => h' a (((retire_ok h).2.2.2 a).mpr ha), fun h' a ha => h' a (((retire_ok h).2.2.2 a).mp ha)⟩

/-- **Each fact of an accepted request has its line in the archive.** -/
theorem holds (s : Store n gs) {y : List Nat} (hy : Sol gs y) : ∀ a ∈ s.trail.ever, Holds n y a.2 := fun a ha => (s.saved a ha).holds s.checked hy

end Store

/-! ## The proof of a fact, from its certificate -/

section Rebuilt

variable {n : Nat} {gs : List Con} {f : Named} {act : List Named}

/-- What the sum has more than the multiple of the row, taken away with `0 ≤ y`. -/
def fill (n : Nat) (more : Nat → Int) : List (Int × Src) := (List.range n).map fun j => (more j, .unknown j)

def Cert.sum (c : Cert n f act) : Rule :=
  .sum (c.parts.map (fun p => ((p.1 : Int), p.2.1)) ++ fill n fun j => part (some j) (combine n c.parts) - c.times * part (some j) f.2)

/-- **Two more lines that prove the fact again**: the sum, and its division by the multiplier. With the archive, the name of the last line and its row. -/
def Cert.rebuild (c : Cert n f act) (gs : List Con) (lines : List Line) : Option (List Line × Src × Row) :=
  (push n gs lines c.sum).bind fun (lines, src, _) => push n gs lines (.div c.times src)

theorem unit_getD : ∀ (n j i : Nat), j < n → (unit n j (-1)).getD i 0 = if i = j then -1 else 0
  | _ + 1, 0, 0, _ => rfl
  | n + 1, 0, i + 1, _ => part_combine (some i) (n := n) (ps := []) nofun
  | _ + 1, _ + 1, 0, _ => rfl
  | n + 1, j + 1, i + 1, h => by
    show (unit n j (-1)).getD i 0 = _
    rw [unit_getD n j i (Nat.lt_of_succ_lt_succ h)]
    by_cases e : i = j
    · rw [ite_eq_left e, ite_eq_left (congrArg (· + 1) e)]
    · rw [ite_eq_right e, ite_eq_right fun h => e (Nat.succ.inj h)]

/-- As the library's, without the axiom of choice. -/
theorem range_nodup : ∀ k m : Nat, (List.range' k m).Nodup
  | _, 0 => .nil
  | k, m + 1 => List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl k (List.mem_range'_1.mp h).1, range_nodup (k + 1) m⟩

theorem total_fill {look : Src → Except Why Row} (hl : ∀ j, j < n → look (.unknown j) = .ok (unit n j (-1), 0)) {more : Nat → Int} (hm : ∀ j, 0 ≤ more j) :
    ∀ {js : List Nat}, (∀ j ∈ js, j < n) → js.Nodup → ∃ r, total n look (js.map fun j => (more j, .unknown j)) = .ok r ∧ r.1.length = n ∧ r.2 = 0 ∧
      ∀ i, r.1.getD i 0 = -(if i ∈ js then more i else 0)
  | [], _, _ => ⟨_, rfl, List.length_replicate, rfl, fun i => part_combine (some i) (n := n) (ps := []) nofun⟩
  | j :: js, hj, hd => by
    obtain ⟨t, h1, h2, h3, h4⟩ := total_fill hl hm (fun i hi => hj i (.tail _ hi)) (List.nodup_cons.mp hd).2
    have hj := hj j (.head _)
    have hu : (unit n j (-1)).length = n := unit_length ..
    refine ⟨plus (more j) (unit n j (-1), 0) t, ?_, plus_length hu h2, ?_, fun i => ?_⟩
    · show (if more j < 0 then _ else _) = _
      rw [ite_eq_right (Int.not_lt.mpr (hm j)), hl j hj, h1]
    · show more j * 0 + t.2 = 0
      omega
    · show part (some i) (plus _ _ _) = _
      rw [part_plus (some i) (hu.trans h2.symm)]
      show more j * (unit n j (-1)).getD i 0 + t.1.getD i 0 = _
      rw [h4, unit_getD n j i hj]
      by_cases e : i = j
      · subst e
        rw [ite_eq_left rfl, ite_eq_right (List.nodup_cons.mp hd).1, ite_eq_left (List.mem_cons_self ..)]; omega
      · rw [ite_eq_right e]
        by_cases hi : i ∈ js
        · rw [ite_eq_left hi, ite_eq_left (List.mem_cons_of_mem _ hi)]; omega
        · rw [ite_eq_right hi, ite_eq_right fun h => (List.mem_cons.mp h).elim e hi]; omega

theorem total_parts {look : Src → Except Why Row} {us : List (Int × Src)} {u : Row} (hu : total n look us = .ok u) (hn : u.1.length = n) :
    ∀ {ps : Parts}, (∀ p ∈ ps, look p.2.1 = .ok p.2.2 ∧ Wide n p.2) → ∃ r, total n look (ps.map (fun p => ((p.1 : Int), p.2.1)) ++ us) = .ok r ∧ r.1.length = n ∧
      ∀ o, part o r = weigh (part o) ps + part o u
  | [], _ => ⟨u, hu, hn, fun _ => (Int.zero_add _).symm⟩
  | (m, a) :: ps, h => by
    obtain ⟨t, h1, h2, h3⟩ := total_parts hu hn (ps := ps) fun p hp => h p (.tail _ hp)
    obtain ⟨ha, hw⟩ := h _ (.head _)
    refine ⟨plus m a.2 t, ?_, plus_length hw h2, fun o => ?_⟩
    · show (if (m : Int) < 0 then _ else _) = _
      rw [ite_eq_right (Int.not_lt.mpr (Int.natCast_nonneg m))]
      show (match look a.1, total n look (List.map _ ps ++ us) with | .ok r, .ok t => _ | .error w, _ | .ok _, .error w => _) = _
      rw [ha, h1]
    · rw [part_plus o (hw.trans h2.symm), h3, ← Int.add_assoc]; rfl

theorem firstLeft_of {d : Nat} : ∀ {cs : List Int} {i : Nat}, (∀ c ∈ cs, c % (d : Int) = 0) → firstLeft d cs i = none
  | [], _, _ => rfl
  | c :: cs, i, h => by
    unfold firstLeft
    rw [ite_eq_left (h c (.head _))]
    exact firstLeft_of fun b hb => h b (.tail _ hb)

theorem ext_getD : ∀ {a b : List Int}, a.length = b.length → (∀ j, j < a.length → a.getD j 0 = b.getD j 0) → a = b
  | [], [], _, _ => rfl
  | x :: as, y :: bs, hl, h => by
    have h0 : x = y := h 0 (Nat.succ_pos _)
    rw [h0, ext_getD (a := as) (b := bs) (Nat.succ.inj hl) fun j hj => h (j + 1) (Nat.succ_lt_succ hj)]

/-- **A fact that retired can be proved again without its own line**, from the lines of the facts that its certificate names. The row that comes out has the same coefficients,
and its constant can only be larger, so it says at least as much. -/
theorem Cert.rebuild_ok (c : Cert n f act) {lines : List Line} (hc : Checked n gs lines) (hs : ∀ a ∈ act, Saved n gs lines a) :
    ∃ lines' src r, c.rebuild gs lines = some (lines', src, r) ∧ Checked n gs lines' ∧ Saved n gs lines' (src, r) ∧ (∃ more, lines' = lines ++ more) ∧
      r.1 = f.2.1 ∧ f.2.2 ≤ r.2 := by
  obtain ⟨w1, w2, w3⟩ := covers_iff.mp c.ok
  have hmore : ∀ j, 0 ≤ part (some j) (combine n c.parts) - c.times * part (some j) f.2 := fun j => by
    rw [part_combine _ w2]; have := w3 (some j); omega
  obtain ⟨u, u1, u2, u3, u4⟩ := total_fill (n := n) (look := M23Round.find n gs lines lines.length) (fun j hj => by
    dsimp only [M23Round.find]; rw [ite_eq_left hj]) hmore (js := List.range n) (fun j => List.mem_range.mp) (List.range_eq_range' ▸ range_nodup 0 n)
  obtain ⟨t, t1, t2, t3⟩ := total_parts u1 u2 (ps := c.parts) fun p hp => ⟨hs _ (c.live p hp), w2 p hp⟩
  have p1 : push n gs lines c.sum = some (lines ++ [⟨c.sum, t⟩], .line lines.length, t) := by
    unfold push
    rw [show derive n (M23Round.find n gs lines lines.length) c.sum = .ok t from t1]
  obtain ⟨c1, s1, m1, -⟩ := push_checked hc p1
  have ht : t.1 = f.2.1.map ((c.times : Int) * ·) := ext_getD (t2.trans (w1.symm.trans (List.length_map ..).symm)) fun j hj => by
    have h1 := t3 (some j)
    have h2 := u4 j
    rw [ite_eq_left (List.mem_range.mpr (t2 ▸ hj)), part_combine _ w2] at h2
    have h3 : (f.2.1.map ((c.times : Int) * ·)).getD j 0 = _ := part_scaled (some j) c.times f.2
    rw [h3]
    change t.1.getD j 0 = _ + u.1.getD j 0 at h1
    omega
  have hz : ∀ x ∈ t.1, x % (c.times : Int) = 0 := fun x hx => by
    rw [ht] at hx
    obtain ⟨z, -, e⟩ := List.mem_map.mp hx
    rw [← e]; exact Int.mul_emod_right ..
  have hd : derive n (M23Round.find n gs (lines ++ [⟨c.sum, t⟩]) (lines ++ [(⟨c.sum, t⟩ : Line)]).length) (.div c.times (.line lines.length)) = .ok (divide c.times t) := by
    dsimp only [derive]
    rw [ite_eq_right (Nat.ne_of_gt c.pos), s1]
    dsimp only
    rw [firstLeft_of hz]
  have p2 := push_checked (how := .div c.times (.line lines.length)) c1 (by unfold push; rw [hd])
  refine ⟨_, _, _, ?_, p2.1, p2.2.1, Exists.intro ([⟨c.sum, t⟩, ⟨_, _⟩] : List Line) (List.append_assoc ..), ?_, ?_⟩
  · unfold Cert.rebuild
    rw [p1]
    show push n gs _ _ = _
    unfold push
    rw [hd]
    rfl
  · show t.1.map (· / (c.times : Int)) = f.2.1
    rw [ht, List.map_map]
    exact List.map_id''  (fun x => Int.mul_ediv_cancel_left x (Int.ne_of_gt (Int.natCast_pos.mpr c.pos))) _
  · show f.2.2 ≤ ceil t.2 c.times
    have h1 := t3 none
    have h2 := w3 none
    have h3 := (div_iff c.pos (-ceil t.2 c.times) t.2).mpr (by omega)
    have h4 : (c.times : Int) * f.2.2 ≤ c.times * ceil t.2 c.times := by
      rw [Int.mul_neg] at h3
      change t.2 = _ + u.2 at h1
      change (c.times : Int) * f.2.2 ≤ _ at h2
      omega
    exact Int.le_of_mul_le_mul_left h4 (Int.natCast_pos.mpr c.pos)

/-- What a derivation proves on the original rows, if step M23's check accepts its lines. -/
def proved (n : Nat) (gs : List Con) (D : Derivation) : Option Row := match firstWrong n gs D.lines 0 D.lines with
  | some _ => none
  | none => (M23Round.find n gs D.lines D.lines.length D.last).toOption

theorem proved_sound {D : Derivation} {r : Row} (h : proved n gs D = some r) {y : List Nat} (hy : Sol gs y) : Holds n y r := by
  unfold proved at h
  split at h
  · cases h
  · rename_i hc
    refine Saved.holds (ls := D.lines) (a := (D.last, r)) hc ?_ hy
    unfold Saved
    dsimp only
    generalize M23Round.find n gs D.lines D.lines.length D.last = x at h ⊢
    cases x with
    | error => cases h
    | ok => cases h; rfl

/-- **The certificate and all it stands on, on the original rows alone**: only the lines that are needed. -/
def Cert.replay (c : Cert n f act) (gs : List Con) (lines : List Line) : Option Derivation := (c.rebuild gs lines).map fun (lines, src, _) => M30Bound.pruned ⟨lines, src⟩

end Rebuilt

/-! ## New numbers for the lines -/

section Compaction

variable {n : Nat} {gs : List Con} {f : Named} {act : List Named}

/-- The fact under its new name. -/
def move (ren : Src → Src) (a : Named) : Named := (ren a.1, a.2)

theorem weigh_move (φ : Row → Int) (ren : Src → Src) : ∀ ps : Parts, weigh φ (ps.map fun p => (p.1, move ren p.2)) = weigh φ ps
  | [] => rfl
  | (_, _) :: ps => congrArg (_ + ·) (weigh_move φ ren ps)

/-- **New names change nothing in a certificate**, since its check reads the rows. -/
def Cert.move (ren : Src → Src) (c : Cert n f act) : Cert n (M80Support.move ren f) (act.map (M80Support.move ren)) where
  times := c.times
  parts := c.parts.map fun p => (p.1, M80Support.move ren p.2)
  pos := c.pos
  live p hp := by obtain ⟨q, hq, e⟩ := List.mem_map.mp hp; cases e; exact List.mem_map.mpr ⟨_, c.live q hq, rfl⟩
  ok := by
    obtain ⟨h1, h2, h3⟩ := covers_iff.mp c.ok
    exact covers_iff.mpr ⟨h1, fun p hp => by obtain ⟨q, hq, e⟩ := List.mem_map.mp hp; cases e; exact h2 q hq, fun o => by rw [weigh_move]; exact h3 o⟩

/-- The lines that these need, by way of others too. -/
def needed (lines : List Line) (roots : List Src) : List Nat :=
  lines.zipIdx.foldr (init := roots.flatMap M30Bound.named) fun (l, i) used => if used.contains i then M30Bound.Rule.named l.how ++ used else used

def onRule (ren : Src → Src) : Rule → Rule
  | .sum ps => .sum (ps.map fun (m, s) => (m, ren s))
  | .div d s => .div d (ren s)

instance (lines : List Line) : DecidablePred (Saved n gs lines) := fun a => match h : M23Round.find n gs lines lines.length a.1 with
  | .error _ => isFalse fun e => nomatch h.symm.trans e
  | .ok r => if e : r = a.2 then isTrue (h.trans (congrArg _ e)) else isFalse fun e' => e (Except.ok.inj (h.symm.trans e'))

/-- An archive after its compaction. The active facts are the same, under new names. -/
structure Compacted (s : Store n gs) where
  store : Store n gs
  ren : Src → Src
  active : store.active = s.active.map (move ren)

/-- **Drops the lines that no active fact needs.** The retired facts whose lines stay keep a certificate, and it names active facts at once. The new archive is checked again, line by line.
Nothing here says that this can't fail. If it did, there would be no new archive, and never a wrong one. -/
def Store.compact (s : Store n gs) : Option (Compacted s) :=
  let used := needed s.lines (s.active.map Prod.fst)
  let kept := s.lines.zipIdx.filter (used.contains ·.2)
  let ren : Src → Src
    | .line i => .line ((kept.findIdx? (·.2 = i)).getD 0)
    | s => s
  let lines := kept.map fun (l, _) => { l with how := onRule ren l.how }
  let stays : Named → Bool := fun a => match a.1 with
    | .line i => used.contains i
    | _ => true
  let old := (s.trail.ever.filter fun a => stays a && !s.active.contains a).attach
  let act := s.active.map (move ren)
  let gone : List (Gone n act) := old.map fun ⟨a, h⟩ => ⟨move ren a, (s.trail.expand a (List.mem_filter.mp h).1).move ren⟩
  if h : firstWrong n gs lines 0 lines = none ∧ ∀ a ∈ act ++ gone.map (·.fact), Saved n gs lines a then
    have wide : ∀ a ∈ act ++ gone.map (·.fact), Wide n a := fun a ha => (h.2 a ha).wide h.1
    some { ren, active := rfl, store := {
      lines, checked := h.1, active := act
      trail := .step (.start (act ++ gone.map (·.fact)) wide) (fun a ha => wide a (List.mem_append_left _ ha)) gone fun _ => List.mem_append.mp
      saved := fun a ha => (Trail.mem_step.mp ha).elim (fun ha => h.2 a (List.mem_append_left _ ha)) fun ha => ha.elim (fun ha => h.2 a (List.mem_append_right _ ha)) (h.2 a) } }
  else none

/-- **A compaction loses nothing either.** -/
theorem Compacted.same {s : Store n gs} (c : Compacted s) (y : List Nat) : (∀ a ∈ c.store.active, Holds n y a.2) ↔ ∀ a ∈ s.active, Holds n y a.2 := by
  rw [c.active]
  exact ⟨fun h a ha => h (move c.ren a) (List.mem_map.mpr ⟨a, ha, rfl⟩), fun h a ha => by obtain ⟨b, hb, e⟩ := List.mem_map.mp ha; cases e; exact h b hb⟩

/-- The certificate of a fact, for the archive after the compaction. The fact may have lost its line. -/
def Compacted.cert {s : Store n gs} (c : Compacted s) (h : f ∈ s.trail.ever) : Cert n (move c.ren f) c.store.active := c.active ▸ (s.trail.expand f h).move c.ren

/-- **Every fact that was ever active can be proved from the compacted archive**, also one whose own line was dropped. -/
theorem Compacted.proof {s : Store n gs} (c : Compacted s) (h : f ∈ s.trail.ever) :
    ∃ lines src r, (c.cert h).rebuild gs c.store.lines = some (lines, src, r) ∧ Checked n gs lines ∧ Saved n gs lines (src, r) ∧ r.1 = f.2.1 ∧ f.2.2 ≤ r.2 :=
  let ⟨l, src, r, h1, h2, h3, _, h4, h5⟩ := (c.cert h).rebuild_ok c.store.checked fun a ha => c.store.saved a (c.store.trail.active_ever a ha)
  ⟨l, src, r, h1, h2, h3, h4, h5⟩

end Compaction

/-! ## Step M54's certificates -/

section Deletions

open Cleap.Bridge.M42Thin (atMost)

variable {n : Nat} {act : List Named}

theorem addTimes_getD (l : Nat) : ∀ (cs ds : List Int) (j : Nat), (M54Combine.addTimes l cs ds).getD j 0 = (l : Int) * cs.getD j 0 + ds.getD j 0
  | [], ds, j => by show ds.getD j 0 = (l : Int) * 0 + _; omega
  | c :: cs, [], j => by
    show part (some j) (scaled l (c :: cs, 0)) = _
    rw [part_scaled]
    show _ = _ + (0 : Int)
    rw [Int.add_zero]; rfl
  | _ :: _, _ :: _, 0 => rfl
  | _ :: cs, _ :: ds, j + 1 => addTimes_getD l cs ds j

theorem part_sum (o : Option Nat) : ∀ (ls : List Nat) (act : List Named), part o (M54Combine.sum ls (act.map Prod.snd)) = weigh (part o) (ls.zip act)
  | [], _ | _ :: _, [] => match o with | none => rfl | some _ => rfl
  | l :: ls, a :: act => match o with
    | none => congrArg (_ + ·) (part_sum none ls act)
    | some j => by
      show (M54Combine.addTimes l _ _).getD j 0 = _
      rw [addTimes_getD]; exact congrArg (_ + ·) (part_sum (some j) ls act)

theorem atMost_getD : ∀ {cs ds : List Int}, atMost cs ds = true → ∀ j : Nat, cs.getD j 0 ≤ ds.getD j 0
  | [], [], _, _ => Int.le_refl _
  | [], d :: ds, h, j => by
    have h := List.all_eq_true.mp h
    show 0 ≤ (d :: ds).getD j 0
    rw [List.getD_eq_getElem?_getD]
    cases e : (d :: ds)[j]? with
    | none => exact Int.le_refl _
    | some x => exact of_decide_eq_true (h x (List.mem_of_getElem? e))
  | c :: cs, [], h, j => by
    have h := List.all_eq_true.mp h
    show (c :: cs).getD j 0 ≤ 0
    rw [List.getD_eq_getElem?_getD]
    cases e : (c :: cs)[j]? with
    | none => exact Int.le_refl _
    | some x => exact of_decide_eq_true (h x (List.mem_of_getElem? e))
  | _ :: _, _ :: _, h, 0 => of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  | _ :: _, _ :: _, h, j + 1 => atMost_getD (Bool.and_eq_true_iff.mp h).2 j

theorem eraseIdx_snd : ∀ (act : List Named) (i : Nat), (act.map Prod.snd).eraseIdx i = (act.eraseIdx i).map Prod.snd
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: act, i + 1 => congrArg (a.2 :: ·) (eraseIdx_snd act i)

/-- **An exact certificate of step M54 is one here**, over the facts that stay. One with rounding isn't, since certificates with rounding can't be put into one another. -/
theorem ofDrop {d : M54Combine.Drop} {f : Named} (hw : ∀ a ∈ act, Wide n a) (hf : act[d.place]? = some f) (h : M54Combine.why? false (act.map Prod.snd) d = none) :
    0 < d.times ∧ (∀ p ∈ d.others.zip (act.eraseIdx d.place), p.2 ∈ act.eraseIdx d.place) ∧ covers n d.times f.2 (d.others.zip (act.eraseIdx d.place)) = true := by
  obtain ⟨r, hr, hm, -, ha, hk⟩ := M54Combine.why?_none.mp h
  rw [List.getElem?_map, hf] at hr
  cases hr
  rw [eraseIdx_snd] at ha hk
  have hl : ∀ p ∈ d.others.zip (act.eraseIdx d.place), p.2 ∈ act.eraseIdx d.place := fun p hp => (List.of_mem_zip hp).2
  refine ⟨hm, hl, covers_iff.mpr ⟨hw f (List.mem_of_getElem? hf), fun p hp => hw _ (List.mem_of_mem_eraseIdx (hl p hp)), fun o => ?_⟩⟩
  rw [← part_sum, ← part_scaled]
  match o with
  | none => exact of_decide_eq_true hk
  | some j => exact atMost_getD ha j

end Deletions

end Cleap.Bridge.M80Support
