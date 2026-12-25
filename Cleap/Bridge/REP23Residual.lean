import Cleap.Source.Unknowns
import Cleap.Source.PairObs
import Cleap.Bridge.PairSource
library_module bridge

/-!
# Step REP23: which continuations distinguish residual pairs

doc/TASK-LEAN-AFTER-554.md, REP23. A **residual pair** is a pair of bits whose fields may still read unknowns, under a
condition on those unknowns: `let x := free; …; c &> (e₁, e₂)`. The source language `Cleap.Source` already expresses
this, so no new answer type is defined: `Residual n` only names the three terms, and `Residual.prog` is the closed
source program. Both fields are read under one environment, the environment of the condition.

The theorems of the first two sections hold for **every** closed source program of the type "pair of bits", with any
unknowns, choices, failure or recursion in it.

* `Joint e x y`: the joint relation, the pairs of bits that `e` observes.
* `refine t e` is `let p := e; (field p =:= b) &> p`. It keeps the relation and cuts it down to the test
  (`rel_refine`); repeated refinements add up, in any order (`rel_refines`, `refines_append`, `refines_congr`).
* `rel_iff_tests`: two programs have the same relation exactly when, after every list of field tests, both or neither
  still have an answer. Two tests, one for each field, are enough (`rel_iff_two`).
* `every_client_iff`: if every incomplete result of a program extends to an answer (`Whole`), the relation decides every
  source client `let p := e; t`, also one that reads one field only. `Whole` can't be dropped
  (`Cleap/Tests/REP23Separate.lean`).

The clients here are source terms. Nothing is claimed about a Lean function that is given the residual pair itself: it
could look at a hidden unknown or count the valuations, and the tests show that both tell more than the relation.
-/

namespace Cleap.Bridge.REP23

open Cleap.Source
open Cleap.Source.Examples (v0)

/-! ## The joint relation and the visible tests -/

/-- The type of a pair of bits. -/
abbrev Bits : Ty := .pair .bit .bit

/-- The value of a bit. -/
def bitV : Bool → Val .bit
  | false => .zero
  | true => .one

/-- The term of a bit. -/
def lit {Γ : Ctx} : Bool → Tm Γ .bit
  | false => .zero
  | true => .one

theorem total_bitV : (b : Bool) → Total (bitV b)
  | false => .zero
  | true => .one

theorem bitV_inj : {b c : Bool} → bitV b = bitV c → b = c
  | false, false, _ => rfl
  | true, true, _ => rfl

theorem total_bit {v : Val .bit} (h : Total v) : ∃ b, v = bitV b := by
  rcases Total.bit_iff.mp h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem total_bits {v : Val Bits} (h : Total v) : ∃ x y, v = .pair (bitV x) (bitV y) := by
  cases h with
  | pair h₁ h₂ =>
    obtain ⟨x, rfl⟩ := total_bit h₁
    obtain ⟨y, rfl⟩ := total_bit h₂
    exact ⟨x, y, rfl⟩

theorem lit_iff {Γ : Ctx} {ρ : Env Γ} {b : Bool} {v : Val .bit} : Derives ρ (lit b) v ↔ v ⊑ bitV b := by
  cases b
  · exact Derives.zero_iff
  · exact Derives.one_iff

/-- **The joint relation** of a closed program: the pairs of bits it observes. One derivation gives both fields. -/
def Joint (e : Tm [] Bits) (x y : Bool) : Prop := Obs e (.pair (bitV x) (bitV y))

/-- Two programs have the same joint relation. -/
def SameRel (e e' : Tm [] Bits) : Prop := ∀ x y, Joint e x y ↔ Joint e' x y

/-- The program has an answer. -/
def HasAnswer (e : Tm [] Bits) : Prop := ∃ v, Obs e v

theorem hasAnswer_iff {e : Tm [] Bits} : HasAnswer e ↔ ∃ x y, Joint e x y := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨x, y, rfl⟩ := total_bits hv.1
    exact ⟨x, y, hv⟩
  · rintro ⟨x, y, h⟩
    exact ⟨_, h⟩

/-- The relation says everything about the observations. -/
theorem sameRel_iff_obs {e e' : Tm [] Bits} : SameRel e e' ↔ ∀ v, Obs e v ↔ Obs e' v := by
  constructor
  · intro h v
    constructor
    · intro hv
      obtain ⟨x, y, rfl⟩ := total_bits hv.1
      exact (h x y).mp hv
    · intro hv
      obtain ⟨x, y, rfl⟩ := total_bits hv.1
      exact (h x y).mpr hv
  · intro h x y
    exact h _

/-- **A visible test**: one field has the given value. -/
inductive Test where
  | fst (b : Bool)
  | snd (b : Bool)
  deriving DecidableEq, Repr

/-- The test holds of a pair of bits. -/
def Test.Holds : Test → Bool → Bool → Prop
  | .fst b, x, _ => x = b
  | .snd b, _, y => y = b

/-- The test as a condition on a variable of the pair type: `field p =:= b`. -/
def Test.cond {Γ : Ctx} (p : Var Γ Bits) : Test → Tm Γ .bit
  | .fst b => .eq (.fst (.var p)) (lit b)
  | .snd b => .eq (.snd (.var p)) (lit b)

/-- **Refinement by one test**: `let p := e; (field p =:= b) &> p`. The pair is bound once, so the test and the result
speak about the same unknowns. -/
def refine (t : Test) (e : Tm [] Bits) : Tm [] Bits := .let_ e (.guard (t.cond .here) (.var .here))

/-- **Repeated refinement**, the head of the list first. -/
def refines : List Test → Tm [] Bits → Tm [] Bits
  | [], e => e
  | t :: ts, e => refines ts (refine t e)

/-- All tests in one step, on one binding: `let p := e; t₁ &> … &> p`. -/
def guards : List Test → Tm [Bits] Bits
  | [] => v0
  | t :: ts => .guard (t.cond .here) (guards ts)

/-! ## What a refinement keeps -/

theorem eq_lit {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .bit} {b : Bool} :
    Derives ρ (.eq e (lit b)) .one ↔ Derives ρ e (bitV b) := by
  rw [Derives.eq_one_iff]
  constructor
  · rintro ⟨w, tw, h₁, h₂⟩
    exact tw.le_eq (lit_iff.mp h₂) ▸ h₁
  · intro h
    exact ⟨_, total_bitV b, h, lit_iff.mpr (Le.refl _)⟩

/-- The condition of a test holds exactly when the field **is known** and has the value. -/
theorem cond_iff {Γ : Ctx} {ρ : Env Γ} {p : Var Γ Bits} {t : Test} :
    Derives ρ (t.cond p) .one ↔ match t with
      | .fst b => Val.pair (bitV b) .bot ⊑ ρ.get p
      | .snd b => Val.pair .bot (bitV b) ⊑ ρ.get p := by
  cases t with
  | fst b =>
    refine eq_lit.trans (Derives.fst_iff.trans ?_)
    exact ⟨fun h => h.elim (fun h => absurd h (total_bitV b).ne_bot) Derives.var_iff.mp,
      fun h => .inr (Derives.var_iff.mpr h)⟩
  | snd b =>
    refine eq_lit.trans (Derives.snd_iff.trans ?_)
    exact ⟨fun h => h.elim (fun h => absurd h (total_bitV b).ne_bot) Derives.var_iff.mp,
      fun h => .inr (Derives.var_iff.mpr h)⟩

theorem bitV_le {b c : Bool} : bitV b ⊑ bitV c ↔ c = b :=
  ⟨fun h => (bitV_inj ((total_bitV b).le_eq h)).symm, fun h => h ▸ Le.refl _⟩

/-- On a known pair the condition is the test. -/
theorem cond_pair {ρ : Env []} {t : Test} {x y : Bool} :
    Derives (.cons (.pair (bitV x) (bitV y)) ρ) (t.cond .here) .one ↔ t.Holds x y := by
  rw [cond_iff]
  cases t with
  | fst b => exact ⟨fun h => by cases h with | pair h _ => exact bitV_le.mp h, fun h => .pair (bitV_le.mpr h) .bot⟩
  | snd b => exact ⟨fun h => by cases h with | pair _ h => exact bitV_le.mp h, fun h => .pair .bot (bitV_le.mpr h)⟩

theorem guards_iff {ts : List Test} {x y : Bool} {ρ : Env []} :
    Derives (.cons (.pair (bitV x) (bitV y)) ρ) (guards ts) (.pair (bitV x) (bitV y)) ↔ ∀ t ∈ ts, t.Holds x y := by
  induction ts with
  | nil => exact ⟨fun _ _ h => (by cases h), fun _ => .var (Le.refl _)⟩
  | cons t ts ih =>
    refine Derives.guard_iff.trans ?_
    rw [cond_pair, ih]
    constructor
    · rintro (h | ⟨h, hs⟩) u hu
      · cases h
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact h
        · exact hs u hu
    · intro h
      exact .inr ⟨h t List.mem_cons_self, fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

/-- What the guards let through is the pair itself. -/
theorem guards_le {ts : List Test} {u v : Val Bits} (h : Derives (.cons u .nil) (guards ts) v) : v ⊑ u := by
  induction ts with
  | nil => exact Derives.var_iff.mp h
  | cons t ts ih =>
    rcases Derives.guard_iff.mp h with rfl | ⟨-, h⟩
    · exact .bot
    · exact ih h

/-- All tests at once keep the pairs that pass each of them. -/
theorem rel_guards {ts : List Test} {e : Tm [] Bits} {x y : Bool} :
    Joint (.let_ e (guards ts)) x y ↔ Joint e x y ∧ ∀ t ∈ ts, t.Holds x y := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
    cases ht.le_eq (guards_le hb)
    exact ⟨⟨ht, hu⟩, guards_iff.mp hb⟩
  · rintro ⟨⟨ht, h⟩, hs⟩
    exact ⟨ht, .let_ h (guards_iff.mpr hs)⟩

/-- **A refinement keeps the joint relation** and cuts it down to the pairs that pass the test. -/
theorem rel_refine {t : Test} {e : Tm [] Bits} {x y : Bool} : Joint (refine t e) x y ↔ Joint e x y ∧ t.Holds x y := by
  refine (rel_guards (ts := [t])).trans (and_congr_right fun _ => ?_)
  exact ⟨fun h => h t List.mem_cons_self, fun h u hu => by cases List.mem_singleton.mp hu; exact h⟩

/-- **Repeated refinements compose**: the pairs that pass every test. -/
theorem rel_refines {ts : List Test} {e : Tm [] Bits} {x y : Bool} :
    Joint (refines ts e) x y ↔ Joint e x y ∧ ∀ t ∈ ts, t.Holds x y := by
  induction ts generalizing e with
  | nil => exact ⟨fun h => ⟨h, fun _ h => (by cases h)⟩, And.left⟩
  | cons t ts ih =>
    refine ih.trans ((and_congr_left' rel_refine).trans ?_)
    rw [and_assoc, List.forall_mem_cons]

/-- Refining by one list and then by another is refining by both, as programs. -/
theorem refines_append (ts us : List Test) (e : Tm [] Bits) : refines (ts ++ us) e = refines us (refines ts e) := by
  induction ts generalizing e with
  | nil => rfl
  | cons t ts ih => exact ih _

/-- The order of the tests and repeated tests don't matter. -/
theorem refines_congr {ts us : List Test} (h : ∀ t, t ∈ ts ↔ t ∈ us) (e : Tm [] Bits) :
    SameRel (refines ts e) (refines us e) := fun x y => by
  rw [rel_refines, rel_refines]
  exact and_congr_right fun _ => forall_congr' fun t => by rw [h t]

/-- One binding tested by all, or a new binding for each test: the same relation. -/
theorem refines_guards (ts : List Test) (e : Tm [] Bits) : SameRel (refines ts e) (.let_ e (guards ts)) :=
  fun _ _ => rel_refines.trans rel_guards.symm

/-- Refinement respects the relation. -/
theorem SameRel.refines {e e' : Tm [] Bits} (h : SameRel e e') (ts : List Test) :
    SameRel (refines ts e) (refines ts e') := fun x y => by
  rw [rel_refines, rel_refines, h x y]

/-! ## The tests decide the relation -/

/-- The two tests that leave one pair. -/
def single (x y : Bool) : List Test := [.fst x, .snd y]

theorem hasAnswer_single {e : Tm [] Bits} {x y : Bool} : HasAnswer (refines (single x y) e) ↔ Joint e x y := by
  rw [hasAnswer_iff]
  constructor
  · rintro ⟨x', y', h⟩
    obtain ⟨h, hs⟩ := rel_refines.mp h
    have hx : x' = x := hs (.fst x) List.mem_cons_self
    have hy : y' = y := hs (.snd y) (List.mem_cons_of_mem _ List.mem_cons_self)
    exact hx ▸ hy ▸ h
  · intro h
    refine ⟨x, y, rel_refines.mpr ⟨h, fun t ht => ?_⟩⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact rfl
    · cases List.mem_singleton.mp ht
      exact rfl

/-- One test for each field is enough. -/
theorem rel_iff_two {e e' : Tm [] Bits} :
    SameRel e e' ↔ ∀ x y, HasAnswer (refines (single x y) e) ↔ HasAnswer (refines (single x y) e') :=
  forall_congr' fun _ => forall_congr' fun _ => by rw [hasAnswer_single, hasAnswer_single]

/-- **The main theorem.** Two programs have the same joint relation exactly when after every list of visible field
tests both still have an answer or neither has. -/
theorem rel_iff_tests {e e' : Tm [] Bits} :
    SameRel e e' ↔ ∀ ts, HasAnswer (refines ts e) ↔ HasAnswer (refines ts e') := by
  constructor
  · intro h ts
    rw [hasAnswer_iff, hasAnswer_iff]
    exact exists_congr fun x => exists_congr fun y => h.refines ts x y
  · intro h
    exact rel_iff_two.mpr fun x y => h (single x y)

/-! ## Every source client -/

/-- **Every incomplete result extends to an answer.** `(zero, failed)` is not whole: it has the incomplete result
`(zero, ⊥)` and no answer. -/
def Whole (e : Tm [] Bits) : Prop := ∀ u, Derives .nil e u → u = .bot ∨ ∃ v, Obs e v ∧ u ⊑ v

/-- Two whole programs with the same relation have the same incomplete results. -/
theorem Whole.derives_iff {e e' : Tm [] Bits} (h : Whole e) (h' : Whole e') (hr : SameRel e e') (u : Val Bits) :
    Derives .nil e u ↔ Derives .nil e' u := by
  have ho := sameRel_iff_obs.mp hr
  constructor
  · intro hu
    rcases h u hu with rfl | ⟨v, hv, hl⟩
    · exact .bot
    · exact ((ho v).mp hv).2.mono hl
  · intro hu
    rcases h' u hu with rfl | ⟨v, hv, hl⟩
    · exact .bot
    · exact ((ho v).mpr hv).2.mono hl

/-- **The relation decides every source client** `let p := e; t` of whole programs. The client may read one field, read
twice, choose, guess unknowns of its own and recur. -/
theorem every_client_iff {e e' : Tm [] Bits} (h : Whole e) (h' : Whole e') :
    SameRel e e' ↔ ∀ {a : Ty} (t : Tm [Bits] a) (v : Val a), Obs (.let_ e t) v ↔ Obs (.let_ e' t) v := by
  constructor
  · intro hr a t v
    refine and_congr_right fun _ => ?_
    rw [Derives.let_iff, Derives.let_iff]
    exact exists_congr fun u => and_congr_left' (h.derives_iff h' hr u)
  · intro hc
    have self (e : Tm [] Bits) (x y : Bool) : Joint (.let_ e (guards [])) x y ↔ Joint e x y :=
      rel_guards.trans ⟨And.left, fun h => ⟨h, fun _ h => by cases h⟩⟩
    exact fun x y => (self e x y).symm.trans ((hc _ _).trans (self e' x y))

/-- A refinement of a whole program is whole. -/
theorem Whole.refine {e : Tm [] Bits} (h : Whole e) (t : Test) : Whole (refine t e) := by
  intro u hu
  obtain ⟨w, hw, hb⟩ := Derives.let_iff.mp hu
  rcases Derives.guard_iff.mp hb with rfl | ⟨hc, hb⟩
  · exact .inl rfl
  · rcases h w hw with rfl | ⟨v, hv, hl⟩
    · exact .inl (Le.bot_iff.mp (Derives.var_iff.mp hb))
    · refine .inr ⟨v, ⟨hv.1, .let_ hv.2 (.guard ?_ (.var (Le.refl _)))⟩, Le.trans (Derives.var_iff.mp hb) hl⟩
      exact hc.env_mono (Env.Le.cons hl fun _ _ => Le.refl _)

theorem Whole.refines {e : Tm [] Bits} (h : Whole e) : (ts : List Test) → Whole (refines ts e)
  | [] => h
  | t :: ts => Whole.refines (h.refine t) ts

/-! ## Residual pairs: private unknown bits and a condition -/

/-- The context of `n` private bits. -/
def privs : Nat → Ctx
  | 0 => []
  | n + 1 => .bit :: privs n

/-- **A valuation** of `n` private bits, the innermost first. -/
def Valu : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Valu n

/-- The environment of a valuation. -/
def Valu.env : (n : Nat) → Valu n → Env (privs n)
  | 0, _ => .nil
  | n + 1, (b, σ) => .cons (bitV b) (Valu.env n σ)

/-- `let x₁ := free; …; let xₙ := free; t`. -/
def close {a : Ty} : (n : Nat) → Tm (privs n) a → Tm [] a
  | 0, t => t
  | n + 1, t => close n (.let_ .free t)

/-- **One valuation for the whole term.** An unknown that is never read may stay undefined; it is given some value here,
which changes nothing (`Derives.env_mono`). -/
theorem close_iff {a : Ty} {v : Val a} : (n : Nat) → (t : Tm (privs n) a) →
    (Derives .nil (close n t) v ↔ ∃ σ : Valu n, Derives (σ.env n) t v)
  | 0, _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  | n + 1, t => by
    refine (close_iff n (.let_ .free t)).trans ?_
    constructor
    · rintro ⟨σ, h⟩
      obtain ⟨u, -, h⟩ := Derives.let_iff.mp h
      have up (b : Bool) (hb : u ⊑ bitV b) : ∃ σ : Valu (n + 1), Derives (σ.env (n + 1)) t v :=
        ⟨(b, σ), h.env_mono (Env.Le.cons hb fun _ _ => Le.refl _)⟩
      cases u with
      | bot => exact up false .bot
      | zero => exact up false .zero
      | one => exact up true .one
    · rintro ⟨⟨b, σ⟩, h⟩
      exact ⟨σ, .let_ .free h⟩

/-- **A residual pair**: a condition and two fields over the same `n` private bits. -/
structure Residual (n : Nat) where
  cond : Tm (privs n) .bit
  fst : Tm (privs n) .bit
  snd : Tm (privs n) .bit

/-- The source program: `let x₁ := free; …; cond &> (fst, snd)`. -/
def Residual.prog {n : Nat} (r : Residual n) : Tm [] Bits := close n (.guard r.cond (.pair r.fst r.snd))

/-- **An extension**: a valuation of the private bits that satisfies the condition and gives the fields these values. -/
def Residual.Ext {n : Nat} (r : Residual n) (σ : Valu n) (x y : Bool) : Prop :=
  Derives (σ.env n) r.cond .one ∧ Derives (σ.env n) r.fst (bitV x) ∧ Derives (σ.env n) r.snd (bitV y)

/-- **The joint relation is the projection of the extensions**: the private bits are forgotten, the link between the
fields is kept. -/
theorem Residual.rel_iff {n : Nat} (r : Residual n) {x y : Bool} : Joint r.prog x y ↔ ∃ σ, r.Ext σ x y := by
  have ht : Total (Val.pair (bitV x) (bitV y)) := .pair (total_bitV x) (total_bitV y)
  refine ⟨fun h => ?_, fun h => ⟨ht, (close_iff n _).mpr ?_⟩⟩
  · obtain ⟨σ, h⟩ := (close_iff n _).mp h.2
    obtain ⟨hc, hp⟩ := Unknowns.guard_total ht h
    exact ⟨σ, hc, Derives.pair_pair_iff.mp hp⟩
  · obtain ⟨σ, hc, hp⟩ := h
    exact ⟨σ, .guard hc (Derives.pair_pair_iff.mpr hp)⟩

/-- Under every valuation that satisfies the condition each field has a value. -/
def Residual.Defined {n : Nat} (r : Residual n) : Prop :=
  ∀ σ : Valu n, Derives (σ.env n) r.cond .one →
    (∃ x, Derives (σ.env n) r.fst (bitV x)) ∧ ∃ y, Derives (σ.env n) r.snd (bitV y)

/-- An incomplete value of a bit is `⊥` or a bit, so it extends to a value of the same term. -/
theorem extend_bit {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .bit} {u : Val .bit} (hu : Derives ρ e u)
    (h : ∃ b, Derives ρ e (bitV b)) : ∃ b, Derives ρ e (bitV b) ∧ u ⊑ bitV b := by
  cases u with
  | bot => exact h.imp fun _ h => ⟨h, .bot⟩
  | zero => exact ⟨false, hu, .zero⟩
  | one => exact ⟨true, hu, .one⟩

/-- A residual pair with defined fields is whole, so `every_client_iff` applies to it. -/
theorem Residual.Defined.whole {n : Nat} {r : Residual n} (h : r.Defined) : Whole r.prog := by
  intro u hu
  obtain ⟨σ, hu⟩ := (close_iff n _).mp hu
  rcases Derives.guard_iff.mp hu with rfl | ⟨hc, hp⟩
  · exact .inl rfl
  · rcases Derives.pair_iff.mp hp with rfl | ⟨u₁, u₂, rfl, h₁, h₂⟩
    · exact .inl rfl
    · obtain ⟨x, hx, lx⟩ := extend_bit h₁ (h σ hc).1
      obtain ⟨y, hy, ly⟩ := extend_bit h₂ (h σ hc).2
      exact .inr ⟨_, r.rel_iff.mpr ⟨σ, hc, hx, hy⟩, .pair lx ly⟩

/-! ### Refinement of the condition -/

/-- The field of a test. -/
def Residual.field {n : Nat} (r : Residual n) : Test → Tm (privs n) .bit × Bool
  | .fst b => (r.fst, b)
  | .snd b => (r.snd, b)

/-- **Refinement as data**: the test is added to the condition, and the fields and the private bits stay. -/
def Residual.refine {n : Nat} (r : Residual n) (t : Test) : Residual n :=
  { r with cond := .guard r.cond (.eq (r.field t).1 (lit (r.field t).2)) }

/-- Each field has at most one value under each valuation. -/
def Residual.Fixed {n : Nat} (r : Residual n) : Prop :=
  ∀ (σ : Valu n) (b c : Bool), (Derives (σ.env n) r.fst (bitV b) → Derives (σ.env n) r.fst (bitV c) → b = c) ∧
    (Derives (σ.env n) r.snd (bitV b) → Derives (σ.env n) r.snd (bitV c) → b = c)

/-- Adding the test to the condition keeps exactly the extensions that pass it, **valuation by valuation**. The fields
must be fixed: here the test runs the text of the field again. -/
theorem Residual.ext_refine {n : Nat} {r : Residual n} (h : r.Fixed) {t : Test} {σ : Valu n} {x y : Bool} :
    (r.refine t).Ext σ x y ↔ r.Ext σ x y ∧ t.Holds x y := by
  have hc : Derives (σ.env n) (r.refine t).cond .one ↔
      Derives (σ.env n) r.cond .one ∧ Derives (σ.env n) (r.field t).1 (bitV (r.field t).2) := by
    refine Derives.guard_iff.trans ?_
    rw [eq_lit]
    exact ⟨fun h => h.elim (fun h => by cases h) id, .inr⟩
  unfold Residual.Ext
  rw [hc]
  cases t with
  | fst b =>
    constructor
    · rintro ⟨⟨h₀, hb⟩, h₁, h₂⟩
      exact ⟨⟨h₀, h₁, h₂⟩, (h σ x b).1 h₁ hb⟩
    · rintro ⟨⟨h₀, h₁, h₂⟩, rfl⟩
      exact ⟨⟨h₀, h₁⟩, h₁, h₂⟩
  | snd b =>
    constructor
    · rintro ⟨⟨h₀, hb⟩, h₁, h₂⟩
      exact ⟨⟨h₀, h₁, h₂⟩, (h σ y b).2 h₂ hb⟩
    · rintro ⟨⟨h₀, h₁, h₂⟩, rfl⟩
      exact ⟨⟨h₀, h₂⟩, h₁, h₂⟩

/-- **The two refinements agree** on residual pairs with fixed fields: in the condition, or by a client that binds the
pair. -/
theorem Residual.refine_prog {n : Nat} {r : Residual n} (h : r.Fixed) (t : Test) :
    SameRel (r.refine t).prog (REP23.refine t r.prog) := fun x y => by
  rw [rel_refine, Residual.rel_iff, Residual.rel_iff]
  constructor
  · rintro ⟨σ, hs⟩
    exact ⟨⟨σ, ((ext_refine h).mp hs).1⟩, ((ext_refine h).mp hs).2⟩
  · rintro ⟨⟨σ, hs⟩, ht⟩
    exact ⟨σ, (ext_refine h).mpr ⟨hs, ht⟩⟩

theorem Residual.Fixed.refine {n : Nat} {r : Residual n} (h : r.Fixed) (t : Test) : (r.refine t).Fixed := h

/-! ### An unused private bit -/

/-- `r'` has one private bit more than `r` and doesn't use it. -/
def Unused {n : Nat} (r : Residual n) (r' : Residual (n + 1)) : Prop :=
  ∀ (b : Bool) (σ : Valu n) (x y : Bool), r'.Ext (b, σ) x y ↔ r.Ext σ x y

/-- **An unused private bit** gives every extension twice, once for each value of the bit, and leaves the relation as it
is. -/
theorem Unused.sameRel {n : Nat} {r : Residual n} {r' : Residual (n + 1)} (h : Unused r r') :
    SameRel r'.prog r.prog := fun x y => by
  rw [Residual.rel_iff, Residual.rel_iff]
  constructor
  · rintro ⟨⟨b, σ⟩, hs⟩
    exact ⟨σ, (h b σ x y).mp hs⟩
  · rintro ⟨σ, hs⟩
    exact ⟨(false, σ), (h false σ x y).mpr hs⟩

/-- The pair `(x, y)` has two different extensions. -/
def Twice {n : Nat} (r : Residual n) (x y : Bool) : Prop := ∃ σ τ, σ ≠ τ ∧ r.Ext σ x y ∧ r.Ext τ x y

theorem Unused.twice {n : Nat} {r : Residual n} {r' : Residual (n + 1)} (h : Unused r r') {x y : Bool}
    (hr : Joint r.prog x y) : Twice r' x y := by
  obtain ⟨σ, hs⟩ := r.rel_iff.mp hr
  exact ⟨(false, σ), (true, σ), fun he => (by cases congrArg Prod.fst he), (h _ _ _ _).mpr hs, (h _ _ _ _).mpr hs⟩

/-! ## The running programs

The two pairs of the examples are answers of the running search already: `Cleap/Bridge/PairSource.lean` relates the
lifted programs, with one hole in both fields or a hole in each, to the source. So the relation here is the one that the
search computes. -/

theorem enc_bits (x y : Bool) : Faithful.enc (x, y) = Val.pair (bitV x) (bitV y) := by
  cases x <;> cases y <;> rfl

/-- **The correspondence with the running programs**: where a lifted program is related to its source program, the
answers of the search are the joint relation. -/
theorem rel_answers {α : Type} [KicsLean.Semantics α (Bool × Bool)] {Γ : KicsLean.TypingCtx} {e : Tm [] Bits}
    {P : KicsLean.Program α} (h : SourceLevel Γ e Faithful.enc P) (x y : Bool) :
    Joint e x y ↔ KicsLean.answers Γ P (x, y) := by
  rw [← h (x, y), enc_bits]
  exact Iff.rfl

/-- Two lifted programs have the same answers exactly when the source programs pass the same tests. -/
theorem answers_iff_tests {α α' : Type} [KicsLean.Semantics α (Bool × Bool)] [KicsLean.Semantics α' (Bool × Bool)]
    {Γ Γ' : KicsLean.TypingCtx} {e e' : Tm [] Bits} {P : KicsLean.Program α} {P' : KicsLean.Program α'}
    (h : SourceLevel Γ e Faithful.enc P) (h' : SourceLevel Γ' e' Faithful.enc P') :
    (∀ b, KicsLean.answers Γ P b ↔ KicsLean.answers Γ' P' b) ↔
      ∀ ts, HasAnswer (refines ts e) ↔ HasAnswer (refines ts e') := by
  rw [← rel_iff_tests]
  constructor
  · intro ha x y
    rw [rel_answers h, rel_answers h']
    exact ha _
  · rintro hr ⟨x, y⟩
    rw [← rel_answers h, ← rel_answers h']
    exact hr x y

end Cleap.Bridge.REP23
