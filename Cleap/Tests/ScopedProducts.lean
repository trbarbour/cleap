import KicsLean.SortedAnswers

/-!
# Cleap.Tests.ScopedProducts: products need scope (step P1.0)

doc/TASK-P1.md X1, C1–C3; Astra, doc/REVIEW-97-104.md §4; Fable's ruling for P1.

* **X1, the malformed pair (Astra).** Two pair roots aliased, a field of each decided without
  deciding the pair: every entry is `Compatible`, a coherent valuation with malformed heads
  satisfies the bindings, and no coherent well-typed valuation does. The scope it violates: the
  binding list is not `BindsScoped` (a field is mentioned with no decision on its parent), and the
  map is not well scoped.
* **C2, one root opened.** Deciding `p` as a pair first makes the bindings unsatisfiable by any
  coherent valuation (the alias forces the two first fields equal); the field of `q` is still not
  admitted, since scope does not travel through an alias. With consistent fields a coherent
  well-typed witness exists though the list is not scoped: scope is sufficient, not necessary.
* **C1, the positive control.** Both roots opened and aliased, one decision on the shared first
  field: scoped, and a coherent well-typed witness exists.
* **C3, an unused pair root.** A raw witness with a malformed pair at a root the bindings never
  read; the bindings hold under a well-formed valuation too.

The witnesses here are coherent (`Valuation.ofRoots`) and their roots are well-formed trees;
that `ofRoots` of well-formed roots is a well-typed valuation for contexts with products is X2
(`KicsLean/ScopedRepair.lean`), applied to these witnesses in `Cleap/Tests/ScopedConservation.lean`.
* **Liveness (Astra §4, X3).** A root-down repair can't keep every equality: a malformed pair's
  first child and an independent number root, both 7, are separated by any repair that replaces
  the pair by the canonical one. The child is not live (no legal head above it), so X3 states
  alias preservation for live IDs only.
-/

namespace Cleap.Tests.ScopedProducts

open KicsLean

/-- Roots `p = [0]` and `q = [1]` are pairs of numbers; root `[2]` is a number. -/
def Γ : TypingCtx := fun pth =>
  if pth = [0] ∨ pth = [1] then some (.data (.prod .nat .nat))
  else if pth = [2] then some (.data .nat) else none

def p : ID := .prog [0]
def q : ID := .prog [1]
def z : ID := .prog [2]

/-- `a` written as a numeral tree. -/
def num : Nat → GTerm
  | 0 => .app 0 []
  | n + 1 => .app 1 [num n]

/-- The map of the example: the pairs aliased, a field of each decided, neither pair decided. -/
def D : Binds := [(p, .alias q), (.arg 0 p, .ctor 0 0), (.arg 0 q, .ctor 1 1)]

/-- Malformed pair heads `app 0 []` at both roots; zero at `p₀`; `succ zero` at `q₀`. -/
def σ (i : ID) : GTerm := if i = .arg 0 q then .app 1 [.app 0 []] else .app 0 []

/-! ## X1 -/

theorem x1_compat : Compatible Γ D := compatibleB_sound (by decide)

theorem x1_coh : Coherent σ := by
  intro i t h
  by_cases hi : i = .arg 0 q
  · subst hi
    have ht : t = 0 := by simp [σ, GTerm.arity, GTerm.args] at h; omega
    subst ht
    simp [σ, GTerm.args, q]
  · simp [σ, hi, GTerm.arity, GTerm.args] at h

theorem x1_raw_sat : satB σ D = true := by decide

/-- A well-typed pair tree has the pair constructor with two fields. -/
theorem pair_shape {a b : TypeCode} {g : GTerm} (h : matchesTypeCode (.prod a b) g = true) :
    ∃ x y, g = .app 0 [x, y] := by
  match g, h with
  | .app 0 [x, y], _ => exact ⟨x, y, rfl⟩

theorem x1_no_typed (τ : Valuation) (hc : Coherent τ) (ht : WellTypedValuation Γ τ) :
    satB τ D = false := by
  cases hs : satB τ D with
  | false => rfl
  | true =>
    exfalso
    have hall := (satB_iff τ D).mp hs
    have h1 := hall (p, .alias q) (by simp [D])
    have h2 := hall (.arg 0 p, .ctor 0 0) (by simp [D])
    have h3 := hall (.arg 0 q, .ctor 1 1) (by simp [D])
    simp only [Decision.holds, decide_eq_true_eq] at h1 h2 h3
    obtain ⟨x, y, hp⟩ := pair_shape (ht p (.prod .nat .nat) (by decide))
    have e0p : τ (.arg 0 p) = x := by
      have := hc p 0 (by simp [hp, GTerm.arity, GTerm.args]); simpa [hp, GTerm.args] using this.symm
    have e0q : τ (.arg 0 q) = x := by
      have := hc q 0 (by simp [← h1, hp, GTerm.arity, GTerm.args])
      simpa [← h1, hp, GTerm.args] using this.symm
    rw [e0p] at h2; rw [e0q] at h3
    simp [GTerm.ctorIs] at h2 h3
    omega

/-- The scope `D` violates (S1): `arg 0 p` is mentioned with no decision on `p`. -/
theorem x1_not_scoped : ¬ BindsScoped [] D := by
  simp [BindsScoped, D, InScope, Scope.extend, p, q]

theorem x1_not_wellScoped : DecisionMap.wellScoped D = false := by decide

/-! ## C2: one root opened -/

/-- `p` decided as a pair first. -/
def D₂ : Binds := (p, .ctor 0 2) :: D

theorem c2_unsat (τ : Valuation) (hc : Coherent τ) : satB τ D₂ = false := by
  cases hs : satB τ D₂ with
  | false => rfl
  | true =>
    exfalso
    have hall := (satB_iff τ D₂).mp hs
    have h0 := hall (p, .ctor 0 2) (by simp [D₂])
    have h1 := hall (p, .alias q) (by simp [D₂, D])
    have h2 := hall (.arg 0 p, .ctor 0 0) (by simp [D₂, D])
    have h3 := hall (.arg 0 q, .ctor 1 1) (by simp [D₂, D])
    simp only [Decision.holds, decide_eq_true_eq] at h0 h1 h2 h3
    have ha : 0 < (τ p).arity := by simp [GTerm.ctorIs] at h0; omega
    have hq : 0 < (τ q).arity := by rw [← h1]; exact ha
    have e1 : (τ p).args[0]? = some (τ (.arg 0 p)) := by
      rw [List.getElem?_eq_getElem ha, hc p 0 ha]
    have e2 : (τ q).args[0]? = some (τ (.arg 0 q)) := by
      rw [List.getElem?_eq_getElem hq, hc q 0 hq]
    rw [h1, e2] at e1
    injection e1 with e
    rw [e] at h3
    simp [GTerm.ctorIs] at h2 h3
    omega

theorem c2_not_scoped : ¬ BindsScoped [] D₂ := by
  simp [BindsScoped, D₂, D, InScope, Scope.extend, p, q]

/-- Consistent fields: both first fields zero. -/
def D₂c : Binds := [(p, .ctor 0 2), (p, .alias q), (.arg 0 p, .ctor 0 0), (.arg 0 q, .ctor 0 0)]

theorem c2c_not_scoped : ¬ BindsScoped [] D₂c := by
  simp [BindsScoped, D₂c, InScope, Scope.extend, p, q]

/-- The well-typed witness: both pairs `(0, 0)`, everything else at its type code's witness. -/
def τc : Valuation := Valuation.ofRoots fun pth =>
  if pth = [0] ∨ pth = [1] then .app 0 [.app 0 [], .app 0 []] else .app 0 []

theorem c2c_sat : satB τc D₂c = true := by decide

theorem c2c_coherent : Coherent τc := Valuation.ofRoots_coherent _

/-! ## C1: the positive control -/

/-- Both roots opened, aliased, one decision on the shared first field. -/
def D₁ : Binds := [(p, .ctor 0 2), (q, .ctor 0 2), (p, .alias q), (.arg 0 p, .ctor 1 1)]

theorem c1_scoped : BindsScoped [] D₁ := by
  simp [BindsScoped, D₁, InScope, Scope.extend, p, q]

def τ₁ : Valuation := Valuation.ofRoots fun pth =>
  if pth = [0] ∨ pth = [1] then .app 0 [num 1, num 0] else .app 0 []

theorem c1_sat : satB τ₁ D₁ = true := by decide

theorem c1_coherent : Coherent τ₁ := Valuation.ofRoots_coherent _

/-! ## C3: an unused pair root -/

/-- Only the number root is read. -/
def D₃ : Binds := [(z, .ctor 1 1)]

/-- A malformed pair at `p`, which the bindings never read. -/
def σ₃ : Valuation := Valuation.ofRoots fun pth =>
  if pth = [2] then num 1 else .app 5 []

theorem c3_raw_sat : satB σ₃ D₃ = true := by decide

theorem c3_not_typed : ¬ matchesTypeCode (.prod .nat .nat) (σ₃ p) = true := by decide

def τ₃ : Valuation := Valuation.ofRoots fun pth =>
  if pth = [2] then num 1 else if pth = [0] ∨ pth = [1] then .app 0 [num 0, num 0] else .app 0 []

theorem c3_typed_sat : satB τ₃ D₃ = true := by decide

theorem c3_coherent : Coherent τ₃ := Valuation.ofRoots_coherent _

/-! ## Liveness: what a root-down repair can't keep -/

/-- A malformed pair at `p`, whose first child and the number root `z` are both 7. -/
def σL (i : ID) : GTerm := if i = .arg 0 p ∨ i = z then num 7 else .app 0 []

/-- Any repair that replaces the malformed pair by the canonical `(0, 0)` and reads the children
off it gives `arg 0 p` zero and keeps 7 at `z`: the equality is lost. -/
def σLrep : Valuation := Valuation.ofRoots fun pth =>
  if pth = [0] then (TypeCode.prod .nat .nat).witness else σL (.prog pth)

theorem live_equal : σL (.arg 0 p) = σL z := by decide

theorem live_lost : σLrep (.arg 0 p) ≠ σLrep z := by decide

/-- The child is not live: its parent has no legal head (`app 0 []` with no fields). -/
theorem live_dead : ¬ (0 < (σL p).arity) := by decide

/-! ## Axioms -/

/-- info: 'Cleap.Tests.ScopedProducts.x1_compat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms x1_compat
/-- info: 'Cleap.Tests.ScopedProducts.x1_coh' depends on axioms: [propext] -/
#guard_msgs in #print axioms x1_coh
/-- info: 'Cleap.Tests.ScopedProducts.x1_raw_sat' does not depend on any axioms -/
#guard_msgs in #print axioms x1_raw_sat
/-- info: 'Cleap.Tests.ScopedProducts.x1_no_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms x1_no_typed
/-- info: 'Cleap.Tests.ScopedProducts.x1_not_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms x1_not_scoped
/-- info: 'Cleap.Tests.ScopedProducts.x1_not_wellScoped' does not depend on any axioms -/
#guard_msgs in #print axioms x1_not_wellScoped
/-- info: 'Cleap.Tests.ScopedProducts.c2_unsat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms c2_unsat
/-- info: 'Cleap.Tests.ScopedProducts.c2_not_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms c2_not_scoped
/-- info: 'Cleap.Tests.ScopedProducts.c2c_not_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms c2c_not_scoped
/-- info: 'Cleap.Tests.ScopedProducts.c2c_sat' does not depend on any axioms -/
#guard_msgs in #print axioms c2c_sat
/-- info: 'Cleap.Tests.ScopedProducts.c1_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms c1_scoped
/-- info: 'Cleap.Tests.ScopedProducts.c1_sat' does not depend on any axioms -/
#guard_msgs in #print axioms c1_sat
/-- info: 'Cleap.Tests.ScopedProducts.c3_raw_sat' does not depend on any axioms -/
#guard_msgs in #print axioms c3_raw_sat
/-- info: 'Cleap.Tests.ScopedProducts.c3_not_typed' does not depend on any axioms -/
#guard_msgs in #print axioms c3_not_typed
/-- info: 'Cleap.Tests.ScopedProducts.c3_typed_sat' does not depend on any axioms -/
#guard_msgs in #print axioms c3_typed_sat
/-- info: 'Cleap.Tests.ScopedProducts.live_lost' does not depend on any axioms -/
#guard_msgs in #print axioms live_lost
/-- info: 'Cleap.Tests.ScopedProducts.live_dead' does not depend on any axioms -/
#guard_msgs in #print axioms live_dead

end Cleap.Tests.ScopedProducts
