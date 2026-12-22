import Cleap.Bridge.V20Arrows

/-!
# Cleap.Bridge.V22Calls: a returned function is identified by its call (step V22.1, W1, H2)

doc/TASK-V22.md W1. Since step V19 a site handed to the function a call returns is recorded as
handed to `FnBase.ret c`, which names the callee `c`. Two calls of `c` have one name there, and may
return two functions. Here the function has the identity of the call.

* **Statically** (`Ref`): a function value in a unit's body is one of the unit's parameters, a value
  written at a structural place of the body (`made`: a lambda, an under-applied call, a choice), or
  the result of the call at a structural place (`ret`); and how many of its arrows it has consumed.
* **Dynamically** (`Val`): the place where the value was made, with the invocation of the unit it was
  made in. An invocation is the list of the calls that led to it (`Inv`), so it fixes the
  environment. `eval` computes the value a reference denotes. A call's own place enters a value's
  identity only when the callee makes the value: a callee that returns its argument returns the
  argument's value, whatever call it was.

What follows is W1. Forwarding keeps the argument's identity (`eval_forward`); two calls that return
one argument return one function (`same_argument`); two calls whose callee makes a closure return two
(`fresh_ne`); two calls return one function only if one of them was given it (`one_origin`). A
result read twice is one reference, so one value. A fresh identity for each return would refuse the
second and, at a read, break sharing.

**H2** (`inst_forward`, `inst_two_calls`): a site handed to arrow `j` of a call that forwards its
parameter `k`, `i` arrows in, instantiates by arrow `i + j` of what that call was given for `k`. Two
calls of one callee instantiate by their own arguments. The forwarding may go through a chain of
calls (`Forwards`).

The data (`Prog`) is read from the generated units by `Cleap.Bridge.V22CallRead`, which is trusted
for the reading.
-/

namespace Cleap.Bridge.V22Calls

open Cleap.Bridge.Regions (Use Summary)
open Cleap.Bridge.V20Arrows

/-! ## The data -/

/-- A structural place of a unit's body: the argument positions, bindings and binders on the way to
it, from the root. -/
abbrev Place := List Nat

/-- **A call, statically**: the unit it is written in, and its place there. -/
structure CallId where
  unit : String
  place : Place
  deriving DecidableEq, Repr

/-- An invocation of a unit: the calls that led to it, innermost first. -/
abbrev Inv := List CallId

/-- Where a function value of a unit's body comes from. -/
inductive Base where
  /-- The unit's parameter, by position. -/
  | param (k : Nat)
  /-- The value written at a place. -/
  | made (p : Place)
  /-- The result of the call at a place. -/
  | ret (p : Place)
  deriving DecidableEq, Repr

/-- A function value of a unit's body, `arrow` of its arrows consumed. -/
structure Ref where
  base : Base
  arrow : Nat
  deriving DecidableEq, Repr

/-- The value after `j` more arrows. -/
def Ref.after (r : Ref) (j : Nat) : Ref := { r with arrow := r.arrow + j }

/-- A call in a unit's body: its place, its callee, and for each argument the function value it is,
if it is one the reader names. -/
structure Site where
  place : Place
  callee : String
  args : List (Option Ref)
  deriving DecidableEq, Repr

/-- A unit: the calls in its body, and the function it returns, if it is one the reader names. -/
structure UnitD where
  sites : List Site
  result : Option Ref
  deriving DecidableEq, Repr

/-- The units, by name. -/
abbrev Prog := List (String × UnitD)

/-- The unit named `u`. -/
def Prog.unit? (P : Prog) (u : String) : Option UnitD :=
  (P.find? fun x => decide (x.1 = u)).map (·.2)

/-- The call at a place of a unit. -/
def Prog.site? (P : Prog) (u : String) (p : Place) : Option Site := do
  (← P.unit? u).sites.find? fun x => decide (x.place = p)

/-- The function a unit returns. -/
def Prog.result? (P : Prog) (u : String) : Option Ref := do (← P.unit? u).result

/-! ## The identity of a value -/

/-- Where a value was made: the first invocation's argument, or a place of a unit's body in one
invocation of it. -/
inductive Origin where
  | input (k : Nat)
  | made (inv : Inv) (unit : String) (p : Place)
  deriving DecidableEq, Repr

/-- A function value: its identity, and how many of its arrows it has consumed. -/
structure Val where
  origin : Origin
  arrow : Nat
  deriving DecidableEq, Repr

/-- The value after `j` more arrows: the same function. -/
def Val.after (v : Val) (j : Nat) : Val := { v with arrow := v.arrow + j }

theorem Val.after_after (v : Val) (i j : Nat) : (v.after i).after j = v.after (i + j) := by
  simp [Val.after, Nat.add_assoc]

/-- An invocation's arguments, those that are functions the reader names. -/
abbrev Env := List (Option Val)

/-- Argument `k`. -/
def Env.arg (ρ : Env) (k : Nat) : Option Val := (ρ[k]?).join

/-- **The value a reference denotes** in invocation `inv` of unit `u`, with arguments `ρ`. A call
invokes its callee one call further in. The fuel bounds the nesting of calls. -/
def eval (P : Prog) : Nat → Inv → String → Env → Ref → Option Val
  | _, _, _, ρ, ⟨.param k, j⟩ => (ρ.arg k).map (·.after j)
  | _, inv, u, _, ⟨.made p, j⟩ => some ⟨.made inv u p, j⟩
  | 0, _, _, _, ⟨.ret _, _⟩ => none
  | n + 1, inv, u, ρ, ⟨.ret p, j⟩ =>
    match P.site? u p with
    | none => none
    | some c =>
      match P.result? c.callee with
      | none => none
      | some r =>
        (eval P n (⟨u, p⟩ :: inv) c.callee (c.args.map fun a => a.bind (eval P n inv u ρ)) r).map
          (·.after j)

theorem eval_ret {P : Prog} {n : Nat} {inv : Inv} {u : String} {ρ : Env} {p : Place} {j : Nat}
    {c : Site} {r : Ref} (hc : P.site? u p = some c) (hr : P.result? c.callee = some r) :
    eval P (n + 1) inv u ρ ⟨.ret p, j⟩ =
      (eval P n (⟨u, p⟩ :: inv) c.callee (c.args.map fun a => a.bind (eval P n inv u ρ)) r).map
        (·.after j) := by
  simp only [eval, hc, hr]

/-- Consuming arrows is not a new function. -/
theorem eval_after (P : Prog) (n : Nat) (inv : Inv) (u : String) (ρ : Env) (r : Ref) (j : Nat) :
    eval P n inv u ρ (r.after j) = (eval P n inv u ρ r).map (·.after j) := by
  obtain ⟨b, i⟩ := r
  cases b with
  | param k => cases h : ρ.arg k <;> simp [Ref.after, eval, h, Val.after_after]
  | made p => simp [Ref.after, eval, Val.after]
  | ret p =>
    cases n with
    | zero => simp [Ref.after, eval]
    | succ n =>
      cases hc : P.site? u p with
      | none => simp [Ref.after, eval, hc]
      | some c =>
        cases hr : P.result? c.callee with
        | none => simp [Ref.after, eval, hc, hr]
        | some r => simp [Ref.after, eval_ret hc hr, Function.comp_def, Val.after_after]

/-- What argument `k` of a call is, when the caller names it. -/
theorem arg_map (l : List (Option Ref)) (f : Ref → Option Val) (k : Nat) :
    Env.arg (l.map fun a => a.bind f) k = (l[k]?).join.bind f := by
  simp only [Env.arg, List.getElem?_map]
  cases l[k]? <;> rfl

/-- **The callee `c` returns its parameter `k`, with `i` arrows consumed**: itself, or what a call
returns that was given it, through `d` calls. -/
inductive Forwards (P : Prog) : Nat → String → Nat → Nat → Prop
  | here {c : String} {k i : Nat} : P.result? c = some ⟨.param k, i⟩ → Forwards P 0 c k i
  | through {d : Nat} {c : String} {p : Place} {x : Site} {k k' i i' i₀ : Nat} :
      P.result? c = some ⟨.ret p, i'⟩ → P.site? c p = some x → Forwards P d x.callee k' i →
      (x.args[k']?).join = some ⟨.param k, i₀⟩ → Forwards P (d + 1) c k (i₀ + i + i')

/-- What a callee that forwards returns, in any invocation of it. -/
theorem eval_result {P : Prog} {d : Nat} {c : String} {k i : Nat} (h : Forwards P d c k i) :
    ∃ r, P.result? c = some r ∧ ∀ (n : Nat) (inv : Inv) (ρ : Env),
      eval P (n + d) inv c ρ r = (ρ.arg k).map (·.after i) := by
  induction h with
  | here hr =>
    refine ⟨_, hr, fun n _ _ => ?_⟩
    cases n <;> rfl
  | @through d c p x k k' i i' i₀ hr hx _ ha ih =>
    obtain ⟨r, hr', ih⟩ := ih
    refine ⟨_, hr, fun n inv ρ => ?_⟩
    rw [← Nat.add_assoc, eval_ret hx hr', ih, arg_map, ha]
    have : (some (⟨.param k, i₀⟩ : Ref)).bind (eval P (n + d) inv c ρ) =
        (ρ.arg k).map (·.after i₀) := by
      cases n + d <;> rfl
    rw [this]
    cases ρ.arg k <;> simp [Val.after_after]

/-- **Forwarding keeps the argument's identity (W1).** The call at `p`, of a callee that returns its
parameter `k`, denotes what the call was given for `k`. -/
theorem eval_forward {P : Prog} {d n : Nat} {inv : Inv} {u : String} {ρ : Env} {p : Place}
    {x : Site} {k i j : Nat} (hx : P.site? u p = some x) (h : Forwards P d x.callee k i) :
    eval P (n + d + 1) inv u ρ ⟨.ret p, j⟩ =
      ((x.args[k]?).join.bind (eval P (n + d) inv u ρ)).map (·.after (i + j)) := by
  obtain ⟨r, hr, ih⟩ := eval_result h
  rw [eval_ret hx hr, ih, arg_map]
  cases (x.args[k]?).join.bind (eval P (n + d) inv u ρ) <;> simp [Val.after_after]

/-- **Two calls that return one argument return one function.** -/
theorem same_argument {P : Prog} {d n : Nat} {inv : Inv} {u : String} {ρ : Env} {p q : Place}
    {x y : Site} {k i j : Nat} (hx : P.site? u p = some x) (hy : P.site? u q = some y)
    (h : Forwards P d x.callee k i) (h' : Forwards P d y.callee k i)
    (ha : (x.args[k]?).join = (y.args[k]?).join) :
    eval P (n + d + 1) inv u ρ ⟨.ret p, j⟩ = eval P (n + d + 1) inv u ρ ⟨.ret q, j⟩ := by
  rw [eval_forward hx h, eval_forward hy h', ha]

/-- **A callee that makes the function it returns makes one at each call.** -/
theorem fresh_ne {P : Prog} {n m : Nat} {inv : Inv} {u : String} {ρ : Env} {p q : Place}
    {x y : Site} {o o' : Place} {i i' j j' : Nat} {v w : Val} (hpq : p ≠ q)
    (hx : P.site? u p = some x) (hy : P.site? u q = some y)
    (h : P.result? x.callee = some ⟨.made o, i⟩) (h' : P.result? y.callee = some ⟨.made o', i'⟩)
    (hv : eval P (n + 1) inv u ρ ⟨.ret p, j⟩ = some v)
    (hw : eval P (m + 1) inv u ρ ⟨.ret q, j'⟩ = some w) : v.origin ≠ w.origin := by
  have e : ∀ {n : Nat} {inv : Inv} {u : String} {ρ : Env} {p : Place} {i : Nat},
      eval P n inv u ρ ⟨.made p, i⟩ = some ⟨.made inv u p, i⟩ := by
    intro n; cases n <;> intros <;> rfl
  rw [eval_ret hx h, e] at hv
  rw [eval_ret hy h', e] at hw
  cases hv; cases hw
  simp only [Val.after, ne_eq, Origin.made.injEq, List.cons.injEq, CallId.mk.injEq]
  exact fun c => hpq c.1.1.2

/-- A value comes from the invocation's arguments, or was made in the invocation or below it. -/
theorem eval_origin {P : Prog} : ∀ {n : Nat} {inv : Inv} {u : String} {ρ : Env} {r : Ref} {v : Val},
    eval P n inv u ρ r = some v →
    (∃ k w, ρ.arg k = some w ∧ v.origin = w.origin) ∨
      ∃ inv' u' p, v.origin = .made inv' u' p ∧ inv <:+ inv' := by
  intro n
  induction n with
  | zero =>
    intro inv u ρ r v h
    obtain ⟨b, i⟩ := r
    cases b with
    | param k =>
      simp only [eval, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact .inl ⟨k, w, hw, rfl⟩
    | made p => cases h; exact .inr ⟨_, _, _, rfl, List.suffix_refl _⟩
    | ret p => cases h
  | succ n ih =>
    intro inv u ρ r v h
    obtain ⟨b, i⟩ := r
    cases b with
    | param k =>
      simp only [eval, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact .inl ⟨k, w, hw, rfl⟩
    | made p => cases h; exact .inr ⟨_, _, _, rfl, List.suffix_refl _⟩
    | ret p =>
      cases hx : P.site? u p with
      | none => simp [eval, hx] at h
      | some x =>
        cases hr : P.result? x.callee with
        | none => simp [eval, hx, hr] at h
        | some r =>
          rw [eval_ret hx hr, Option.map_eq_some_iff] at h
          obtain ⟨w, hw, rfl⟩ := h
          rcases ih hw with ⟨k, w', hk, e⟩ | ⟨inv', u', q, e, hs⟩
          · rw [arg_map] at hk
            cases ha : (x.args[k]?).join with
            | none => rw [ha] at hk; cases hk
            | some a =>
              rw [ha] at hk
              rcases ih hk with ⟨k', w'', h', e'⟩ | ⟨inv', u', q, e', hs⟩
              · exact .inl ⟨k', w'', h', e.trans e'⟩
              · exact .inr ⟨_, _, _, e.trans e', hs⟩
          · exact .inr ⟨_, _, _, e, (List.suffix_cons _ _).trans hs⟩

/-- The function value `v` is one that the call `x`, in invocation `inv` of `u`, was given. -/
def Given (P : Prog) (n : Nat) (inv : Inv) (u : String) (ρ : Env) (x : Site) (o : Origin) : Prop :=
  ∃ (k : Nat) (a : Ref) (w : Val), (x.args[k]?).join = some a ∧ eval P n inv u ρ a = some w ∧ w.origin = o

/-- What a call returns was given to it, or was made below it. -/
theorem ret_origin {P : Prog} {n : Nat} {inv : Inv} {u : String} {ρ : Env} {p : Place} {x : Site}
    {j : Nat} {v : Val} (hx : P.site? u p = some x)
    (h : eval P (n + 1) inv u ρ ⟨.ret p, j⟩ = some v) :
    Given P n inv u ρ x v.origin ∨
      ∃ inv' u' q, v.origin = .made inv' u' q ∧ (⟨u, p⟩ :: inv) <:+ inv' := by
  cases hr : P.result? x.callee with
  | none => simp [eval, hx, hr] at h
  | some r =>
    rw [eval_ret hx hr, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    rcases eval_origin hw with ⟨k, w', hk, e⟩ | h
    · rw [arg_map] at hk
      cases ha : (x.args[k]?).join with
      | none => rw [ha] at hk; cases hk
      | some a => rw [ha] at hk; exact .inl ⟨k, a, w', ha, hk, e.symm⟩
    · exact .inr h

/-- **Two calls return one function only if one of them was given it.** The converse of
`same_argument`: no two calls are taken for one. -/
theorem one_origin {P : Prog} {n m : Nat} {inv : Inv} {u : String} {ρ : Env} {p q : Place}
    {x y : Site} {j j' : Nat} {v w : Val} (hpq : p ≠ q)
    (hx : P.site? u p = some x) (hy : P.site? u q = some y)
    (hv : eval P (n + 1) inv u ρ ⟨.ret p, j⟩ = some v)
    (hw : eval P (m + 1) inv u ρ ⟨.ret q, j'⟩ = some w) (e : v.origin = w.origin) :
    Given P n inv u ρ x v.origin ∨ Given P m inv u ρ y v.origin := by
  rcases ret_origin hx hv with h | ⟨i₁, u₁, q₁, e₁, s₁⟩
  · exact .inl h
  rcases ret_origin hy hw with h | ⟨i₂, u₂, q₂, e₂, s₂⟩
  · exact .inr (e ▸ h)
  rw [e₁, e₂] at e
  injection e with e
  subst e
  have := (List.suffix_of_suffix_length_le s₁ s₂ (by simp)).eq_of_length (by simp)
  simp only [List.cons.injEq, CallId.mk.injEq] at this
  exact absurd this.1.2 hpq

/-! ## H2: instantiation at a call -/

/-- The summary of a value, per remaining arrow, from the summaries of the functions made. -/
def sumOf (σ : Origin → ArrowSum) (v : Val) : ArrowSum := (σ v.origin).drop v.arrow

/-- Arrow `j` of a value, after `i` arrows. -/
theorem armOf_after (σ : Origin → ArrowSum) (v : Val) (i j : Nat) :
    armOf (sumOf σ (v.after i)) j = armOf (sumOf σ v) (i + j) := by
  simp only [sumOf, armOf_drop, Val.after, Nat.add_assoc]

/-- **A use handed to arrow `j` of the value `v`**, instantiated: `v`'s own summary at that arrow, by
step V20.3's rule. `name` is what the resolved use is called. -/
def instVal (σ : Origin → ArrowSum) (name : String) (v : Val) (j : Nat) (u : Use) :
    Except String Summary :=
  armStep [(name, sumOf σ v)] u name j

theorem instVal_after (σ : Origin → ArrowSum) (name : String) (v : Val) (i j : Nat) (u : Use) :
    (instVal σ name (v.after i) j u).toOption = (instVal σ name v (i + j) u).toOption := by
  simp only [instVal, armStep, lookupArrows_cons, armOf_after]
  cases armOf (sumOf σ v) (i + j) with
  | none => rfl
  | some cs =>
    dsimp only
    cases cs.find? (fun v => !closedKind v.kind) with
    | none => rfl
    | some _ => simp only [Except.toOption]

/-- **H2, composition through forwarding.** A site handed to arrow `j` of the call at `p`, whose
callee forwards its parameter `k` after `i` arrows (through any chain of calls), instantiates by
arrow `i + j` of what that call was given for `k`. -/
theorem inst_forward {P : Prog} {d n : Nat} {inv : Inv} {u : String} {ρ : Env} {p : Place}
    {x : Site} {k i j : Nat} {a : Ref} {v : Val} (σ : Origin → ArrowSum) (name : String) (z : Use)
    (hx : P.site? u p = some x) (h : Forwards P d x.callee k i)
    (ha : (x.args[k]?).join = some a) (hv : eval P (n + d) inv u ρ a = some v) :
    ∃ w, eval P (n + d + 1) inv u ρ ⟨.ret p, 0⟩ = some w ∧ w.origin = v.origin ∧
      (instVal σ name w j z).toOption = (instVal σ name v (i + j) z).toOption := by
  refine ⟨v.after i, ?_, rfl, instVal_after σ name v i j z⟩
  rw [eval_forward hx h, ha]
  simp only [Option.bind_some, hv, Option.map_some, Nat.add_zero]

/-- **H2 for two calls of one callee with different arguments**: each instantiates by its own. Named
by the callee, the two would have one summary. -/
theorem inst_two_calls {P : Prog} {d n : Nat} {inv : Inv} {u : String} {ρ : Env} {p q : Place}
    {x y : Site} {k i j : Nat} {a b : Ref} {v w : Val} (σ : Origin → ArrowSum) (name : String)
    (z : Use) (hx : P.site? u p = some x) (hy : P.site? u q = some y) (hc : x.callee = y.callee)
    (h : Forwards P d x.callee k i) (ha : (x.args[k]?).join = some a)
    (hb : (y.args[k]?).join = some b) (hv : eval P (n + d) inv u ρ a = some v)
    (hw : eval P (n + d) inv u ρ b = some w) :
    ∃ v' w', eval P (n + d + 1) inv u ρ ⟨.ret p, 0⟩ = some v' ∧
      eval P (n + d + 1) inv u ρ ⟨.ret q, 0⟩ = some w' ∧
      (v'.origin = w'.origin ↔ v.origin = w.origin) ∧
      (instVal σ name v' j z).toOption = (instVal σ name v (i + j) z).toOption ∧
      (instVal σ name w' j z).toOption = (instVal σ name w (i + j) z).toOption := by
  obtain ⟨v', e₁, o₁, s₁⟩ := inst_forward (j := j) σ name z hx h ha hv
  obtain ⟨w', e₂, o₂, s₂⟩ := inst_forward (j := j) σ name z hy (hc ▸ h) hb hw
  exact ⟨v', w', e₁, e₂, by rw [o₁, o₂], s₁, s₂⟩

end Cleap.Bridge.V22Calls
