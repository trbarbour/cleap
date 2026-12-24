module

public import KicsLean.Core
public theorem CleapLibraryModule.KicsLean.Lifted.runtime : True := trivial

/-!
# KicsLean.Lifted: hand-lifted functions in the fuel style (D3)

For each function `f`:

* `f.G` is the original body, lifted. It recurses structurally on its own argument,
  calls other lifted functions at the current fuel level, and hands a hole to the
  continuation `k`, which is the next fuel level (`narrow i k`).
* `f.L : Nat → …` is the fuel-indexed function. Fuel is the outer structural recursion:
  `f.L 0 = f.G … cutK` (B9: a hole still expands once, into `cut` children) and
  `f.L (n + 1) = f.G … (f.L n)`.

Every `match` has alternatives for all five extra constructors. `choice` is pull-tabbed:
the function is pushed into every alternative, keeping the choice's ID and arities (D1,
L5, G1).

**What this module promises** (step I22.3, `doc/TASK-I22.md` N3, N4). Every function is hidden. A body `f.G` has a law
for each of the data constructors, and `f.G_passes` for the other five: `Passes` says once what a lifted body does with
them. The fuel-indexed `f.L` has its two equations. The functions of `=:=` at numbers and Booleans have such laws too;
those at lists and pairs have none, since nothing is proved about them. What `=:=` means is said in `KicsLean.Equality`.
The instances of `Unify` only name hidden functions.
-/

public section

namespace KicsLean

open NonDet (cut)

/-- What a lifted body does with the five constructors that lifting adds: `choice` is pull-tabbed (D1, L5), a guard
stays in front, `fail` and `cut` stay, and a hole becomes `hole i`, which narrows it at the next fuel level. -/
structure Passes {α β : Type} [NonDet α] [NonDet β] (f : α → β) (hole : ID → β) : Prop where
  choice : ∀ i ars alts, f (NonDet.choice i ars alts) = NonDet.choice i ars fun q => f (alts q)
  fail : f NonDet.fail = NonDet.fail
  hole : ∀ i, f (NonDet.hole i) = hole i
  guard : ∀ g c x, f (NonDet.guard g c x) = NonDet.guard g c (f x)
  cut : f NonDet.cut = NonDet.cut

/-! ## `not` (smallest case) -/

/-- Lifted body of `not`. -/
def not.G (k : Bool.L → Bool.L) : Bool.L → Bool.L
  | .false => .true
  | .true => .false
  | .choice i ars alts => .choice i ars (fun q => not.G k (alts q))
  | .fail => .fail
  | .hole i => Bool.L.narrow i k
  | .guard g c x => .guard g c (not.G k x)
  | .cut => .cut

/-- Lifted `not`. -/
def not.L : Nat → Bool.L → Bool.L
  | 0 => not.G cutK
  | n + 1 => not.G (not.L n)

theorem not.G_false (k : Bool.L → Bool.L) : not.G k .false = .true := by rfl
theorem not.G_true (k : Bool.L → Bool.L) : not.G k .true = .false := by rfl
theorem not.G_passes (k : Bool.L → Bool.L) : Passes (not.G k) (Bool.L.narrow · k) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl
theorem not.L_zero : not.L 0 = not.G cutK := by rfl
theorem not.L_succ (n : Nat) : not.L (n + 1) = not.G (not.L n) := by rfl

/-! ## `add` (basic narrowing; recursion on the first argument) -/

/-- Lifted body of `add · y`. -/
def add.G (y : N.L) (k : N.L → N.L) : N.L → N.L
  | .zero => y
  | .succ x => .succ (add.G y k x)
  | .choice i ars alts => .choice i ars (fun q => add.G y k (alts q))
  | .fail => .fail
  | .hole i => N.L.narrow i k
  | .guard g c x => .guard g c (add.G y k x)
  | .cut => .cut

/-- Lifted `add`. The continuation at level `n + 1` is `add.L n · y`. -/
def add.L : Nat → N.L → N.L → N.L
  | 0, x, y => add.G y cutK x
  | n + 1, x, y => add.G y (fun x' => add.L n x' y) x

theorem add.G_zero (y : N.L) (k : N.L → N.L) : add.G y k .zero = y := by rfl
theorem add.G_succ (y : N.L) (k : N.L → N.L) (x : N.L) : add.G y k (.succ x) = .succ (add.G y k x) := by rfl
theorem add.G_passes (y : N.L) (k : N.L → N.L) : Passes (add.G y k) (N.L.narrow · k) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl
theorem add.L_zero (x y : N.L) : add.L 0 x y = add.G y cutK x := by rfl
theorem add.L_succ (n : Nat) (x y : N.L) : add.L (n + 1) x y = add.G y (fun x' => add.L n x' y) x := by rfl

/-! ## `double` (call-time choice: `x` is shared) -/

/-- `double x = add x x`. Both occurrences are the same term, so a choice inside `x`
carries one ID and is decided once (L5). -/
def double.L (n : Nat) (x : N.L) : N.L := add.L n x x

theorem double.L_eq (n : Nat) (x : N.L) : double.L n x = add.L n x x := by rfl

/-! ## `half` (nested pattern, flattened)

`half 0 = 0`, `half 1 = 0`, `half (n + 2) = succ (half n)` is flattened into
`half (succ m) = half₂ m`, `half₂ 0 = 0`, `half₂ (succ n) = succ (half n)`.
The two bodies are mutually structural; each has its own continuation. -/

mutual
/-- Lifted body of `half`. `k₁`, `k₂` are the next levels of `half` and `half₂`. -/
def half.G (k₁ k₂ : N.L → N.L) : N.L → N.L
  | .zero => .zero
  | .succ m => half₂.G k₁ k₂ m
  | .choice i ars alts => .choice i ars (fun q => half.G k₁ k₂ (alts q))
  | .fail => .fail
  | .hole i => N.L.narrow i k₁
  | .guard g c x => .guard g c (half.G k₁ k₂ x)
  | .cut => .cut

/-- Lifted body of the auxiliary `half₂`. -/
def half₂.G (k₁ k₂ : N.L → N.L) : N.L → N.L
  | .zero => .zero
  | .succ m => .succ (half.G k₁ k₂ m)
  | .choice i ars alts =>
    .choice i ars (fun q => half₂.G k₁ k₂ (alts q))
  | .fail => .fail
  | .hole i => N.L.narrow i k₂
  | .guard g c x => .guard g c (half₂.G k₁ k₂ x)
  | .cut => .cut
end

mutual
/-- Lifted `half`. -/
def half.L : Nat → N.L → N.L
  | 0 => half.G cutK cutK
  | n + 1 => half.G (half.L n) (half₂.L n)

/-- Lifted `half₂`. -/
def half₂.L : Nat → N.L → N.L
  | 0 => half₂.G cutK cutK
  | n + 1 => half₂.G (half.L n) (half₂.L n)
end

section
variable (k₁ k₂ : N.L → N.L)
theorem half.G_zero : half.G k₁ k₂ .zero = .zero := by rfl
theorem half.G_succ (m : N.L) : half.G k₁ k₂ (.succ m) = half₂.G k₁ k₂ m := by rfl
theorem half.G_passes : Passes (half.G k₁ k₂) (N.L.narrow · k₁) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl
theorem half₂.G_zero : half₂.G k₁ k₂ .zero = .zero := by rfl
theorem half₂.G_succ (m : N.L) : half₂.G k₁ k₂ (.succ m) = .succ (half.G k₁ k₂ m) := by rfl
theorem half₂.G_passes : Passes (half₂.G k₁ k₂) (N.L.narrow · k₂) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl
end
theorem half.L_zero : half.L 0 = half.G cutK cutK := by rfl
theorem half.L_succ (n : Nat) : half.L (n + 1) = half.G (half.L n) (half₂.L n) := by rfl
theorem half₂.L_zero : half₂.L 0 = half₂.G cutK cutK := by rfl
theorem half₂.L_succ (n : Nat) : half₂.L (n + 1) = half₂.G (half.L n) (half₂.L n) := by rfl

/-! ## `isZeroSum` (a match on a non-argument scrutinee)

`isZeroSum x y = match add x y with | zero => true | succ _ => false`. The match gets its
own fuel-indexed matcher `isZeroSum.M`, structural on the scrutinee (D3). -/

/-- Lifted body of the matcher. -/
def isZeroSum.MG (k : N.L → Bool.L) : N.L → Bool.L
  | .zero => .true
  | .succ _ => .false
  | .choice i ars alts =>
    .choice i ars (fun q => isZeroSum.MG k (alts q))
  | .fail => .fail
  | .hole i => N.L.narrow i k
  | .guard g c x => .guard g c (isZeroSum.MG k x)
  | .cut => .cut

/-- The fuel-indexed matcher. -/
def isZeroSum.M : Nat → N.L → Bool.L
  | 0 => isZeroSum.MG cutK
  | n + 1 => isZeroSum.MG (isZeroSum.M n)

theorem isZeroSum.MG_zero (k : N.L → Bool.L) : isZeroSum.MG k .zero = .true := by rfl
theorem isZeroSum.MG_succ (k : N.L → Bool.L) (x : N.L) : isZeroSum.MG k (.succ x) = .false := by rfl
theorem isZeroSum.MG_passes (k : N.L → Bool.L) : Passes (isZeroSum.MG k) (N.L.narrow · k) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl
theorem isZeroSum.M_zero : isZeroSum.M 0 = isZeroSum.MG cutK := by rfl
theorem isZeroSum.M_succ (n : Nat) : isZeroSum.M (n + 1) = isZeroSum.MG (isZeroSum.M n) := by rfl

/-- Lifted `isZeroSum`: the scrutinee is computed at the current level. -/
def isZeroSum.L (n : Nat) (x y : N.L) : Bool.L := isZeroSum.M n (add.L n x y)

theorem isZeroSum.L_eq (n : Nat) (x y : N.L) : isZeroSum.L n x y = isZeroSum.M n (add.L n x y) := by rfl

/-! ## `ensure` (`b &> x`, the guard used by the test programs)

`ensure b x` is `x` when `b` is `true` and fails when `b` is `false`. Combined with `=:=`
it writes `guard (a =:= b); x`. -/

/-- Lifted body of `ensure · x`. -/
def ensure.G {α : Type} [NonDet α] (x : α) (k : Bool.L → α) : Bool.L → α
  | .false => NonDet.fail
  | .true => x
  | .choice i ars alts =>
    NonDet.choice i ars (fun q => ensure.G x k (alts q))
  | .fail => NonDet.fail
  | .hole i => Bool.L.narrow i k
  | .guard g c b => NonDet.guard g c (ensure.G x k b)
  | .cut => NonDet.cut

/-- Lifted `ensure`. -/
def ensure.L {α : Type} [NonDet α] : Nat → Bool.L → α → α
  | 0, b, x => ensure.G x cutK b
  | n + 1, b, x => ensure.G x (fun b' => ensure.L n b' x) b

section
variable {α : Type} [NonDet α] (x : α) (k : Bool.L → α)
theorem ensure.G_false : ensure.G x k .false = NonDet.fail := by rfl
theorem ensure.G_true : ensure.G x k .true = x := by rfl
theorem ensure.G_passes : Passes (ensure.G x k) (Bool.L.narrow · k) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl
theorem ensure.L_zero (b : Bool.L) : ensure.L 0 b x = ensure.G x cutK b := by rfl
theorem ensure.L_succ (n : Nat) (b : Bool.L) : ensure.L (n + 1) b x = ensure.G x (fun b' => ensure.L n b' x) b := by rfl
end

/-! ## Unification `=:=` (B6, B7, B8; C1–C3; D10)

`unifyK a b bs k` compares `a` and `b` spine-first and fails at the first mismatch of two
constructors. A hole against a constructor term binds the hole's `ctor` decision, with the
constructor's arity (C1), and, recursively, its argument holes (B4); hole against hole is
`alias`. The bindings found along one path are collected in `bs` and handed to the
continuation `k`; at the top, `unify.done` emits them as one `guard g (bind bs) true`,
where `g` is the ID taken from the call-site supply (B7). Continuations let a constructor
with several arguments (`cons`, `mk`) unify its arguments one after another, threading the
bindings, while every function stays structural on its first term argument. Choices on
either side are pull-tabbed.

Holes are bound, never expanded, so `=:=` needs no fuel at all, ground or not.

Bindings are only collected here. Whether they are consistent with the bindings made
earlier on the same path, including aliasing two decided variables (C2) and the occurs
check (C3), is decided by the search when it adds them to its decision map
(`DecisionMap.addBinds` in `Search.lean`). A cycle such as `x =:= succ x` can only be
closed by an `alias` binding, where that check runs. -/

/-- Emit the collected bindings (kept in reverse) as one guard; no guard if there are none. -/
def unify.done (g : ID) : Binds → Bool.L
  | [] => .true
  | bs => .guard g (.bind bs.reverse) .true

theorem unify.done_nil (g : ID) : unify.done g [] = .true := by rfl
theorem unify.done_cons (g : ID) (b : ID × Decision) (bs : Binds) :
    unify.done g (b :: bs) = .guard g (.bind (b :: bs).reverse) .true := by rfl

/-- The continuation of a unification: it receives the bindings collected so far. -/
abbrev UnifyK := Binds → Bool.L

/-- Unification at a lifted type, in continuation-passing style. -/
class Unify (α : Type) where
  /-- `bindK i b bs k`: bind the hole `i` to the term `b`. -/
  bindK : ID → α → Binds → UnifyK → Bool.L
  /-- `unifyK a b bs k`: unify `a` with `b`. -/
  unifyK : α → α → Binds → UnifyK → Bool.L

/-- `a =:= b`, with the guard ID taken from the supply `s` (B7). -/
def unify {α : Type} [Unify α] (s : Supply) (a b : α) : Bool.L :=
  Unify.unifyK a b [] (unify.done s.id)

theorem unify_eq {α : Type} [Unify α] (s : Supply) (a b : α) :
    unify s a b = Unify.unifyK a b [] (unify.done s.id) := by rfl

namespace N.L

/-- Bind the hole `i` to the term `b`. -/
def bindK (i : ID) : N.L → Binds → UnifyK → Bool.L
  | .zero, bs, k => k ((i, .ctor 0 0) :: bs)
  | .succ b, bs, k => bindK (i.child 0) b ((i, .ctor 1 1) :: bs) k
  | .hole j, bs, k => if i = j then k bs else k ((i, .alias j) :: bs)
  | .choice j ars alts, bs, k =>
    .choice j ars (fun q => bindK i (alts q) bs k)
  | .fail, _, _ => .fail
  | .guard g c x, bs, k => .guard g c (bindK i x bs k)
  | .cut, _, _ => .cut

/-- Unify `zero` with `b`. -/
def unifyZero : N.L → Binds → UnifyK → Bool.L
  | .zero, bs, k => k bs
  | .succ _, _, _ => .fail
  | .hole j, bs, k => k ((j, .ctor 0 0) :: bs)
  | .choice j ars alts, bs, k =>
    .choice j ars (fun q => unifyZero (alts q) bs k)
  | .fail, _, _ => .fail
  | .guard g c x, bs, k => .guard g c (unifyZero x bs k)
  | .cut, _, _ => .cut

/-- Unify `succ a` with `b`; `rec` unifies `a` with a term. -/
def unifySucc (rec : N.L → Binds → UnifyK → Bool.L) (a : N.L) :
    N.L → Binds → UnifyK → Bool.L
  | .zero, _, _ => .fail
  | .succ b, bs, k => rec b bs k
  | .hole j, bs, k => bindK j (.succ a) bs k
  | .choice j ars alts, bs, k =>
    .choice j ars (fun q => unifySucc rec a (alts q) bs k)
  | .fail, _, _ => .fail
  | .guard g c x, bs, k => .guard g c (unifySucc rec a x bs k)
  | .cut, _, _ => .cut

/-- Unification: structural on `a`, then on `b`. -/
def unifyK : N.L → N.L → Binds → UnifyK → Bool.L
  | .zero, b, bs, k => unifyZero b bs k
  | .succ a, b, bs, k => unifySucc (unifyK a) a b bs k
  | .hole i, b, bs, k => bindK i b bs k
  | .choice i ars alts, b, bs, k =>
    .choice i ars (fun q => unifyK (alts q) b bs k)
  | .fail, _, _, _ => .fail
  | .guard g c a, b, bs, k => .guard g c (unifyK a b bs k)
  | .cut, _, _, _ => .cut

section
variable (bs : Binds) (k : UnifyK)
theorem bindK_zero (i : ID) : bindK i .zero bs k = k ((i, .ctor 0 0) :: bs) := by rfl
theorem bindK_succ (i : ID) (b : N.L) : bindK i (.succ b) bs k = bindK (i.child 0) b ((i, .ctor 1 1) :: bs) k := by rfl
theorem bindK_passes (i : ID) :
    Passes (fun b => bindK i b bs k) (fun j => if i = j then k bs else k ((i, .alias j) :: bs)) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl

theorem unifyZero_zero : unifyZero .zero bs k = k bs := by rfl
theorem unifyZero_succ (b : N.L) : unifyZero (.succ b) bs k = .fail := by rfl
theorem unifyZero_passes : Passes (fun b => unifyZero b bs k) (fun j => k ((j, .ctor 0 0) :: bs)) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl

theorem unifySucc_zero (rec : N.L → Binds → UnifyK → Bool.L) (a : N.L) :
    unifySucc rec a .zero bs k = .fail := by rfl
theorem unifySucc_succ (rec : N.L → Binds → UnifyK → Bool.L) (a b : N.L) :
    unifySucc rec a (.succ b) bs k = rec b bs k := by rfl
theorem unifySucc_passes (rec : N.L → Binds → UnifyK → Bool.L) (a : N.L) :
    Passes (fun b => unifySucc rec a b bs k) (fun j => bindK j (.succ a) bs k) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl

theorem unifyK_zero (b : N.L) : unifyK .zero b bs k = unifyZero b bs k := by rfl
theorem unifyK_succ (a b : N.L) : unifyK (.succ a) b bs k = unifySucc (unifyK a) a b bs k := by rfl
theorem unifyK_passes (b : N.L) : Passes (fun a => unifyK a b bs k) (fun i => bindK i b bs k) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl
end

end N.L

instance : Unify N.L := ⟨N.L.bindK, N.L.unifyK⟩

namespace Bool.L

/-- Bind the hole `i` to the term `b`. -/
def bindK (i : ID) : Bool.L → Binds → UnifyK → Bool.L
  | .false, bs, k => k ((i, .ctor 0 0) :: bs)
  | .true, bs, k => k ((i, .ctor 1 0) :: bs)
  | .hole j, bs, k => if i = j then k bs else k ((i, .alias j) :: bs)
  | .choice j ars alts, bs, k =>
    .choice j ars (fun q => bindK i (alts q) bs k)
  | .fail, _, _ => .fail
  | .guard g c x, bs, k => .guard g c (bindK i x bs k)
  | .cut, _, _ => .cut

/-- Unify the constant with constructor index `c` (`false` = 0, `true` = 1) with `b`. -/
def unifyConst (c : Nat) : Bool.L → Binds → UnifyK → Bool.L
  | .false, bs, k => if c = 0 then k bs else .fail
  | .true, bs, k => if c = 1 then k bs else .fail
  | .hole j, bs, k => k ((j, .ctor c 0) :: bs)
  | .choice j ars alts, bs, k =>
    .choice j ars (fun q => unifyConst c (alts q) bs k)
  | .fail, _, _ => .fail
  | .guard g d x, bs, k => .guard g d (unifyConst c x bs k)
  | .cut, _, _ => .cut

/-- Unification. -/
def unifyK : Bool.L → Bool.L → Binds → UnifyK → Bool.L
  | .false, b, bs, k => unifyConst 0 b bs k
  | .true, b, bs, k => unifyConst 1 b bs k
  | .hole i, b, bs, k => bindK i b bs k
  | .choice i ars alts, b, bs, k =>
    .choice i ars (fun q => unifyK (alts q) b bs k)
  | .fail, _, _, _ => .fail
  | .guard g c a, b, bs, k => .guard g c (unifyK a b bs k)
  | .cut, _, _, _ => .cut

section
variable (bs : Binds) (k : UnifyK)
theorem bindK_false (i : ID) : bindK i .false bs k = k ((i, .ctor 0 0) :: bs) := by rfl
theorem bindK_true (i : ID) : bindK i .true bs k = k ((i, .ctor 1 0) :: bs) := by rfl
theorem bindK_passes (i : ID) :
    Passes (fun b => bindK i b bs k) (fun j => if i = j then k bs else k ((i, .alias j) :: bs)) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl

theorem unifyConst_false (c : Nat) : unifyConst c .false bs k = if c = 0 then k bs else .fail := by rfl
theorem unifyConst_true (c : Nat) : unifyConst c .true bs k = if c = 1 then k bs else .fail := by rfl
theorem unifyConst_passes (c : Nat) :
    Passes (fun b => unifyConst c b bs k) (fun j => k ((j, .ctor c 0) :: bs)) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl

theorem unifyK_false (b : Bool.L) : unifyK .false b bs k = unifyConst 0 b bs k := by rfl
theorem unifyK_true (b : Bool.L) : unifyK .true b bs k = unifyConst 1 b bs k := by rfl
theorem unifyK_passes (b : Bool.L) : Passes (fun a => unifyK a b bs k) (fun i => bindK i b bs k) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl
end

end Bool.L

instance : Unify Bool.L := ⟨Bool.L.bindK, Bool.L.unifyK⟩

namespace List.L

variable {α : Type} [Unify α]

/-- Bind the hole `i` to the list `b`; the head is bound by the element type. -/
def bindK (i : ID) : List.L α → Binds → UnifyK → Bool.L
  | .nil, bs, k => k ((i, .ctor 0 0) :: bs)
  | .cons h t, bs, k =>
    Unify.bindK (i.child 0) h ((i, .ctor 1 2) :: bs) (fun bs' => bindK (i.child 1) t bs' k)
  | .hole j, bs, k => if i = j then k bs else k ((i, .alias j) :: bs)
  | .choice j ars alts, bs, k =>
    .choice j ars (fun q => bindK i (alts q) bs k)
  | .fail, _, _ => .fail
  | .guard g c x, bs, k => .guard g c (bindK i x bs k)
  | .cut, _, _ => .cut

/-- Unify `nil` with `b`. -/
def unifyNil : List.L α → Binds → UnifyK → Bool.L
  | .nil, bs, k => k bs
  | .cons _ _, _, _ => .fail
  | .hole j, bs, k => k ((j, .ctor 0 0) :: bs)
  | .choice j ars alts, bs, k =>
    .choice j ars (fun q => unifyNil (alts q) bs k)
  | .fail, _, _ => .fail
  | .guard g c x, bs, k => .guard g c (unifyNil x bs k)
  | .cut, _, _ => .cut

/-- Unify `cons h t` with `b`; `rec` unifies `t` with a list. -/
def unifyCons (rec : List.L α → Binds → UnifyK → Bool.L) (h : α) (t : List.L α) :
    List.L α → Binds → UnifyK → Bool.L
  | .nil, _, _ => .fail
  | .cons h' t', bs, k => Unify.unifyK h h' bs (fun bs' => rec t' bs' k)
  | .hole j, bs, k => bindK j (.cons h t) bs k
  | .choice j ars alts, bs, k =>
    .choice j ars (fun q => unifyCons rec h t (alts q) bs k)
  | .fail, _, _ => .fail
  | .guard g c x, bs, k => .guard g c (unifyCons rec h t x bs k)
  | .cut, _, _ => .cut

/-- Unification: structural on `a`, then on `b`. -/
def unifyK : List.L α → List.L α → Binds → UnifyK → Bool.L
  | .nil, b, bs, k => unifyNil b bs k
  | .cons h t, b, bs, k => unifyCons (unifyK t) h t b bs k
  | .hole i, b, bs, k => bindK i b bs k
  | .choice i ars alts, b, bs, k =>
    .choice i ars (fun q => unifyK (alts q) b bs k)
  | .fail, _, _, _ => .fail
  | .guard g c a, b, bs, k => .guard g c (unifyK a b bs k)
  | .cut, _, _, _ => .cut

end List.L

namespace Unverified

/-- Unification on lifted lists. **No laws are proved for it** (no operand-level meaning, no
goodness, no type code safety): tests and exhibits only, so the instance is scoped to
`KicsLean.Unverified`. The surface `=:=` never reaches it (it is refused at unconnected types,
`Cleap/Meta/Lift.lean`). Proof planned with products under E1 (TRACE, R2's open obligation). -/
scoped instance {α : Type} [Unify α] : Unify (List.L α) := ⟨List.L.bindK, List.L.unifyK⟩

end Unverified

namespace Pair.L

variable {α β : Type} [Unify α] [Unify β]

/-- Bind the hole `i` to the pair `p`. -/
def bindK (i : ID) : Pair.L α β → Binds → UnifyK → Bool.L
  | .mk a b, bs, k =>
    Unify.bindK (i.child 0) a ((i, .ctor 0 2) :: bs) (fun bs' => Unify.bindK (i.child 1) b bs' k)
  | .hole j, bs, k => if i = j then k bs else k ((i, .alias j) :: bs)
  | .choice j ars alts, bs, k =>
    .choice j ars (fun q => bindK i (alts q) bs k)
  | .fail, _, _ => .fail
  | .guard g c x, bs, k => .guard g c (bindK i x bs k)
  | .cut, _, _ => .cut

/-- Unify `mk a b` with `p`. -/
def unifyMk (a : α) (b : β) : Pair.L α β → Binds → UnifyK → Bool.L
  | .mk a' b', bs, k => Unify.unifyK a a' bs (fun bs' => Unify.unifyK b b' bs' k)
  | .hole j, bs, k => bindK j (.mk a b) bs k
  | .choice j ars alts, bs, k =>
    .choice j ars (fun q => unifyMk a b (alts q) bs k)
  | .fail, _, _ => .fail
  | .guard g c x, bs, k => .guard g c (unifyMk a b x bs k)
  | .cut, _, _ => .cut

/-- Unification. -/
def unifyK : Pair.L α β → Pair.L α β → Binds → UnifyK → Bool.L
  | .mk a b, p, bs, k => unifyMk a b p bs k
  | .hole i, p, bs, k => bindK i p bs k
  | .choice i ars alts, p, bs, k =>
    .choice i ars (fun q => unifyK (alts q) p bs k)
  | .fail, _, _, _ => .fail
  | .guard g c a, p, bs, k => .guard g c (unifyK a p bs k)
  | .cut, _, _, _ => .cut

end Pair.L

namespace Unverified

/-- Unification on lifted pairs. **No laws are proved for it**: tests and exhibits only, scoped
to `KicsLean.Unverified` like the instance for lists. -/
scoped instance {α β : Type} [Unify α] [Unify β] : Unify (Pair.L α β) :=
  ⟨Pair.L.bindK, Pair.L.unifyK⟩

end Unverified

/-! ## `ignore` and `first` (L1–L3 of the step 2b tests)

`ignore _ = 1` has no pattern, so it never inspects its argument: a failure or a free
variable passed to it is never evaluated (L6). `first (x :: _) = x` has no rule for `[]`,
which therefore fails. -/

/-- Lifted `ignore`. It takes fuel only to keep the uniform shape. -/
def ignore.L {α : Type} (_n : Nat) (_x : α) : N.L := .succ .zero

theorem ignore.L_eq {α : Type} (n : Nat) (x : α) : ignore.L n x = .succ .zero := by rfl

/-- Lifted body of `first`. -/
def first.G {α : Type} [NonDet α] (k : List.L α → α) : List.L α → α
  | .nil => NonDet.fail
  | .cons h _ => h
  | .choice i ars alts =>
    NonDet.choice i ars (fun q => first.G k (alts q))
  | .fail => NonDet.fail
  | .hole i => List.L.narrow i k
  | .guard g c x => NonDet.guard g c (first.G k x)
  | .cut => NonDet.cut

/-- Lifted `first`. -/
def first.L {α : Type} [NonDet α] : Nat → List.L α → α
  | 0 => first.G cutK
  | n + 1 => first.G (first.L n)

theorem first.G_nil {α : Type} [NonDet α] (k : List.L α → α) : first.G k .nil = NonDet.fail := by rfl
theorem first.G_cons {α : Type} [NonDet α] (k : List.L α → α) (h : α) (t : List.L α) :
    first.G k (.cons h t) = h := by rfl
theorem first.G_passes {α : Type} [NonDet α] (k : List.L α → α) : Passes (first.G k) (List.L.narrow · k) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl
theorem first.L_zero {α : Type} [NonDet α] : first.L 0 = first.G (α := α) cutK := by rfl
theorem first.L_succ {α : Type} [NonDet α] (n : Nat) : first.L (n + 1) = first.G (α := α) (first.L n) := by rfl

/-! ## `isRed` (three constructors, test N1) -/

/-- Lifted body of `isRed`. -/
def isRed.G (k : Color.L → Bool.L) : Color.L → Bool.L
  | .red => .true
  | .green => .false
  | .blue => .false
  | .choice i ars alts => .choice i ars (fun q => isRed.G k (alts q))
  | .fail => .fail
  | .hole i => Color.L.narrow i k
  | .guard g c x => .guard g c (isRed.G k x)
  | .cut => .cut

/-- Lifted `isRed`. -/
def isRed.L : Nat → Color.L → Bool.L
  | 0 => isRed.G cutK
  | n + 1 => isRed.G (isRed.L n)

theorem isRed.G_red (k : Color.L → Bool.L) : isRed.G k .red = .true := by rfl
theorem isRed.G_green (k : Color.L → Bool.L) : isRed.G k .green = .false := by rfl
theorem isRed.G_blue (k : Color.L → Bool.L) : isRed.G k .blue = .false := by rfl
theorem isRed.G_passes (k : Color.L → Bool.L) : Passes (isRed.G k) (Color.L.narrow · k) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl
theorem isRed.L_zero : isRed.L 0 = isRed.G cutK := by rfl
theorem isRed.L_succ (n : Nat) : isRed.L (n + 1) = isRed.G (isRed.L n) := by rfl

/-! ## `fst` (matching a pair; one-branch narrowing, test N2) -/

/-- Lifted body of `fst`. -/
def fst.G {α β : Type} [NonDet α] [NonDet β] (k : Pair.L α β → α) : Pair.L α β → α
  | .mk a _ => a
  | .choice i ars alts => NonDet.choice i ars (fun q => fst.G k (alts q))
  | .fail => NonDet.fail
  | .hole i => Pair.L.narrow i k
  | .guard g c x => NonDet.guard g c (fst.G k x)
  | .cut => NonDet.cut

/-- Lifted `fst`. -/
def fst.L {α β : Type} [NonDet α] [NonDet β] : Nat → Pair.L α β → α
  | 0 => fst.G cutK
  | n + 1 => fst.G (fst.L n)

theorem fst.G_mk {α β : Type} [NonDet α] [NonDet β] (k : Pair.L α β → α) (a : α) (b : β) :
    fst.G k (.mk a b) = a := by rfl
theorem fst.G_passes {α β : Type} [NonDet α] [NonDet β] (k : Pair.L α β → α) :
    Passes (fst.G k) (Pair.L.narrow · k) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl
theorem fst.L_zero {α β : Type} [NonDet α] [NonDet β] : fst.L 0 = fst.G (α := α) (β := β) cutK := by rfl
theorem fst.L_succ {α β : Type} [NonDet α] [NonDet β] (n : Nat) :
    fst.L (n + 1) = fst.G (α := α) (β := β) (fst.L n) := by rfl

/-! ## `append` (polymorphic lifted type) -/

/-- Lifted body of `append · ys`. -/
def append.G {α : Type} [NonDet α] (ys : List.L α) (k : List.L α → List.L α) :
    List.L α → List.L α
  | .nil => ys
  | .cons h t => .cons h (append.G ys k t)
  | .choice i ars alts => .choice i ars (fun q => append.G ys k (alts q))
  | .fail => .fail
  | .hole i => List.L.narrow i k
  | .guard g c x => .guard g c (append.G ys k x)
  | .cut => .cut

/-- Lifted `append`. -/
def append.L {α : Type} [NonDet α] : Nat → List.L α → List.L α → List.L α
  | 0, xs, ys => append.G ys cutK xs
  | n + 1, xs, ys => append.G ys (fun xs' => append.L n xs' ys) xs

section
variable {α : Type} [NonDet α] (ys : List.L α) (k : List.L α → List.L α)
theorem append.G_nil : append.G ys k .nil = ys := by rfl
theorem append.G_cons (h : α) (t : List.L α) : append.G ys k (.cons h t) = .cons h (append.G ys k t) := by rfl
theorem append.G_passes : Passes (append.G ys k) (List.L.narrow · k) where
  choice _ _ _ := by rfl
  fail := by rfl
  hole _ := by rfl
  guard _ _ _ := by rfl
  cut := by rfl
theorem append.L_zero (xs : List.L α) : append.L 0 xs ys = append.G ys cutK xs := by rfl
theorem append.L_succ (n : Nat) (xs : List.L α) :
    append.L (n + 1) xs ys = append.G ys (fun xs' => append.L n xs' ys) xs := by rfl
end

end KicsLean
