import KicsLean.Core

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
the function is pushed into both suspended children, keeping the choice's ID (D1, L5).
-/

namespace KicsLean

open NonDet (cut)

/-! ## `not` (smallest case) -/

/-- Lifted body of `not`. -/
def not.G (k : Bool.L → Bool.L) : Bool.L → Bool.L
  | .false => .true
  | .true => .false
  | .choice i l r => .choice i (fun _ => not.G k (l ())) (fun _ => not.G k (r ()))
  | .fail => .fail
  | .hole i => Bool.L.narrow i k
  | .guard g c x => .guard g c (not.G k x)
  | .cut => .cut

/-- Lifted `not`. -/
def not.L : Nat → Bool.L → Bool.L
  | 0 => not.G cutK
  | n + 1 => not.G (not.L n)

/-! ## `add` (basic narrowing; recursion on the first argument) -/

/-- Lifted body of `add · y`. -/
def add.G (y : N.L) (k : N.L → N.L) : N.L → N.L
  | .zero => y
  | .succ x => .succ (add.G y k x)
  | .choice i l r => .choice i (fun _ => add.G y k (l ())) (fun _ => add.G y k (r ()))
  | .fail => .fail
  | .hole i => N.L.narrow i k
  | .guard g c x => .guard g c (add.G y k x)
  | .cut => .cut

/-- Lifted `add`. The continuation at level `n + 1` is `add.L n · y`. -/
def add.L : Nat → N.L → N.L → N.L
  | 0, x, y => add.G y cutK x
  | n + 1, x, y => add.G y (fun x' => add.L n x' y) x

/-! ## `double` (call-time choice: `x` is shared) -/

/-- `double x = add x x`. Both occurrences are the same term, so a choice inside `x`
carries one ID and is decided once (L5). -/
def double.L (n : Nat) (x : N.L) : N.L := add.L n x x

/-! ## `half` (nested pattern, flattened)

`half 0 = 0`, `half 1 = 0`, `half (n + 2) = succ (half n)` is flattened into
`half (succ m) = half₂ m`, `half₂ 0 = 0`, `half₂ (succ n) = succ (half n)`.
The two bodies are mutually structural; each has its own continuation. -/

mutual
/-- Lifted body of `half`. `k₁`, `k₂` are the next levels of `half` and `half₂`. -/
def half.G (k₁ k₂ : N.L → N.L) : N.L → N.L
  | .zero => .zero
  | .succ m => half₂.G k₁ k₂ m
  | .choice i l r => .choice i (fun _ => half.G k₁ k₂ (l ())) (fun _ => half.G k₁ k₂ (r ()))
  | .fail => .fail
  | .hole i => N.L.narrow i k₁
  | .guard g c x => .guard g c (half.G k₁ k₂ x)
  | .cut => .cut

/-- Lifted body of the auxiliary `half₂`. -/
def half₂.G (k₁ k₂ : N.L → N.L) : N.L → N.L
  | .zero => .zero
  | .succ m => .succ (half.G k₁ k₂ m)
  | .choice i l r =>
    .choice i (fun _ => half₂.G k₁ k₂ (l ())) (fun _ => half₂.G k₁ k₂ (r ()))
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

/-! ## `isZeroSum` (a match on a non-argument scrutinee)

`isZeroSum x y = match add x y with | zero => true | succ _ => false`. The match gets its
own fuel-indexed matcher `isZeroSum.M`, structural on the scrutinee (D3). -/

/-- Lifted body of the matcher. -/
def isZeroSum.MG (k : N.L → Bool.L) : N.L → Bool.L
  | .zero => .true
  | .succ _ => .false
  | .choice i l r =>
    .choice i (fun _ => isZeroSum.MG k (l ())) (fun _ => isZeroSum.MG k (r ()))
  | .fail => .fail
  | .hole i => N.L.narrow i k
  | .guard g c x => .guard g c (isZeroSum.MG k x)
  | .cut => .cut

/-- The fuel-indexed matcher. -/
def isZeroSum.M : Nat → N.L → Bool.L
  | 0 => isZeroSum.MG cutK
  | n + 1 => isZeroSum.MG (isZeroSum.M n)

/-- Lifted `isZeroSum`: the scrutinee is computed at the current level. -/
def isZeroSum.L (n : Nat) (x y : N.L) : Bool.L := isZeroSum.M n (add.L n x y)

/-! ## `ensure` (`b &> x`, the guard used by the test programs)

`ensure b x` is `x` when `b` is `true` and fails when `b` is `false`. Combined with `=:=`
it writes `guard (a =:= b); x`. -/

/-- Lifted body of `ensure · x`. -/
def ensure.G {α : Type} [NonDet α] (x : α) (k : Bool.L → α) : Bool.L → α
  | .false => NonDet.fail
  | .true => x
  | .choice i l r =>
    NonDet.choice i (fun _ => ensure.G x k (l ())) (fun _ => ensure.G x k (r ()))
  | .fail => NonDet.fail
  | .hole i => Bool.L.narrow i k
  | .guard g c b => NonDet.guard g c (ensure.G x k b)
  | .cut => NonDet.cut

/-- Lifted `ensure`. -/
def ensure.L {α : Type} [NonDet α] : Nat → Bool.L → α → α
  | 0, b, x => ensure.G x cutK b
  | n + 1, b, x => ensure.G x (fun b' => ensure.L n b' x) b

/-! ## Unification `=:=` (B6, B7, B8; D10)

`unify s a b` compares `a` and `b` spine-first and fails at the first mismatch. A hole
against a constructor term binds the hole's `ctor` decision and, recursively, its argument
holes (B4); hole against hole is `alias`. The bindings found along one path are collected
and emitted as one `guard g (bind bs) true`, where `g` is the ID taken from the call-site
supply (B7). Choices on either side are pull-tabbed.

Holes are bound, never expanded, so `=:=` needs no fuel at all, ground or not.

No occurs check in this milestone: `x =:= succ x` binds `x` to `ctor 1` and its argument
hole to `alias x`, a cyclic term. Evaluation then rejects the answer when resolving it
runs out of map (see `N.L.resolve`). An occurs check would go in `N.L.bindHole`, case
`hole j`. -/

/-- Emit the collected bindings (kept in reverse) as one guard; no guard if there are none. -/
def unify.done (g : ID) : Binds → Bool.L
  | [] => .true
  | bs => .guard g (.bind bs.reverse) .true

namespace N.L

/-- Bind the hole `i` to the term `b`. -/
def bindHole (g : ID) (i : ID) : N.L → Binds → Bool.L
  | .zero, bs => unify.done g ((i, .ctor 0) :: bs)
  | .succ b, bs => bindHole g (i.child 0) b ((i, .ctor 1) :: bs)
  | .hole j, bs => if i = j then unify.done g bs else unify.done g ((i, .alias j) :: bs)
  | .choice j l r, bs =>
    .choice j (fun _ => bindHole g i (l ()) bs) (fun _ => bindHole g i (r ()) bs)
  | .fail, _ => .fail
  | .guard g' c x, bs => .guard g' c (bindHole g i x bs)
  | .cut, _ => .cut

/-- Unify `zero` with `b`. -/
def unifyZero (g : ID) : N.L → Binds → Bool.L
  | .zero, bs => unify.done g bs
  | .succ _, _ => .fail
  | .hole j, bs => unify.done g ((j, .ctor 0) :: bs)
  | .choice j l r, bs =>
    .choice j (fun _ => unifyZero g (l ()) bs) (fun _ => unifyZero g (r ()) bs)
  | .fail, _ => .fail
  | .guard g' c x, bs => .guard g' c (unifyZero g x bs)
  | .cut, _ => .cut

/-- Unify `succ a` with `b`; `rec` unifies `a` with a term. -/
def unifySucc (g : ID) (rec : N.L → Binds → Bool.L) (a : N.L) : N.L → Binds → Bool.L
  | .zero, _ => .fail
  | .succ b, bs => rec b bs
  | .hole j, bs => bindHole g (j.child 0) a ((j, .ctor 1) :: bs)
  | .choice j l r, bs =>
    .choice j (fun _ => unifySucc g rec a (l ()) bs) (fun _ => unifySucc g rec a (r ()) bs)
  | .fail, _ => .fail
  | .guard g' c x, bs => .guard g' c (unifySucc g rec a x bs)
  | .cut, _ => .cut

/-- Unification with an accumulator of bindings: structural on `a`, then on `b`. -/
def unifyB (g : ID) : N.L → N.L → Binds → Bool.L
  | .zero, b, bs => unifyZero g b bs
  | .succ a, b, bs => unifySucc g (unifyB g a) a b bs
  | .hole i, b, bs => bindHole g i b bs
  | .choice i l r, b, bs =>
    .choice i (fun _ => unifyB g (l ()) b bs) (fun _ => unifyB g (r ()) b bs)
  | .fail, _, _ => .fail
  | .guard g' c a, b, bs => .guard g' c (unifyB g a b bs)
  | .cut, _, _ => .cut

/-- `a =:= b` on `N.L`, with the guard ID taken from the supply `s` (B7). -/
def unify (s : Supply) (a b : N.L) : Bool.L := unifyB s.id a b []

end N.L

namespace Bool.L

/-- Bind the hole `i` to the term `b`. -/
def bindHole (g : ID) (i : ID) : Bool.L → Binds → Bool.L
  | .false, bs => unify.done g ((i, .ctor 0) :: bs)
  | .true, bs => unify.done g ((i, .ctor 1) :: bs)
  | .hole j, bs => if i = j then unify.done g bs else unify.done g ((i, .alias j) :: bs)
  | .choice j l r, bs =>
    .choice j (fun _ => bindHole g i (l ()) bs) (fun _ => bindHole g i (r ()) bs)
  | .fail, _ => .fail
  | .guard g' c x, bs => .guard g' c (bindHole g i x bs)
  | .cut, _ => .cut

/-- Unify the constant with constructor index `k` (`false` = 0, `true` = 1) with `b`. -/
def unifyConst (g : ID) (k : Nat) : Bool.L → Binds → Bool.L
  | .false, bs => if k = 0 then unify.done g bs else .fail
  | .true, bs => if k = 1 then unify.done g bs else .fail
  | .hole j, bs => unify.done g ((j, .ctor k) :: bs)
  | .choice j l r, bs =>
    .choice j (fun _ => unifyConst g k (l ()) bs) (fun _ => unifyConst g k (r ()) bs)
  | .fail, _ => .fail
  | .guard g' c x, bs => .guard g' c (unifyConst g k x bs)
  | .cut, _ => .cut

/-- Unification with an accumulator of bindings. -/
def unifyB (g : ID) : Bool.L → Bool.L → Binds → Bool.L
  | .false, b, bs => unifyConst g 0 b bs
  | .true, b, bs => unifyConst g 1 b bs
  | .hole i, b, bs => bindHole g i b bs
  | .choice i l r, b, bs =>
    .choice i (fun _ => unifyB g (l ()) b bs) (fun _ => unifyB g (r ()) b bs)
  | .fail, _, _ => .fail
  | .guard g' c a, b, bs => .guard g' c (unifyB g a b bs)
  | .cut, _, _ => .cut

/-- `a =:= b` on `Bool.L`, with the guard ID taken from the supply `s` (B7). -/
def unify (s : Supply) (a b : Bool.L) : Bool.L := unifyB s.id a b []

end Bool.L

/-! ## `append` (polymorphic lifted type) -/

/-- Lifted body of `append · ys`. -/
def append.G {α : Type} [NonDet α] (ys : List.L α) (k : List.L α → List.L α) :
    List.L α → List.L α
  | .nil => ys
  | .cons h t => .cons h (append.G ys k t)
  | .choice i l r => .choice i (fun _ => append.G ys k (l ())) (fun _ => append.G ys k (r ()))
  | .fail => .fail
  | .hole i => List.L.narrow i k
  | .guard g c x => .guard g c (append.G ys k x)
  | .cut => .cut

/-- Lifted `append`. -/
def append.L {α : Type} [NonDet α] : Nat → List.L α → List.L α → List.L α
  | 0, xs, ys => append.G ys cutK xs
  | n + 1, xs, ys => append.G ys (fun xs' => append.L n xs' ys) xs

end KicsLean
