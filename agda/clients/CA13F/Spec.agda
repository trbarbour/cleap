{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F, the intention: the source terms of CA11H's two queries and of all that they
-- call, WRITTEN BY HAND. Only the source language itself is imported, so nothing here can
-- come from a reader of declarations or from what one produced. A second handwritten copy
-- of each query says the same with the origin of every variable in its name.
module CA13F.Spec where

open import Kics.Base
open import Meaning.Demand

------------------------------------------------------------------------
-- Where a variable comes from. Newest first: a `bindᵉ` adds one at the front, and so does
-- each later parameter.

private
  newest : ∀ {Γ σ} → Exp (Γ ▸ σ) σ
  newest = var here
  second : ∀ {Γ σ τ} → Exp (Γ ▸ σ ▸ τ) σ
  second = var (there here)

-- What the queries call. In the step of a `rec` the newest variable is the result for the
-- predecessor and the next one is the predecessor.
upTo less : Exp (∅ ▸ nat) nat
upTo = rec newest zeroᵉ (sucᵉ second ⁇ᵉ newest)
less = rec newest failᵉ second

plus minus : Exp (∅ ▸ nat ▸ nat) nat
plus  = rec second newest (sucᵉ newest)
minus = rec newest second (call less (ε ▹ newest))

settled : Exp (∅ ▸ nat ▸ (nat ⊗ nat)) (nat ⊗ nat)
settled = rec second newest (pairᵉ failᵉ failᵉ)

------------------------------------------------------------------------
-- The two queries. The parameters are t, b and c, in this order.

Three : Ctx
Three = ∅ ▸ nat ▸ nat ▸ nat

-- The scope of the guard: x is the outer draw and y the inner one.
module Drawn where
  Within : Ctx
  Within = Three ▸ nat ▸ nat

  y x c b t : Exp Within nat
  y = var here
  x = var (there here)
  c = var (there (there here))
  b = var (there (there (there here)))
  t = var (there (there (there (there here))))

infixl 6 _+ᵉ_
_+ᵉ_ : ∀ {Γ} → Exp Γ nat → Exp Γ nat → Exp Γ nat
m +ᵉ n = call plus (ε ▹ m ▹ n)

counted : ∀ {Γ} → Exp Γ nat → Exp Γ nat
counted m = call upTo (ε ▹ m)

-- x from b, then y from c. The bound of x is the parameter before the last one; that of y is
-- the last one, which stands one place further behind x.
draws : Exp Drawn.Within (nat ⊗ nat) → Exp Three (nat ⊗ nat)
draws body = bindᵉ (counted (var (there here))) (bindᵉ (counted (var (there here))) body)

-- The guard's sum is the first argument; both fields of the pair are the draws themselves.
guarded : Exp Drawn.Within nat → Exp Drawn.Within (nat ⊗ nat)
guarded paid = call settled (ε ▹ call minus (ε ▹ t ▹ paid) ▹ pairᵉ x y)
  where open Drawn

-- y is read twice in the sum and once in the result. `change` reads x in both places.
change redrawn : Exp Three (nat ⊗ nat)
change  = draws (guarded (x +ᵉ (y +ᵉ y))) where open Drawn
-- `redrawn` reads x in the result only: its guard counts up to b again.
redrawn = draws (guarded (counted b +ᵉ (y +ᵉ y))) where open Drawn

------------------------------------------------------------------------
-- Further binder forms, the declarations of CA13F.Binders. All bind x and then y.

-- x is bound to a failure. Nobody reads it in `ignoring`; `asking` returns it.
ignoring asking : Exp Three (nat ⊗ nat)
ignoring = bindᵉ {σ = nat} failᵉ (bindᵉ (counted (var (there here))) (pairᵉ y t)) where open Drawn
asking   = bindᵉ {σ = nat} failᵉ (bindᵉ (counted (var (there here))) (pairᵉ y x)) where open Drawn

-- x is counted up to b and nobody reads it, so its choices aren't met. y is a number.
unread : Exp Three (nat ⊗ nat)
unread = bindᵉ (counted (var (there here))) (bindᵉ (sucᵉ (sucᵉ zeroᵉ)) (pairᵉ y t)) where open Drawn

-- The two draws and nothing else, in the order of the draws
drawn : Exp Three (nat ⊗ nat)
drawn = draws (pairᵉ x y) where open Drawn

-- Bound to parameters, x to t and y to c
renamed : Exp Three (nat ⊗ nat)
renamed = bindᵉ (var (there (there here))) (bindᵉ (var (there here)) (pairᵉ y x)) where open Drawn

-- A binding inside a bound term: z from b, x is z + z, and y from c
inside : Exp Three (nat ⊗ nat)
inside = bindᵉ (bindᵉ (counted (var (there here))) (var here +ᵉ var here)) (bindᵉ (counted (var (there here))) (pairᵉ y (x +ᵉ t))) where open Drawn
