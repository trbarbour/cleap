{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F: the source terms of mistaken versions of CA11H's queries, WRITTEN BY HAND, as
-- in Spec and with nothing but the source language and Spec. Each is well typed. The names
-- say what went wrong with the binders. Mistaken shows what tells each from `change`.
module CA13F.Wrong where

open import Kics.Base
open import Meaning.Demand
open import CA13F.Spec

module _ where
  open Drawn

  -- Every read of the outer draw takes the inner one.
  outer-as-inner : Exp Three (nat ⊗ nat)
  outer-as-inner = draws (call settled (ε ▹ call minus (ε ▹ t ▹ y +ᵉ (y +ᵉ y)) ▹ pairᵉ y y))

  -- The two draws are exchanged wherever they are read.
  exchanged : Exp Three (nat ⊗ nat)
  exchanged = draws (call settled (ε ▹ call minus (ε ▹ t ▹ y +ᵉ (x +ᵉ x)) ▹ pairᵉ y x))

  -- The same in `redrawn`, whose guard has a draw of its own
  redrawn-exchanged redrawn-outer-as-inner : Exp Three (nat ⊗ nat)
  redrawn-exchanged      = draws (call settled (ε ▹ call minus (ε ▹ t ▹ counted b +ᵉ (x +ᵉ x)) ▹ pairᵉ y x))
  redrawn-outer-as-inner = draws (call settled (ε ▹ call minus (ε ▹ t ▹ counted b +ᵉ (y +ᵉ y)) ▹ pairᵉ y y))

  -- The sum in another order, and in another grouping. No binder is wrong here.
  twos-first regrouped : Exp Three (nat ⊗ nat)
  twos-first = draws (guarded ((y +ᵉ y) +ᵉ x))
  regrouped  = draws (guarded ((x +ᵉ y) +ᵉ y))

-- x is drawn up to c, and y up to b. The guard of `redrawn` keeps its own bound.
bounds-exchanged : Exp Three (nat ⊗ nat)
bounds-exchanged = bindᵉ (counted (var here)) (bindᵉ (counted (var (there (there here)))) (guarded (x +ᵉ (y +ᵉ y)))) where open Drawn
redrawn-bounds-exchanged : Exp Three (nat ⊗ nat)
redrawn-bounds-exchanged = bindᵉ (counted (var here)) (bindᵉ (counted (var (there (there here)))) (guarded (counted b +ᵉ (y +ᵉ y)))) where open Drawn

-- No draw is shared: each read of x and of y is a draw of its own. `redrawn` becomes the
-- same term, since its guard draws x afresh already.
all-redrawn : Exp Three (nat ⊗ nat)
private
  t b c : Exp Three nat
  c = var here
  b = var (there here)
  t = var (there (there here))
all-redrawn = call settled (ε ▹ call minus (ε ▹ t ▹ counted b +ᵉ (counted c +ᵉ counted c)) ▹ pairᵉ (counted b) (counted c))

-- `renamed` of CA13F.Binders with b in both fields: what comes of putting the bound variables
-- in place of x and y and forgetting that the variables behind them move up.
moved : Exp Three (nat ⊗ nat)
moved = pairᵉ b b

-- Two numbers bound to the same parameter, returned in the order of the binders and in the other
level level-exchanged : Exp Three (nat ⊗ nat)
level           = bindᵉ (var (there (there here))) (bindᵉ (var (there (there (there here)))) (pairᵉ x y)) where open Drawn
level-exchanged = bindᵉ (var (there (there here))) (bindᵉ (var (there (there (there here)))) (pairᵉ y x)) where open Drawn
