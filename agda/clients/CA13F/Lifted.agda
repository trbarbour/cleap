{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F, the third boundary: the generated programs of CA11H's queries, beside programs
-- written by hand. In a lifted program a draw is a call at a place of its own in the supply.
-- Two reads of one place are one draw. So a program says by its places what the source says
-- by its binders, and this comparison doesn't go through the source term at all.
module CA13F.Lifted where

open import Kics.Base
open import Kics.Runtime
open import Kics.Supplies using (Below; sides)
open import Kics.Examples
open import CA11H.Workload
open import CA13F.Look

------------------------------------------------------------------------
-- The places, by the rule that Kics.Lift documents: a call's callee is at the left and its
-- arguments at the right; of several arguments each takes the left of what is there and
-- leaves the right to the next; a `bind` has the bound term at the left.

callee arguments : Supply → Supply
callee    = left
arguments = right

first later : Supply → Supply
first = left
later = right

module Placed (s : Supply) where
  within guard sum₁ sum₂ : Supply
  within = right (right s)                           -- the body of both binds
  guard  = first (arguments within)                  -- the call of `minus`
  sum₁   = first (later (arguments guard))           -- x + (y + y)
  sum₂   = first (later (arguments sum₁))            -- y + y

  outer inner extra : Supply
  outer = callee (left s)                            -- where x is drawn
  inner = callee (left (right s))                    -- where y is drawn
  extra = callee (first (arguments sum₁))            -- the guard's own draw in `redrawn`

  -- The guard on the number `n`, for the result `p`
  tested : Natᴸ → Natᴸ → Natᴸ → Pairᴸ → Pairᴸ
  tested t n y p = settledᴸ (callee within) (minusᴸ (callee guard) t ((callee sum₁ +ᴸ n) ((callee sum₂ +ᴸ y) y))) p

change-program redrawn-program : Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ
change-program s t b c = tested t x y (pairᴸ x y)
  where
  open Placed s
  x = upToᴸ outer b
  y = upToᴸ inner c
redrawn-program s t b c = tested t (upToᴸ extra b) y (pairᴸ (upToᴸ outer b) y)
  where
  open Placed s
  y = upToᴸ inner c

change-lifted : programFor coin-links change ≡ change-program
change-lifted = refl
redrawn-lifted : programFor coin-links redrawn ≡ redrawn-program
redrawn-lifted = refl

------------------------------------------------------------------------
-- No choice of one draw is a choice of another. So `change` has two draws, and `redrawn` three.

module _ (s : Supply) where
  open Placed s

  outer-inner : (i : ID) → Below outer i → Below inner i → ⊥
  outer-inner = sides (false ∷ []) (false ∷ false ∷ []) s

  extra-inner : (i : ID) → Below extra i → Below inner i → ⊥
  extra-inner i p q = sides (false ∷ []) (false ∷ false ∷ true ∷ false ∷ true ∷ true ∷ false ∷ true ∷ []) (right s) i q p

  extra-outer : (i : ID) → Below extra i → Below outer i → ⊥
  extra-outer i p q = sides (false ∷ []) (false ∷ false ∷ true ∷ false ∷ true ∷ true ∷ false ∷ true ∷ true ∷ []) s i q p
