{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32B: two programs are searched alike if their prices agree. Here y times one, for y + y.
-- expect: UnequalTerms
-- because: 2 != 1
module CA32B.WrongPrice where

open import Kics.Base
open import Kics.Runtime
open import CA32B.Prices
open import CA32B.Charges using (times-1; times-2)

module _ (d e s : Supply) (t b c f : Nat) (δ : Decisions) where

  accepted : search f δ (problem d e t b c s s s (times s the-draw 2)) ≡ search f δ (problem d e t b c s s s (add s the-draw the-draw))
  accepted = alike d e t b c s s s s s s _ _ times-2 f δ

  refused : search f δ (problem d e t b c s s s (times s the-draw 1)) ≡ search f δ (problem d e t b c s s s (add s the-draw the-draw))
  refused = alike d e t b c s s s s s s (times s the-draw 1) (add s the-draw the-draw) times-2 f δ
