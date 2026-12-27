{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28C, what runs. A draw `upTo n` is a row of choices. Each one offers a value or goes
-- on to the next. So a decision for a value ends every path there, and hides the keys behind
-- it. They are still open, and a price that counts open keys charges them.
module CA28C.Price where

open import Kics.Base
open import Kics.Runtime using (ID; Supply; left; right; Decisions; decided; Tree; ret; choice)
open import CA13H.Language using () renaming (Var to Unknown)
open import CA15E.Prune using (if-open)
open import CA18B.Hints using (size; key)

-- The keys of `upTo n` from the first choice on. The place of a key is its position.
ladder : Nat → Supply → List ID
ladder zero    s = []
ladder (suc n) s = s ∷ ladder n (left (right s))

-- The tree of the draw: at each place the value n, n - 1, ..., 1 or the rest, and at last 0
rungs : List ID → Tree Nat
rungs []       = ret 0
rungs (i ∷ is) = choice i (ret (suc (size is))) (rungs is)

module _ (δ : Decisions) where

  private
    -- A selected value costs nothing and ends the path. A skipped position costs nothing.
    through : Maybe Bool → Nat → Nat
    through nothing      a = suc a
    through (just true)  a = a
    through (just false) a = 0

    up-to : Maybe Bool → Nat → Nat
    up-to nothing      a = suc a
    up-to (just true)  a = suc a
    up-to (just false) a = 0

    one-if : Maybe Bool → Nat → Nat
    one-if nothing      a = a
    one-if (just true)  a = suc a
    one-if (just false) a = 0

    behind : Maybe Bool → Nat → Nat → Nat
    behind nothing      a b = a
    behind (just true)  a b = a
    behind (just false) a b = b

  -- What the worst path has still to pay. It doesn't look behind the first selected value.
  remaining : List ID → Nat
  remaining []       = 0
  remaining (i ∷ is) = through (decided i δ) (remaining is)

  -- The place of the first selected value, or the length of the row
  stop : List ID → Nat
  stop []       = 0
  stop (i ∷ is) = up-to (decided i δ) (stop is)

  -- How many places before it are decided. Each such decision is to go on.
  skipped-before : List ID → Nat
  skipped-before []       = 0
  skipped-before (i ∷ is) = one-if (decided i δ) (skipped-before is)

  -- The other price: every open key, wherever it is
  charged : List ID → Nat
  charged []       = 0
  charged (i ∷ is) = if-open (decided i δ) (charged is)

  -- How many open keys are hidden
  hidden : List ID → Nat
  hidden []       = 0
  hidden (i ∷ is) = behind (decided i δ) (hidden is) (charged is)
