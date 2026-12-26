{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20F, what runs: the keys that the guard's sum reads, and no others. A number that
-- the query draws and the sum doesn't use isn't even computed for them.
module CA20F.Support where

open import Kics.Base
open import Kics.Runtime using (ID)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx)
open import CA18B.Hints
open import CA19F.Program using (Point; distinct)

-- The keys of each variable's number, at the last place where the variable comes. Two
-- variables may still have keys in common, when one was computed from the other.
module _ {Γ : Ctx} (γ : Envᴸ Γ) where

  read    : List (Item Γ) → List ID
  read-at : Nat → List ID → List ID → List ID
  read []          = []
  read (unit ∷ us) = read us
  read (at x ∷ us) = read-at (count γ x us) (keysᴺ (valueᴸ x γ)) (read us)
  read-at zero    ks js = ks ++ js
  read-at (suc _) ks js = js

-- Each key once, by CA19F's `distinct`
support : Point → List ID
support P = distinct (read (Point.numbers P) (items (Point.sum P)))
