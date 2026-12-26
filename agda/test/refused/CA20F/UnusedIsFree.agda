{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20F: "a bit that the sum doesn't use costs nothing". The sum's three keys have
-- fuel, and the reference still is cut behind the guard. With fuel for the unused draw
-- too, it ends.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA20F.UnusedIsFree where

open import Kics.Base
open import Kics.Runtime using (status; exhausted; search)
open import CA19F.Package using (tree)
open import CA20F.Controls using (carried-at; unused-is-free; four)
open import CA20F.Queries using (carried-offer)

Ends : Nat → Set
Ends m = (unused-is-free m (carried-at 2 3 2 1) ≡ true) × (status (search m [] (tree carried-offer [] (four 2 3 2 1))) ≡ exhausted)

accepted : Ends 6
accepted = refl , refl

wrong : Ends 3
wrong = refl , refl
