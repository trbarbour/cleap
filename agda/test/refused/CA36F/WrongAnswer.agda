{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA36F: a table with the answer 2 for four blocks that share one tuple. The replies are right for tables that are.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA36F.WrongAnswer where

open import Kics.Base
open import CA19G.Index using (none ; insert)
open import CA36F.Batch
open import CA36F.Controls
open import CA36F.Right using (Sound ; nothing-yet ; one-more)

private
  these : Four 6
  these = four m₁ m₂ m₃ m₄

neighbour : Sound six (insert (all-four (tidy these)) 1 none)
neighbour = one-more six these 1 none refl (nothing-yet six)

refused : Sound six (insert (all-four (tidy these)) 2 none)
refused = one-more six these 2 none refl (nothing-yet six)
