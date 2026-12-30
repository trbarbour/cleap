{-# OPTIONS --safe --cubical-compatible #-}

-- A sibling makes the index longer and goes. The wish that is carried frees two places. In CA34L it ended with its version, and all five stay.
-- expect: UnequalTerms
-- because: 5 != 3 of type Nat
module CA35L.EndedWish where

open import Kics.Base
open import CA34L.Controls renaming (costs to by-forms) using ()
open import CA35L.Carry using (at-once)
open import CA35L.Controls using (costs ; sibling-goes)

accepted : costs at-once 2 9 sibling-goes ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ 3 ∷ []
accepted = refl

refused : by-forms 2 9 sibling-goes ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 5 ∷ 3 ∷ []
refused = refl
