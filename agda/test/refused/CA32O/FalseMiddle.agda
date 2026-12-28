{-# OPTIONS --safe --cubical-compatible #-}

-- A page in the middle that denies the rows behind it, offered as one that passes.
-- expect: UnequalTerms
-- because: wrong wrong-more (so-far
module CA32O.FalseMiddle where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page
open import CA31O.Sequence
open import CA31O.Controls using (one ; two ; three ; at ; honest)
open import CA32O.Schedule
open import CA32O.Controls

all-rows : (Question → Page) → Set
all-rows answer = from answer 5 0 (1 ∷ 1 ∷ 1 ∷ []) ≡ begun ((one ∷ []) then ((two ∷ []) then ((three ∷ []) then no-more-rows (at 5 0 3 3 false cut) [])))

accepted : all-rows honest
accepted = refl

refused′ : all-rows liar
refused′ = refl
