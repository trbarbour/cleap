{-# OPTIONS --safe --cubical-compatible #-}

-- A page that denies the rows behind it, offered as one that passes.
-- expect: UnequalTerms
-- because: wrong-more to 1 again
module CA33O.AlteredFlag where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page
open import CA31O.Controls using (one ; two ; three ; at ; honest)
open import CA32O.Controls using (liar)
open import CA33O.Adaptive
open import CA33O.Controls

all-rows : Answerer → Set
all-rows answer = from (insisting 0) answer 5 0 3 ≡ begun ((one ∷ []) for 1 then ((two ∷ []) for 1 then ((three ∷ []) for 1 then no-more-rows (at 5 0 3 3 false cut) 0)))

accepted : all-rows always-honest
accepted = refl

refused′ : all-rows (λ _ → liar)
refused′ = refl
