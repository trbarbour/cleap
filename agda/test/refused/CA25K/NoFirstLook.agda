{-# OPTIONS --safe --cubical-compatible #-}

-- Without the page for 0 transitions a caller doesn't see that one search is over already
-- and the other only after a transition without an answer.
-- expect: UnequalTerms
-- because: nothing != just 0 of type Maybe Nat
module CA25K.NoFirstLook where

open import Kics.Base
open import CA11J.Rounds using (more; _answers-within_)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import Kics.Runtime using (fail)
open import CA25K.Probing
open import CA25K.Controls

opaque
  unfolding more more-is moreᶜ

  over : SessionIn list Nat
  over = snd (more-in list (9 answers-within 9) (start list fail))

  accepted : result (views list compressed over (start compressed fail)) (pages counts 4 0) ≡ just 0
  accepted = refl

  refused : result (views list compressed over (start compressed fail)) (pages counts 3 1) ≡ just 0
  refused = refl
