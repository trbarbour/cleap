{-# OPTIONS --safe --cubical-compatible #-}

-- The client that goes on after a page that it didn't send, offered with the text of the right one.
-- expect: UnequalTerms
-- because: 15 != 8 of type Nat
module CA27I.AnswerPassed where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (read)
open import Kics.Runtime using (cut)
open import CA23D.Limited using (answered; there)
open import CA27I.Bounded hiding (refused)
open import CA27I.Compared
open import CA27I.Controls
import CA27I.Wire as W

opaque
  unfolding more-counted more-countedᶜ from-list

  open Sending wide wire W.notice

  accepted : numbers-by output (12 + size 15) first-page ≡ 3 ∷ 8 ∷ read (text 8)
  accepted = refl

  refused : numbers-by (skipping wide wire W.notice) (12 + size 15) first-page ≡ 3 ∷ 8 ∷ read (text 8)
  refused = refl
