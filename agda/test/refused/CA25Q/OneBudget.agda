{-# OPTIONS --safe --cubical-compatible #-}

-- Two compiled forms after one answer each, compared for one budget. The second form needs
-- more transitions for the next answer.
-- expect: UnequalTerms
-- because: != [] of type
module CA25Q.OneBudget where

open import Kics.Base
open import CA11J.Controls using (draws)
open import CA11J.Rounds using (more)
open import CA11J.RoundsStores using (list; compressed; moreᶜ)
open import CA24D.Notes using (answers-in)
open import CA25Q.Controls
open import CA25Q.Doubled using (doubled)

opaque
  unfolding more moreᶜ

  accepted : answers-in (values-only compressed draws (after 1 0) 3) ≡ answers-in (values-only list (doubled draws) (after 1 0) 6)
  accepted = refl

  refused : answers-in (values-only compressed draws (after 1 0) 3) ≡ answers-in (values-only list (doubled draws) (after 1 0) 3)
  refused = refl
