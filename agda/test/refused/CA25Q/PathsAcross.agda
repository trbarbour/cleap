{-# OPTIONS --safe --cubical-compatible #-}

-- The next answer of two compiled forms, with one evidence. Compared by paths it is another.
-- expect: UnequalTerms
-- because: false != true
module CA25Q.PathsAcross where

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

  refused : answers-in (with-paths compressed draws (after 1 0) 3) ≡ answers-in (with-paths list (doubled draws) (after 1 0) 6)
  refused = refl
