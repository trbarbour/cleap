{-# OPTIONS --safe --cubical-compatible #-}

-- Two places with the same next answer, for a reader of paths.
-- expect: UnequalTerms
-- because: [] != false ∷ []
module CA24D.OnePath where

open import Kics.Base
open import CA10J.Linked using (shape)
open import CA11J.Controls using (draws)
open import CA11J.Rounds using (more)
open import CA24D.Controls

opaque
  unfolding more notes-from

  accepted : notes-from 1 2 (shape draws) ≡ notes-from 3 0 (shape draws)
  accepted = refl

  refused : notes-from 1 2 L ≡ notes-from 3 0 L
  refused = refl
