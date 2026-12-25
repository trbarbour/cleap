{-# OPTIONS --safe --cubical-compatible #-}

-- Two trees leave the same session. The occurrences of its next page are read here in the
-- wrong tree. The values and the session can't tell.
-- expect: UnequalTerms
-- because: false != true
module CA18A.WrongTree where

open import Kics.Base
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsCertified using (more-is)
open import CA17A.Words using (Word)
open import CA18A.Controls

one-branch : List Word → Bool
one-branch ((_ ∷ []) ∷ []) = true
one-branch _               = false

opaque
  unfolding more-is

  -- Accepted: read in the tree that the session came from.
  accepted : one-branch (next-words 1 short (1 answers-within 2 ∷ []) (1 answers-within plenty ∷ [])) ≡ true
  accepted = refl

  refused : one-branch (next-words 1 long (1 answers-within 3 ∷ []) (1 answers-within plenty ∷ [])) ≡ true
  refused = refl
