{-# OPTIONS --safe --cubical-compatible #-}

-- The second page, with the occurrences counted from the start of the order. Both pages have
-- the value 7, so the values pass. The occurrence at the first place is that of the first page.
-- expect: UnequalTerms
-- because: false != true
module CA18A.FromTheStart where

open import Kics.Base
open import CA11J.Rounds using (_answers-within_; by-rounds; serve)
open import CA11J.RoundsCertified using (more-is)
open import CA17A.Controls using (pairs)
open import CA17A.Sorting using (map)
open import CA17A.Words using (word)
open import CA18A.Controls
open import CA18A.Occurrences

opaque
  unfolding more-is

  -- Accepted: the page goes on where the first one ended.
  accepted : map (word [] pairs) (in-order 1 pairs) ‼ 1 ≡ next-words 1 pairs (1 answers-within plenty ∷ []) (1 answers-within plenty ∷ []) ‼ 0
  accepted = refl

  same-values : map fst (in-order 1 pairs) ‼ 0 ≡ fst (serve (1 answers-within plenty ∷ []) (snd (serve (1 answers-within plenty ∷ []) (by-rounds 1 pairs)))) ‼ 0
  same-values = refl

  refused : map (word [] pairs) (in-order 1 pairs) ‼ 0 ≡ next-words 1 pairs (1 answers-within plenty ∷ []) (1 answers-within plenty ∷ []) ‼ 0
  refused = refl
