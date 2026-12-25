{-# OPTIONS --safe --cubical-compatible #-}

-- A change of engine keeps each source derivation. `twoWayPair` yields the pair of zeros
-- twice, and a map that exchanges the two positions isn't one, though it keeps the values.
-- The twin, the change itself, is accepted above it.
-- expect: UnequalTerms
-- because: (inr (inl refl))
module CA11J.OtherOccurrence where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (two-zeros)
open import CA10A.Answers
open import CA10J.Linked
open import CA11D.Maps
open import CA11J.Engines
open import CA11J.Certified

p : Linked
p = query two-zeros

first : (0 , 0) ∈ answers (search-by (trie with-join waiting) 1 (shape p))
first = inl refl

kept : move (change reference (trie with-join waiting) p 1 1 tt) (inl refl) ≡ first
kept = refl

exchanged : move (change reference (trie with-join waiting) p 1 1 tt) (inr (inl refl)) ≡ first
exchanged = refl
