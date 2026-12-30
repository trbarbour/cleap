{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35S: a certificate can't tell a number that CA35D's verdict doesn't give, even the right one.
-- expect: UnequalTerms
-- because: (CA34H.Cliques.Verdict.lacking
module CA35S.NumberNotTold where

open import Kics.Base
open import CA30E.Grow using (each)
open import CA33D.Controls using (known-with)
open import CA33F.Tail using (known)
open import CA27F.Union using (tuples)
open import CA32P.Escape using (six-pairs)
open import CA30R.Spend using (triple)
open import CA35D.Controls using (triangle)
open import CA35S.Triples using (Told ; counted)

accepted : Told (each tuples triangle) (known (known-with triangle (six-pairs ++ (triple (inr (inr (inr (inl tt)))) (inr (inr (inl tt))) (inr (inl tt)) ∷ []))) 0 0)
accepted = counted 4 refl

refused : Told (each tuples triangle) (known (known-with triangle six-pairs) 0 0)
refused = counted 4 refl
