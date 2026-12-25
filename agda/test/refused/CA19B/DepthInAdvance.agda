{-# OPTIONS --safe --cubical-compatible #-}

-- The price of the longest word is asked for before anything is returned.
-- expect: UnequalTerms
-- because: [] !=
module CA19B.DepthInAdvance where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project using (size)
open import CA15A.Solve using (by-store)
open import CA18D.Word using (need)
open import CA19B.Told
open import CA19B.Plan
open import CA19B.Words
open import CA19B.Table
open import CA19B.Controls

accepted : search 0 [] (tree (sevens a b)) ≡ paid (need 2 [] (a , b , tt)) 0 (7 ∷ 7 ∷ 7 ∷ [])
accepted = refl

refused : paid (need 2 [] (a , b , tt)) 1 (7 ∷ 7 ∷ 7 ∷ []) ≡ search 1 [] (tree (sevens a b))
refused = refl
