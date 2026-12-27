{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28O: an unknown status is told as "cut" without a certificate, for a query that has
-- none.
-- expect: UnequalTerms
-- because: Kics.Runtime.cut != Kics.Runtime.exhausted
module CA28O.Unfounded where

open import Kics.Base
open import Kics.Runtime using (status; search)
open import CA19F.Package using (route; tree)
open import CA19F.Queries using (change-offer; bundle-offer)
open import CA28O.Chains using (change-args)
open import CA28O.Use

accepted : told (snd (one-search 9 2 (route change-offer [] (change-args 9 2 1)) (tree change-offer [] (change-args 9 2 1))))
         ≡ status (search 2 [] (tree change-offer [] (change-args 9 2 1)))
accepted = refl

refused : told (snd (one-search 9 3 (route bundle-offer [] (change-args 2 0 0)) (tree bundle-offer [] (change-args 2 0 0))))
        ≡ status (search 3 [] (tree bundle-offer [] (change-args 2 0 0)))
refused = refl
