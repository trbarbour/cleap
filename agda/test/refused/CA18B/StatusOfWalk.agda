{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B: the status of the walked part isn't the reference's. With fuel for every
-- coin both are `exhausted`. With fuel 3 the reference is cut before it can fail.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA18B.StatusOfWalk where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA11H.Workload using (tied; tree)
open import CA15E.Prune
open import CA18B.Controls

accepted : walked (go 9 99 6) ≡ status (search 6 [] (tree tied 9 4 2))
accepted = refl

wrong : walked (go 9 99 3) ≡ status (search 3 [] (tree tied 9 4 2))
wrong = refl
