{-# OPTIONS --safe --cubical-compatible #-}

-- That the client has everything follows when nothing is left. Here a choice waits.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA17A.NotOver where

open import Kics.Base
open import Kics.Runtime
open import CA11E.Controls using (sevens)
open import CA17A.Prefix using (unit-complete)

-- Accepted, after requests that leave nothing.
accepted : _
accepted = unit-complete [] sevens 1 ((9 , 100) ∷ []) tt (tt , tt)

refused : _
refused = unit-complete [] sevens 1 ((1 , 100) ∷ []) tt (tt , tt)
