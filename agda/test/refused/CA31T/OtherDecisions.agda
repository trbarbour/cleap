{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31T: an index of no decisions isn't one for a search where `x` was decided. The type says so. For
-- its own search the same index is taken.
-- expect: UnequalTerms
-- because: [] !=
module CA31T.OtherDecisions where

open import Kics.Base
open import CA27P.Controls using (turns)
open import CA31T.Controls
open import CA31T.Index

mine : Index 2 two-names [] turns
mine = made 2 two-names [] turns

accepted : List _
accepted = indexed-asked 2 two-names [] 2 turns mine ((0 , []) ∷ [])

refused : List _
refused = indexed-asked 2 two-names decided-before 2 turns mine ((0 , []) ∷ [])
