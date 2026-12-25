{-# OPTIONS --safe --cubical-compatible #-}

-- A mark for one tree, used with another. The two numbers would do for both, so the type has
-- the tree.
-- expect: UnequalTerms
-- because: has type Mark split
module CA19J.OtherTree where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds using (_answers-within_)
open import CA17A.Controls using (split)
open import CA12A.Controls using (deep)
open import CA19J.Controls
open import CA19J.Marks

mark-in-deep : Mark deep
mark-in-deep = marked-at 1 deep hasty

accepted : Found Nat
accepted = locate {t = deep} mark-in-deep 6

refused : Found Nat
refused = locate {t = split} mark-in-deep 6
