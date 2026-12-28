{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31N: a shelf is used after its name has got another tree. `changed` has the same keys in the same places.
-- expect: UnequalTerms
-- because: tree-of
module CA31N.ChangedMeaning where

open import Kics.Base
open import Kics.Runtime
open import CA30N.Controls using (changed)
open import CA31N.Controls
open import CA31N.Shelf

tree-now : Name → Tree Nat
tree-now first-name = changed
tree-now other-name = other

accepted : Shelves.Shelf same-name tree-of → Shelves.Shelf same-name tree-of
accepted S = S

refused : Shelves.Shelf same-name tree-of → Shelves.Shelf same-name tree-now
refused S = S
