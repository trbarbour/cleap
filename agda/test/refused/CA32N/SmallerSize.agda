{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32N: a summary of five nodes is said to have four.
-- expect: UnequalTerms
-- because: 4 != 5
module CA32N.SmallerSize where

open import Kics.Base
open import CA31N.Controls
open import CA32N.Shelf
open Shelves same-name tree-of

its-label : Label
its-label = label first-name 9 []

accepted : Keys-for its-label → Found its-label
accepted k = found k 5 refl

refused : Keys-for its-label → Found its-label
refused k = found k 4 refl
