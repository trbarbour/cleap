{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32H: a tree that may keep both halves once on each way. A second time below the first one
-- isn't a tree of this type.
-- expect: UnequalTerms
-- because: suc _d_
module CA32H.TooManyLevels where

open import Kics.Base
open import CA32H.Levels

accepted : Halves ⊤ 1 0 2
accepted = halve 1 [] (pass 1 true (end [])) (end [])

refused : Halves ⊤ 1 0 2
refused = halve 1 [] (halve 1 [] (end []) (end [])) (end [])
