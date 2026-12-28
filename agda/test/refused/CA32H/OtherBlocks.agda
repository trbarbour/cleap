{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32H: the tree was made for the search without first decisions. With `x` decided to be true
-- the first row is another one, and the old tree gives none for it.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA32H.OtherBlocks where

open import Kics.Base
open import CA32H.Controls using (stale ; fresh)

accepted : fresh 1 ≡ fresh 0
accepted = refl

refused : stale 1 ≡ fresh 1
refused = refl
