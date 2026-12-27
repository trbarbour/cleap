{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29S: a path that takes the other side than a decision does. It meets the hidden
-- key, but the search doesn't go there.
-- expect: UnequalTerms
-- because: true != false
module CA29S.Disagrees where

open import Kics.Base
open import CA15E.Assignments using (Agrees)
open import CA27B.Numbers using (go-on; go-on-agrees)
open import CA28O.Way using (all-on)
open import CA29S.Controls using (c₀; nothing-kept)

neighbour : Agrees nothing-kept (go-on nothing-kept)
neighbour = go-on-agrees nothing-kept

refused : Agrees nothing-kept all-on → all-on c₀ ≡ false
refused _ = refl
