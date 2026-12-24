{-# OPTIONS --safe --cubical-compatible #-}

-- The state made for one side isn't the update for the other side.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA12I.CrossedSuccessor where

open import Kics.Base
open import CA10D.Trie
open import CA12I.Descent
open import CA12I.Equations

right-side : (i : List Bool) (t : Trie Bool) {p : Path Bool} → descend i t ≡ open′ p → fill p true ≡ put i true t
right-side i t e = same-update i t e true

crossed : (i : List Bool) (t : Trie Bool) {p : Path Bool} → descend i t ≡ open′ p → fill p true ≡ put i false t
crossed i t e = same-update i t e true
