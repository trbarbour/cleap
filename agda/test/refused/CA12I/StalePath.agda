{-# OPTIONS --safe --cubical-compatible #-}

-- A path belongs to the trie that was searched. Used for a later one, it loses what was
-- decided in between.
-- expect: UnequalTerms
-- because: nothing != just true
module CA12I.StalePath where

open import Kics.Base
open import CA10D.Trie
open import CA10D.Controls using (short; long)
open import CA12I.Descent
open import CA12I.Controls

own : made (descend long (put short true leaf)) false ≡ put long false (put short true leaf)
own = refl

stale-one : older ≡ put long false (put short true leaf)
stale-one = refl
