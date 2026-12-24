{-# OPTIONS --safe --cubical-compatible #-}

-- An update that forgets what is below its key loses the longer key. The order in
-- which the shorter key comes first is accepted.
-- expect: UnequalTerms
-- because: nothing != just false
module CA10D.DroppedDescendants where

open import Kics.Base
open import CA10D.Trie
open import CA10D.Controls

kept : at (put short true (put long false leaf)) long ≡ just false
kept = refl

short-first : at (dropping long false (dropping short true leaf)) long ≡ just false
short-first = refl

long-first : at (dropping short true (dropping long false leaf)) long ≡ just false
long-first = refl
