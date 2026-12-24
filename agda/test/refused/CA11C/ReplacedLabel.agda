{-# OPTIONS --safe --cubical-compatible #-}

-- An update that puts a shorter key at the node of a longer one loses the longer one.
-- The order in which the shorter key comes first is accepted.
-- expect: UnequalTerms
-- because: nothing != just false
module CA11C.ReplacedLabel where

open import Kics.Base
open import CA10D.Controls using (short; long)
open import CA11C.Compressed
open import CA11C.Controls

kept : at (put short true (put long false leaf)) long ≡ just false
kept = refl

short-first : at (replacing long false (replacing short true leaf)) long ≡ just false
short-first = refl

long-first : at (replacing short true (replacing long false leaf)) long ≡ just false
long-first = refl
