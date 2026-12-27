{-# OPTIONS --safe --cubical-compatible #-}

-- A request that the first block can answer doesn't see the others. With one answer more it does.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA29C.OneAnswerTooMany where

open import Kics.Base
open import CA18D.Word using (length)
open import CA27D.Index using (indexed)
open import CA29C.Controls
open import CA29C.Reader

accepted : length (reading indexed 7 [] (first-block ++ others) 2) ≡ length (reading indexed 7 [] first-block 2)
accepted = refl

refused : length (reading indexed 7 [] (first-block ++ others) 3) ≡ length (reading indexed 7 [] first-block 3)
refused = refl
