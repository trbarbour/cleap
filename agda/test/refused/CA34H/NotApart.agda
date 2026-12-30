{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34H: the second family of CA31D has nothing in all four blocks, but no pair shows it. The formula is right for it,
-- and the verdict is no number.
-- expect: UnequalTerms
-- because: nothing != just 8 of type Maybe Nat
module CA34H.NotApart where

open import Kics.Base
open import CA31D.Controls using (odd-sum)
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA33D.Controls using (unchecked)
open import CA34H.Controls

accepted : unchecked odd-sum ≡ 8
accepted = refl

refused : number-of (said odd-sum (six-pairs ++ four-triples)) ≡ just 8
refused = refl
