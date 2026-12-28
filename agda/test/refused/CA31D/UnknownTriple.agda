{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31D: of three bits, each block says that one is 1. The number is 7. Before the triple
-- is solved it may be as large as a pair, and the upper limit is 8.
-- expect: UnequalTerms
-- because: 8 != 7 of type Nat
module CA31D.UnknownTriple where

open import Kics.Base
open import CA31D.Controls using (bits ; triple-is ; triple-unknown)

accepted : (triple-is bits 1 ≡ 7) × (triple-unknown bits ≡ 8)
accepted = refl , refl

refused : triple-unknown bits ≡ 7
refused = refl
