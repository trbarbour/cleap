{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32R: three columns and three rows hold 15 tuples. With the limit from many earlier blocks
-- the client knows it. With CA31R's limit and the same zeros it ends at 17.
-- expect: UnequalTerms
-- because: 17 != 15 of type Nat
module CA32R.OldLimit where

open import Kics.Base
open import CA30R.Ledger
open import CA32D.Controls using (three-by-three)
open import CA32D.Many using (if-gaining)
open import CA32R.Controls

accepted : highest (fst (Run.now-with three-by-three (zeros-of three-by-three) 20 if-gaining)) ≡ 15
accepted = refl

refused : highest (fst (Run.before three-by-three (zeros-of three-by-three) 20)) ≡ 15
refused = refl
