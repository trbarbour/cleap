{-# OPTIONS --safe --cubical-compatible #-}

-- A search that hands the first side's decisions to the second doesn't agree with the
-- reference. On `upTo`, where nothing is chosen on the left sides, it does.
-- expect: UnequalTerms
-- because: 2 != 3 of type Nat
module CA11C.LeakingSibling where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (up-to; tree)
open import CA10D.Controls using (siblings)
open import CA11C.Compressed
open import CA11C.Controls

compressed-agrees : searchᶜ 2 siblings ≡ search 2 [] siblings
compressed-agrees = refl

leaking-on-upTo : leaking 4 (tree (up-to 4)) ≡ search 4 [] (tree (up-to 4))
leaking-on-upTo = refl

leaking-agrees : search 2 [] siblings ≡ leaking 2 siblings
leaking-agrees = refl
