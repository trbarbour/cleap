{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33E: with all ten answers the ledger tells the limits. With nine it doesn't, and there is no limit yet.
-- expect: UnequalTerms
-- because: nothing != just 1 of type Maybe Nat
module CA33E.NineAnswers where

open import Kics.Base
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA33E.Controls

accepted : most-of (read-with (six-pairs ++ four-triples) forced-one) ≡ just 1
accepted = refl

refused : most-of (read-with nine forced-one) ≡ just 1
refused = refl
