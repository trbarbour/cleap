{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35S: where the client's limits meet, the test isn't asked, and what it lacks isn't paid: 3 solves, not 10.
-- expect: UnequalTerms
-- because: 27 != 20 of type Nat
module CA35S.LimitsFirst where

open import Kics.Base
open import CA35S.Controls

accepted : Seen.left (T.after 9 (30 ∷ [])) ≡ 27
accepted = refl

refused : Seen.left (T.after 9 (30 ∷ [])) ≡ 20
refused = refl
