{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31C: a hunt that stopped is taken for one that knows that there is no witness.
-- expect: UnequalTerms
-- because: stopped-after 1 != nothing-after 1
module CA31C.StoppedIsNone where

open import Kics.Base
open import CA30Q.Controls using (unnamed)
open import CA31C.Controls using (says; the-route; stopped-after; nothing-after; a-path-after)

neighbour : (says 1 0 [] (the-route unnamed) ≡ stopped-after 1) × (says 2 0 [] (the-route unnamed) ≡ a-path-after 2)
neighbour = refl , refl

claim : says 1 0 [] (the-route unnamed) ≡ nothing-after 1
claim = refl
