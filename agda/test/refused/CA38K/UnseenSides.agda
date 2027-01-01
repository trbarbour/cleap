{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38K: the blocks of two sides share nothing, but they say so only about a hidden name. The option is said to take each side alone.
-- expect: UnequalTerms
-- because: straight != (after 0) of type Policy
module CA38K.UnseenSides where

open import Kics.Base
open import CA38K.Controls using (option ; in-sight ; behind)
open import CA38K.First using (after)

neighbour : option in-sight ≡ after 0
neighbour = refl

refused : option behind ≡ after 0
refused = refl
