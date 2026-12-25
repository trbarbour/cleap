{-# OPTIONS --safe --cubical-compatible #-}

-- A client that stops with the last answer in hand hasn't seen that it is the last. It may not claim a status.
-- expect: UnequalTerms
-- because: nothing != just exhausted
module CA13A.StatusAfterStopping where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream
open import CA13A.Controls using (twice)

accepted : ended (take 3 (stream 2 twice)) ≡ just exhausted
accepted = refl

refused : ended (take 2 (stream 2 twice)) ≡ just exhausted
refused = refl
