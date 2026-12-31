{-# OPTIONS --safe --cubical-compatible #-}

-- A text whose rows were written with z first isn't handed over to the release that writes the sum
-- first. `CA37I.Controls.given-back` is the neighbour that is accepted.
-- expect: UnequalTerms
-- because: != handed (at 20) of type Handed
module CA37I.OtherLayout where

open import Kics.Base
open import CA36I.Envelope
open import CA37I.Handing
open import CA37I.Adapter using (old; new)
open import CA37I.Controls using (at)

given : hand-over old (seal new (at 20)) ≡ handed (at 20)
given = refl
