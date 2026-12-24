{-# OPTIONS --safe --cubical-compatible #-}

-- There is a proof that target 241 has no solution, and the search with fuel 90 is still cut.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA12D.RefutedIsNotFinished where

open import Kics.Base
open import Kics.Runtime
open import CA12D.Interval
open import CA12D.Replay
open import CA12D.Controls using (out-of-range)

accepted : reference 241 120 60 90 ≡ outcome [] cut
accepted = refuted-is-cut 241 120 60 90 out-of-range tt

refused : reference 241 120 60 90 ≡ outcome [] exhausted
refused = refuted-is-cut 241 120 60 90 out-of-range tt
