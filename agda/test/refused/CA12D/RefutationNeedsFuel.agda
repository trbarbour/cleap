{-# OPTIONS --safe --cubical-compatible #-}

-- The other direction: at 180 the search has finished, and the lemma for a cut doesn't apply.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA12D.RefutationNeedsFuel where

open import Kics.Base
open import Kics.Runtime
open import CA12D.Replay
open import CA12D.Controls using (out-of-range)

accepted : reference 241 120 60 179 ≡ outcome [] cut
accepted = refuted-is-cut 241 120 60 179 out-of-range tt

refused : reference 241 120 60 180 ≡ outcome [] cut
refused = refuted-is-cut 241 120 60 180 out-of-range tt
