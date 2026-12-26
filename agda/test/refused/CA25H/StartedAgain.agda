{-# OPTIONS --safe --cubical-compatible #-}

-- A halted row that starts again with one unit stops where it stopped before. With two units it gets to the end.
-- expect: UnequalTerms
-- because: seen (started-again 2 xy [] patchy 1 (opened 2 xy 1 [] patchy 2 1))
module CA25H.StartedAgain where

open import Kics.Base
open import CA24L.Controls using (xy)
open import CA24L.Slice using (slice)
open import CA25H.Controls using (patchy ; started-again)
open import CA25H.Follow

accepted : seen (started-again 2 xy [] patchy 2 (opened 2 xy 1 [] patchy 2 1)) ≡ slice 2 xy 2 [] patchy 2 1
accepted = refl

refused : seen (started-again 2 xy [] patchy 1 (opened 2 xy 1 [] patchy 2 1)) ≡ slice 2 xy 2 [] patchy 2 1
refused = refl
