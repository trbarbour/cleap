{-# OPTIONS --safe --cubical-compatible #-}

-- Raising by g + 1 from limit 0 ends the round of limit g + 1, not that of g.
-- expect: UnequalTerms
-- because: != [] of type List (ID × Bool)
module CA14G.OtherLimit where

open import Kics.Base
open import Kics.Runtime
open import CA11E.Controls using (sevens)
open import CA14G.Machine
open import CA14G.Rounds

after : Keep.State Nat
after = Keep.resume 100 (Keep.raise 0 (Keep.resume 100 (Keep.start 0 [] sevens)))

accepted : Kept.Over [] sevens 1 after
accepted = tt , refl

refused : Kept.Over [] sevens 0 after
refused = tt , refl
