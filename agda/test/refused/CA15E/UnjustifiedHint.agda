{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15E: a hint must hold of every success below it. A guard gives one, and a wish
-- doesn't.
-- expect: UnequalTerms
-- because: != true
module CA15E.UnjustifiedHint where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA13H.Language
open import CA15E.Prune
open import CA15E.Sound
open import CA15E.Source
open import CA15E.Controls

accepted : Justified 3 key (hinted key (given (x is true ∷ []) (ret 7)))
accepted = justified key (given (x is true ∷ []) (ret 7))

wrong : Justified {Nat} 3 key (under (x is true ∷ []) (ret 7))
wrong = (λ e v f → refl , tt) , tt
