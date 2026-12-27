{-# OPTIONS --safe --cubical-compatible #-}

-- A reader whose conditions leave out what the route decided. It gives rows that the search doesn't.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA29C.DecisionLost where

open import Kics.Base
open import CA18D.Word using (length)
open import CA23G.Reader using (read)
open import CA29C.Controls
open import CA29C.Reader

accepted : length (read-by forgetful 7 [] three-blocks 2) ≡ length (read 7 [] three-blocks 2)
accepted = refl

refused : length (read-by forgetful 1 [] one-again 9) ≡ length (read 1 [] one-again 9)
refused = refl
