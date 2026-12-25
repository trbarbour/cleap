{-# OPTIONS --safe --cubical-compatible #-}

-- CA14G's raise walks along all that waits before the first item is known. The new one
-- opens one choice, whatever the others are.
-- expect: UnequalTerms
-- because: != running of type Phase
module CA17B.OldRaise where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Machine using (Waiting; waits; module Keep)
open import CA17B.Machine

accepted : {A : Set} (g : Nat) (vs : List A) (w : Waiting A) (ws : List (Waiting A)) → phase (raise g (searching vs [] (w ∷ ws))) ≡ preparing
accepted g vs w ws = refl

refused : {A : Set} (g : Nat) (vs : List A) (w : Waiting A) (ws : List (Waiting A)) → phase (lift (Keep.raise g (Keep.state vs [] (w ∷ ws)))) ≡ running
refused g vs w ws = refl
