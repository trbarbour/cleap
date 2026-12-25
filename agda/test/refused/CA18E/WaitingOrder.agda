{-# OPTIONS --safe --cubical-compatible #-}

-- The two choices that wait are kept in the other order.
-- expect: UnequalTerms
-- because: 1 != 3 of type Nat
module CA18E.WaitingOrder where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay using (each-of)
open import CA14G.Machine
open import CA14G.Bands using (defer)
open import CA16C.Footprint
open import CA18E.Rebase
open import CA18E.Replay
open import CA18E.Machine
open import CA18E.Controls
open Keep

accepted : resume 9 (raise 0 (state [] [] (onto (each-of (at []) (owing (first 1 [] two-sided))) []))) ≡ resume 9 (raise 0 (resume 5 (start 1 [] two-sided)))
accepted = refl

refused : resume 9 (raise 0 (state [] [] (each-of (at []) (owing (first 1 [] two-sided))))) ≡ resume 9 (raise 0 (resume 5 (start 1 [] two-sided)))
refused = refl
