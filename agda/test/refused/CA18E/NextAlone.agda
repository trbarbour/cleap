{-# OPTIONS --safe --cubical-compatible #-}

-- The next round asks nothing, but the caller has decided the key that waited.
-- expect: UnequalTerms
-- because: just true != nothing of type Maybe Bool
module CA18E.NextAlone where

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

accepted : (q : Nat) → Matches (asks (first 0 [] coin)) b-right
accepted q = refl , tt

refused : (q : Nat) → Matches (asks (first 0 [] coin)) a-right
refused q = refl , tt
