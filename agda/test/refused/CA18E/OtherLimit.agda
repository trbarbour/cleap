{-# OPTIONS --safe --cubical-compatible #-}

-- The record was made with limit 0 and is used for limit 1.
-- expect: UnequalTerms
-- because: matches the expected type
module CA18E.OtherLimit where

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

accepted : first 0 b-right coin ≡ first 0 [] coin
accepted = same-first 0 coin [] b-right (refl , tt)

refused : first 1 b-right coin ≡ first 0 [] coin
refused = same-first 0 coin [] b-right (refl , tt)
