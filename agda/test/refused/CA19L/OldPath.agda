{-# OPTIONS --safe --cubical-compatible #-}

-- The state is put together with the path of the caller that was recorded.
-- expect: UnequalTerms
-- because: 0 != 2 of type Nat
module CA19L.OldPath where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Machine
open import CA17A.Words using (marked)
open import CA18E.Rebase hiding (at)
open import CA19L.Record
open import CA19L.Controls
open Keep

accepted : latest (resume 9 (raise 0 (restored [] two (page made-by-changed)))) ≡ latest (resume 9 (raise 0 (resume 9 (start 1 two t))))
accepted = refl

refused : latest (resume 9 (raise 0 (restored [] (made made-by-changed) (page made-by-changed)))) ≡ latest (resume 9 (raise 0 (resume 9 (start 1 two t))))
refused = refl
