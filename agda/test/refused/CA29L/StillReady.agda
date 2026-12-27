{-# OPTIONS --safe --cubical-compatible #-}

-- The search after a page that didn't fit and wasn't kept, offered as one that is ready.
-- expect: UnequalTerms
-- because: suspended 8 != answered (1 ∷ []) 15 cut of type
module CA29L.StillReady where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA27I.Controls using (wide; size; one; all-within)
open import Saved.Funded using (work; answered)
open import CA28R.Session
open import CA28R.Frames using (notice)
open import CA28R.Controls using (frame; ok; more)
open import CA29L.Compared
open import CA29L.Controls

open Sending wide frame notice

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : ask chunked 16 99 (14 + size 18) list last-is-long ≡ saw its-lines (15 + size 15)
  accepted = refl

  refused′ : ask returned-chunked 16 99 (14 + size 18) list last-is-long ≡ saw its-lines (15 + size 15)
  refused′ = refl
