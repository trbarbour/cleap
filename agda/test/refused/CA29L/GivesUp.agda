{-# OPTIONS --safe --cubical-compatible #-}

-- A client that gives a page up after its first chunk, offered with the lines of the right one.
-- expect: UnequalTerms
-- because: withheld !=
module CA29L.GivesUp where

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

  accepted : ask chunked 8 99 (11 + size 11) list (work 9 ∷ all-within 3 ∷ []) ≡ saw shorter-later (11 + size 11)
  accepted = refl

  refused′ : ask (hasty wide frame notice 1) 8 99 (11 + size 11) list (work 9 ∷ all-within 3 ∷ []) ≡ saw shorter-later (11 + size 11)
  refused′ = refl
