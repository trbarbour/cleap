{-# OPTIONS --safe --cubical-compatible #-}

-- A client that makes each page twice and charges it once, offered with the lines of the right one.
-- expect: UnequalTerms
-- because: 7 != 14 of type Nat
module CA29L.ChargedOnce where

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

  accepted : ask twice′ 31 14 99 list two-pages ≡ saw (ready-first ∷ (ok (answered (1 ∷ []) 15 cut) , (8 , 14)) ∷ (more 15 [] , (15 , 0)) ∷ []) (22 + size 15)
  accepted = refl

  refused′ : ask (once wide frame notice) 31 14 99 list two-pages ≡ saw (ready-first ∷ (ok (answered (1 ∷ []) 15 cut) , (8 , 14)) ∷ (more 15 [] , (15 , 0)) ∷ []) (22 + size 15)
  refused′ = refl
