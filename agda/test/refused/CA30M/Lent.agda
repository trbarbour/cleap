{-# OPTIONS --safe --cubical-compatible #-}

-- A desk that lends what a replay needs, offered with what the right one replays.
-- expect: UnequalTerms
-- because: 28 != 22 of type Nat
module CA30M.Lent where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited using (there)
open import CA27I.Controls using (wide)
open import CA29K.Controls using (frame; last-size; Result; ok; remade; makes; in-place; no-more; last)
open import CA29K.Frames using (notice; full)
open import CA29K.Room
open import CA30M.Returning
open import CA30M.Compared
open import CA30M.Controls

replays : List (Line wide) → Nat
replays []                 = 0
replays ((_ , (n , _)) ∷ ls) = n + replays ls

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : replays (fst (run keep-it 6 22 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Moves-on list list))) ≡ 22
  accepted = refl

  refused′ : replays (fst (run-by (Wrong.lending wide keep-it frame notice full) 6 22 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Moves-on list list))) ≡ 22
  refused′ = refl
