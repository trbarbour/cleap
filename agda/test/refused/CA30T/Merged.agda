{-# OPTIONS --safe --cubical-compatible #-}

-- A repeated number has an answer in each of its places. If it is answered only once, the list is too short, and the answers after it are in the wrong places. Without two equal numbers next to each other, nothing is left out.
-- expect: UnequalTerms
-- because: merged 2 (x , y , tt) [] 2 turns
module CA30T.Merged where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA27P.Controls using (turns)
open import CA30T.Controls
open import CA30T.Switch

accepted : merged 2 (x , y , tt) [] 2 turns (1 ∷ 0 ∷ []) ≡ switched usual 2 (x , y , tt) [] 2 turns (1 ∷ 0 ∷ [])
accepted = refl

refused : merged 2 (x , y , tt) [] 2 turns (1 ∷ 1 ∷ []) ≡ switched usual 2 (x , y , tt) [] 2 turns (1 ∷ 1 ∷ [])
refused = refl
