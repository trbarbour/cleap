{-# OPTIONS --safe --cubical-compatible #-}

-- A pending item needs its own remaining fuel. With that of the whole run, it goes further than the search does.
-- expect: UnequalTerms
-- because: 0 ∷ 1 ∷ [] != []
module CA11F.RefuelledItem where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine
open import CA11F.Meaning
open import CA11F.Work
open import CA11F.Controls using (cut-late; refuel)

accepted : reported (finish (resume 2 (start 1 [] cut-late))) ≡ search 1 [] cut-late
accepted = refl

refused : reported (finish (refuel 1 (resume 2 (start 1 [] cut-late)))) ≡ search 1 [] cut-late
refused = refl
