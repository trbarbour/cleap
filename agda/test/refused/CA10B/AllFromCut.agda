{-# OPTIONS --safe --cubical-compatible #-}

-- Also of a right-first run that was cut, only the reader can be had, and no enumeration.
-- expect: UnequalTerms
-- because: ⊤ !=<
module CA10B.AllFromCut where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10B.Provider
open import CA10B.Reader
open import CA10B.Examples using (uneven)

accepted : {v : Nat} → v ∈ answers (searchᴿ 3 [] uneven) ≅ Derivation [] uneven v
accepted = exactᴿ 3 [] uneven tt

accepted-on-a-cut : {v : Nat} → v ∈ answers (searchᴿ 2 [] uneven) → Derivation [] uneven v
accepted-on-a-cut = readᴿ 2 [] uneven

refused : {v : Nat} → v ∈ answers (searchᴿ 2 [] uneven) ≅ Derivation [] uneven v
refused = exactᴿ 2 [] uneven tt
