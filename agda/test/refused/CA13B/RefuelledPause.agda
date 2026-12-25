{-# OPTIONS --safe --cubical-compatible #-}

-- Related items have the same fuel: a paused item can't be given more.
-- expect: UnequalTerms
-- because: 1 != 0
module CA13B.RefuelledPause where

open import Kics.Base
open import Kics.Runtime
open import CA11C.Compressed using (leaf)
open import CA11C.Agreement using () renaming (start to nothing-decided)
open import CA11F.Machine as L using ()
open import CA13B.Machine
open import CA13B.Simulation

accepted : {A : Set} (x : Tree A) → (item 0 leaf x ∷ []) ∼ (L.item 0 [] x ∷ [])
accepted x = refl , nothing-decided , refl , tt

refused : {A : Set} (x : Tree A) → (item 1 leaf x ∷ []) ∼ (L.item 0 [] x ∷ [])
refused x = refl , nothing-decided , refl , tt
