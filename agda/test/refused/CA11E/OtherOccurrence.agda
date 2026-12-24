{-# OPTIONS --safe --cubical-compatible #-}

-- The value 7 is returned at fuel 1, and its second occurrence can't be paid for.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA11E.OtherOccurrence where

open import Kics.Base
open import Kics.Runtime
open import CA11E.Price
open import CA11E.Controls using (sevens; near; far)

accepted : Σ (7 ∈ answers (search 1 [] sevens)) λ x → sound 1 [] sevens x ≡ near
accepted = bought 1 [] sevens near tt

refused : Σ (7 ∈ answers (search 1 [] sevens)) λ x → sound 1 [] sevens x ≡ far
refused = bought 1 [] sevens far tt
