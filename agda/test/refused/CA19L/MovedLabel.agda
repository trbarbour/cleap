{-# OPTIONS --safe --cubical-compatible #-}

-- The two answers 1 change places. Without labels the replies are the same.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA19L.MovedLabel where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Machine
open import CA17A.Words using (marked)
open import CA18E.Rebase hiding (at)
open import CA19L.Record
open import CA19L.Controls
open Keep

accepted : latest (serve 20 (keep (marked t) 3 one) three)
         ≡ ((true ∷ true ∷ []) , 0) ∷ ((true ∷ false ∷ true ∷ []) , 0) ∷ ((true ∷ false ∷ false ∷ []) , 1)
         ∷ ((false ∷ true ∷ true ∷ []) , 0) ∷ ((false ∷ true ∷ false ∷ []) , 1) ∷ ((false ∷ false ∷ []) , 2) ∷ []
accepted = refl

refused : latest (serve 20 (keep (marked t) 3 one) three)
        ≡ ((true ∷ true ∷ []) , 0) ∷ ((true ∷ false ∷ true ∷ []) , 0) ∷ ((false ∷ true ∷ false ∷ []) , 1)
        ∷ ((false ∷ true ∷ true ∷ []) , 0) ∷ ((true ∷ false ∷ false ∷ []) , 1) ∷ ((false ∷ false ∷ []) , 2) ∷ []
refused = refl
