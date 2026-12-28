{-# OPTIONS --safe --cubical-compatible #-}

-- One of three sessions clears again and again, while the others keep the index. Its three places stay. If all are named, one clear is enough.
-- expect: UnequalTerms
-- because: 3 != 0 of type Nat
module CA32S.ClearedInVain where

open import Kics.Base
open import CA32L.Controls using (three ; _then_)
open import CA32S.Controls using (totals)
open import CA32S.Indexed

accepted : totals 3 9 (three then together 1 (0 ∷ 2 ∷ []) [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ []
accepted = refl

refused : totals 3 9 (three then together 1 [] [] ∷ together 1 [] [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ []
refused = refl
