{-# OPTIONS --safe --cubical-compatible #-}

-- Three sessions share an index. Session 1 asks and names session 2 twice. If names are counted and not sessions, nobody seems to keep the index, though session 0 does.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA32S.NamedTwice where

open import Kics.Base
open import CA32S.Controls using (keepers-by ; names-counted)
open import CA32S.Indexed using (given-up)

accepted : keepers-by given-up (2 ∷ 2 ∷ []) ≡ 1
accepted = refl

refused : keepers-by names-counted (2 ∷ 2 ∷ []) ≡ 1
refused = refl
