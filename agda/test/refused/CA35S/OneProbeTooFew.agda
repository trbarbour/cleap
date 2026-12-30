{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35S: after one probe the four blocks that share too much aren't known yet.
-- expect: UnequalTerms
-- because: it-lacks != four-named (4 ∷ 2 ∷ 1 ∷ 0 ∷ []) of type Says
module CA35S.OneProbeTooFew where

open import Kics.Base
open import CA35S.Controls

accepted : Seen.says (C.after 2 (30 ∷ [])) ≡ four-named (4 ∷ 2 ∷ 1 ∷ 0 ∷ [])
accepted = refl

refused : Seen.says (C.after 1 (30 ∷ [])) ≡ four-named (4 ∷ 2 ∷ 1 ∷ 0 ∷ [])
refused = refl
