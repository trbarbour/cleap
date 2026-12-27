{-# OPTIONS --safe --cubical-compatible #-}

-- The target is the upper bound. All rows may still win, so this isn't "fewer". One more row can't be reached.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA29J.TopIsMissed where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA28F.Inspect using (total ; pieces)
open import CA29J.Ask
open import CA29J.Controls

is-missed : Verdict → Bool
is-missed missed = true
is-missed _      = false

accepted : is-missed (hasty 9 (total (pieces 3 xyz 0 [] all-win))) ≡ is-missed (verdict 9 (total (pieces 3 xyz 0 [] all-win)))
accepted = refl

refused : is-missed (hasty 8 (total (pieces 3 xyz 0 [] all-win))) ≡ is-missed (verdict 8 (total (pieces 3 xyz 0 [] all-win)))
refused = refl
